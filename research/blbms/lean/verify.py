#!/usr/bin/env python3
"""Build and replay the BLBMS proof in isolation with pinned Lean sources.

Usage and checkout locations are documented in README.md. The source check
allows LF and CRLF working trees. All other bytes enter the digest.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
PTO = "b4dc2463930f30eea58652e6055ad94e9380e1be"
GAP = "22a16f5008816ea8c52de9e37b3748202c3b0102"
LAVER = "d736642700645d84b608f9cf264a91f80889d543"
MANIFEST = "f878d581cabf34cf2c9dff240d291073e173a5a07b091de6347b73ef3a10ec48"
PTO_SRC = "e613e57412903c1c6e4249cf9f5a8ff07395f6b1a58be8282e04abcfea8832b5"
IBLP_SRC = "28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146"
GAP_FULL = "b6be661e89fda6c7dff16fd1ab465475c24abbfc385ac8a0380f69b3d9201c06"
GAP_DIRECT = "97e7a716955bd05b7e9bc6a4771bd5cdeb791a344dd469a20834eb9220b6037a"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)
BAD = re.compile(r"\b(?:axiom|admit|sorry|sorryAx|native_decide|unsafe|partial)\b")
LOCAL = {"Bound", "BLBMS", "Certificate"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = {
    "Certificate": ["Number.exact_type", "Number.named_finite", "Number.exact_provable"],
    "Bound": ["Standard.total", "wellOrder", "iSup_lt_pi21",
              "limit_lt_pi21", "limit_lt_pi21Primitive"],
    "Bound.Placement": ["Placement.upper", "Placement.bounded_child",
                        "Placement.exact_point", "Placement.cut_equivalence"],
}
EXTERNAL = {"Mathlib", "Std", "Init", "Lean", "Batteries", "Qq", "Aesop",
            "OneY", "OmegaY", "OneYTruth", "OrdinalPTO", "ZeroY", "ZeroYConcrete", "TBMS"}


def data(p):
    return p.read_bytes().replace(b"\r\n", b"\n")


def check(label, actual, expected):
    if actual != expected:
        raise SystemExit(f"{label} has digest {actual}, expected {expected}")
    print(label, actual, flush=True)


def check_pto(root):
    check("lake-manifest.json", sha256(data(root / "lake-manifest.json")).hexdigest(), MANIFEST)
    paths = [root / "OrdinalPTO.lean", root / "Replay.lean"]
    for folder in ("TBMS", "OmegaY", "ZeroY", "OneY", "OneYTruth"):
        paths.extend((root / folder).rglob("*.lean"))
    h = sha256()
    for p in sorted(paths, key=lambda f: f.relative_to(root).parts):
        h.update(p.relative_to(root).as_posix().encode() + b"\0" + sha256(data(p)).digest())
    check(f"WO-PTO-Lean {PTO}", h.hexdigest(), PTO_SRC)


def code(s):
    """Omit nested comments and quoted strings when reading import declarations."""
    depth, i, out = 0, 0, []
    while i < len(s):
        if s.startswith("/-", i):
            depth += 1
            i += 2
            out.append(" ")
        elif depth and s.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and s.startswith("--", i):
            i = s.find("\n", i)
            if i < 0:
                break
        elif not depth and s[i] == '"':
            i += 1
            while i < len(s) and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            if not depth or s[i] == "\n":
                out.append(s[i])
            i += 1
    return "".join(out)


def lean_file(module):
    return Path(*module.split(".")).with_suffix(".lean")


def sources(gap, iblp, direct):
    graph, files, upstream, lake = {}, {}, set(), set()

    def take(m):
        if m in graph:
            return
        pkg = m.partition(".")[0]
        if pkg in EXTERNAL:
            if pkg not in ("Std", "Lean", "Init"):
                lake.add(m)
            return
        if m == "IBLP030":
            f = iblp
        elif pkg in LOCAL:
            f = HERE / lean_file(m)
        else:
            upstream.add(m)
            f = gap / lean_file(m)
            if not f.is_file():
                f = gap / "dependencies" / lean_file(m)
        if not f.is_file():
            raise SystemExit(f"Missing module {m} at {f}")
        files[m] = data(f)
        text = code(files[m].decode("utf-8"))
        if pkg in LOCAL and (bad := BAD.search(text)):
            raise SystemExit(f"Unexpected {bad[0]} in {f}")
        graph[m] = []
        for imported in IMPORT.findall(text):
            take(imported)
            if imported in graph:
                graph[m].append(imported)

    for root in ["BLBMS", "Bound", "Certificate"] + ([] if direct else ["Bound.Placement"]):
        take(root)
    missing = {f"{k}.{p.stem}" for k in LOCAL for p in (HERE / k).glob("*.lean")} - graph.keys()
    if direct:
        missing.discard("Bound.Placement")
        if "ZThree.Equality" in graph:
            raise SystemExit("Direct proof unexpectedly imports iBLP calibration")
    if missing:
        raise SystemExit(f"Orphaned modules: {sorted(missing)}")
    if "IBLP030" not in graph:
        raise SystemExit("Expected dependency IBLP030 is absent")
    check(f"IBLP030 {LAVER}", sha256(files["IBLP030"]).hexdigest(), IBLP_SRC)
    h = sha256()
    for m in sorted(upstream):
        h.update(m.encode() + b"\0" + sha256(files[m]).digest())
    print(len(files) - len(upstream) - 1, "BLBMS modules,", len(upstream), "IBLP-PTO-Lean modules")
    check(f"IBLP-PTO-Lean {GAP}", h.hexdigest(), GAP_DIRECT if direct else GAP_FULL)
    return graph, files, sorted(lake)


def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"{args[0]} failed in {cwd} (exit {p.returncode})\n{p.stdout}")
    return p.stdout


def environment(pto, use_env):
    env = os.environ.copy()
    if use_env:
        prefix = run(["lean", "--print-prefix"], pto).strip()
        lib = env["LEAN_PATH"]
    else:
        prefix = run(["lake", "env", "lean", "--print-prefix"], pto).splitlines()[-1]
        lib = run(["lake", "env", sys.executable, "-c",
                   "import os;print(os.environ['LEAN_PATH'])"], pto).splitlines()[-1]
    sdk = Path(prefix) / "bin"
    lean = str(sdk / ("lean.exe" if os.name == "nt" else "lean"))
    env["PATH"] = str(sdk) + os.pathsep + env["PATH"]
    env["LEAN_NUM_THREADS"] = "2"
    env["LEAN_PATH"] = os.pathsep.join(str((pto / p).resolve()) for p in lib.split(os.pathsep) if p)
    version = run([lean, "--version"], pto, env).strip()
    if "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1, found " + version)
    print(version, flush=True)
    return lean, env


def build(graph, files, root, jobs, lean, env, *, options=None, audit=AUDIT, local=LOCAL):
    for name, contents in files.items():
        target = root / lean_file(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(contents)

    def compile_one(name):
        f = lean_file(name)
        flags = ["-j2", "-DautoImplicit=false"] if name != "IBLP030" else ["-j2", "-M8000"]
        if options is not None and name in options:
            flags = ["-j2", *options[name]]
        log = run([lean, *flags, "-o", str(f.with_suffix(".olean")), str(f)], root, env)
        if "sorryAx" in log or "uses 'sorry'" in log:
            raise RuntimeError(f"Unverified declaration in {name}\n{log}")
        for theorem in audit.get(name, []):
            decl = "BLBMS." + theorem
            line = re.search(re.escape(f"'{decl}' depends on axioms: ") + r"\[([^\]]*)\]", log)
            if not line or not set(line[1].split(", ")) <= ALLOWED:
                raise RuntimeError(f"Missing or unexpected axioms for {decl}\n{log}")
        if name.partition(".")[0] in local and "warning:" in log:
            raise RuntimeError(f"Warning in {name}\n{log}")
        return log

    sorter = TopologicalSorter(graph)
    sorter.prepare()
    start = time.monotonic()
    with ThreadPoolExecutor(jobs) as pool:
        pending = {}
        done = 0
        while sorter.is_active():
            for name in sorter.get_ready():
                pending[pool.submit(compile_one, name)] = name
            for task in wait(pending, return_when=FIRST_COMPLETED)[0]:
                name = pending.pop(task)
                try:
                    log = task.result()
                except BaseException:
                    for other in pending:
                        other.cancel()
                    print("Error while checking", name, flush=True)
                    raise
                done += 1
                print(f"{time.monotonic()-start:.1f}s {done}/{len(graph)} {name}", flush=True)
                if name.partition(".")[0] in local and log:
                    print(log, end="", flush=True)
                sorter.done(name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--pto", type=Path, required=True, help="WO-PTO-Lean checkout")
    p.add_argument("--gap", type=Path, required=True, help="IBLP-PTO-Lean checkout")
    p.add_argument("--iblp", type=Path, required=True, help="pinned IBLP030.lean file")
    p.add_argument("--direct", action="store_true", help="omit the separate iBLP calibration")
    p.add_argument("--jobs", type=int, default=2, help="parallel Lean processes")
    p.add_argument("--list", action="store_true", help="audit sources and list external Lake targets only")
    p.add_argument("--prepare", action="store_true", help="also run lake build for missing external targets")
    p.add_argument("--env", action="store_true", help="use the caller's Lean and LEAN_PATH")
    p.add_argument("--with-upstream", action="store_true", help="also replay imported WO-PTO-Lean declarations")
    p.add_argument("--temp", type=Path, help="parent directory of the fresh build directory")
    a = p.parse_args()
    if a.jobs < 1:
        p.error("use a positive --jobs value")
    pto = a.pto.resolve()
    check_pto(pto)
    graph, files, lake = sources(a.gap.resolve() / "lean", a.iblp.resolve(), a.direct)
    print("External targets:", *lake, flush=True)
    if a.list:
        return
    if a.prepare:
        subprocess.run(["lake", "build", *lake], cwd=pto, check=True)
    lean, env = environment(pto, a.env)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="blbms-", dir=a.temp) as work:
        root = Path(work).resolve()
        env["LEAN_PATH"] = str(root) + os.pathsep + env["LEAN_PATH"]
        print("Fresh build in", root, flush=True)
        build(graph, files, root, a.jobs, lean, env)
        if files != sources(a.gap.resolve() / "lean", a.iblp.resolve(), a.direct)[1]:
            raise SystemExit("A source changed during compilation")
        check_pto(pto)
        modules = list(TopologicalSorter(graph).static_order())
        for flags in ([[], ["--local"]] if a.with_upstream else [[]]):
            print("Replaying", len(modules), "modules", *flags, flush=True)
            log = run([lean, "--run", str(pto / "Replay.lean"), *flags, *modules], root, env)
            print(log, end="", flush=True)
            if "joint kernel replay complete" not in log:
                raise SystemExit("Missing kernel replay confirmation")
    print(f"All requested checks passed in {time.monotonic()-start:.1f} s", flush=True)


if __name__ == "__main__":
    main()
