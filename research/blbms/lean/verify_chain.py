#!/usr/bin/env python3
"""Rebuild and replay the BTBMS comparison and its iBLP bounds.

Uses the source files in the selected checkouts. No third-party build
script is executed for the research repositories. See README.md for pins.
"""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

import verify as v

BTB = "4f31c78af5b13e779a2a98c2e93db511be2ef83d"
TB1 = "be6ab829f27091d9d98b2e09d3d5532cc7a159e2"
WEAK = "af781a53d4b69c981321c2ca445356931ba1903e"
BTB_SRC = "8390371babaf891da01ea812bc157eb04c862962219ccb844c93777de26d810b"
LOCK = "80f8121ba142adba4bea57af1fd8ce81c4ceb0b2bdcff697d4e7907245f9a777"
WEAK_SRC = "6e79f1eefda8ad881ec188144788291518acf70ed8ec7be302bf23f5e988b587"
GAP_EXTRA = "259e482f86f3db2545addcbcc73adb8b03a0149ce416953a0f344609363b4a67"
LOCAL = v.LOCAL | {"Compare", "Interval"}
EXTERNAL = {"Mathlib", "Std", "Init", "Lean", "Batteries", "Qq", "Aesop",
            "YesMetaZFC", "ConstructibleUniverse"}
AUDIT = {**v.AUDIT, "Compare.Strict": ["Comparison." + t for t in
         ("bt_wellOrder", "belowShell", "bt_le_shell", "bt_lt_bl", "bt_lt_pi21")],
         "Compare.Placement": ["Comparison." + t for t in
         ("omega_eq_cut", "bounds", "address_lt_bl", "address_chain")],
         "Interval.Witness": ["Interval.witness"],
         "Interval.Epsilon": ["Interval.epsilon_le"],
         "Interval.Bounds": ["Interval." + t for t in
         ("below03011", "next_omega", "lower_witness", "interval", "keys_interval")]}
PTO_PKGS = {"TBMS", "OrdinalPTO", "OmegaY", "OneY", "OneYTruth", "ZeroY", "ZeroYConcrete"}


def digest(names, files):
    h = sha256()
    for m in sorted(names):
        h.update(m.encode() + b"\0" + sha256(files[m]).digest())
    return h.hexdigest()


def pinned_weak(a):
    lock = v.data(a.weak / "scripts/upstream-lock.json")
    manifest = v.data(a.weak / "PROOF.sha256")
    v.check("Upstream lock", sha256(lock).hexdigest(), LOCK)
    v.check(f"Weak-Omega-Y-BTBMS-3211 {WEAK}", sha256(manifest).hexdigest(), WEAK_SRC)
    spec = json.loads(lock)
    dirs = {"btb": a.btb, "tb1": a.tb1, "ptopin": a.pto,
            "iblp_latest": a.gap, "IBLP030.lean": a.iblp}
    fixed = {}
    for m, entry in spec["modules"].items():
        path = Path(entry["path"])
        options = spec["rootOptions"][path.parents[m.count(".")].as_posix()]
        fixed[m] = (dirs[path.parts[0]].joinpath(*path.parts[1:]), entry["sha256"],
                    options, path.parts[0])
    for line in manifest.decode("utf-8").splitlines():
        h, rel = line.split()
        m = ".".join(Path(rel).relative_to("Proof").with_suffix("").parts)
        if m in fixed:
            raise SystemExit(f"Unexpected shadowing of {m}")
        fixed[m] = (a.weak / rel, h, ["-DElab.async=false", "-DwarningAsError=true"], "3211")
    return fixed


def collect(a):
    v.check_pto(a.pto)
    graph, files, options, origin, lake = {}, {}, {}, {}, set()
    fixed = {} if a.bt_only else pinned_weak(a)
    gap = a.gap / "lean"

    def take(m):
        if m in graph:
            return
        pkg = m.partition(".")[0]
        if pkg in EXTERNAL:
            if pkg not in ("Std", "Lean", "Init"):
                lake.add(m)
            return
        rel = v.lean_file(m)
        expected = None
        if pkg in LOCAL:
            path, origin[m] = v.HERE / rel, "local"
        elif m in fixed:
            path, expected, flags, origin[m] = fixed[m]
            if m != "IBLP030":
                options[m] = flags
        elif m == "IBLP030":
            path, origin[m] = a.iblp, "IBLP030.lean"
        elif pkg == "BTBMS":
            path, origin[m], options[m] = a.btb / "lean" / rel, "btb", []
        elif pkg in PTO_PKGS:
            path, origin[m], options[m] = a.pto / rel, "ptopin", []
        else:
            path, origin[m] = gap / rel, "iblp_latest"
            if not path.is_file():
                path = gap / "dependencies" / rel
        if not path.is_file():
            raise SystemExit(f"Missing {m} at {path}")
        files[m] = v.data(path)
        if expected and sha256(files[m]).hexdigest() != expected:
            raise SystemExit(f"Wrong upstream version at {path}")
        text = v.code(files[m].decode("utf-8"))
        if pkg in LOCAL and (bad := v.BAD.search(text)):
            raise SystemExit(f"Unexpected {bad[0]} in {path}")
        graph[m] = []
        for other in v.IMPORT.findall(text):
            take(other)
            if other in graph:
                graph[m].append(other)

    for root in ("BLBMS", "Bound", "Certificate",
                 "Compare.Strict" if a.bt_only else "Interval.Bounds"):
        take(root)
    missing = {f"{k}.{p.stem}" for k in LOCAL for p in (v.HERE / k).glob("*.lean")} - graph.keys()
    if a.bt_only:
        missing -= {"Bound.Placement", "Compare.Placement"}
        missing = {m for m in missing if not m.startswith("Interval.")}
    if missing:
        raise SystemExit(f"Orphaned modules: {sorted(missing)}")
    if a.bt_only and "ZThree.Equality" in graph:
        raise SystemExit("Unexpected iBLP calibration in the BTBMS embedding")
    print("Source groups:", dict(Counter(origin.values())), flush=True)
    v.check(f"IBLP030 {v.LAVER}", sha256(files["IBLP030"]).hexdigest(), v.IBLP_SRC)
    v.check(f"BTBMS {BTB}", digest([m for m in graph if origin[m] == "btb"], files), BTB_SRC)
    upstream = [m for m in graph if origin[m] == "iblp_latest"]
    v.check(f"IBLP-PTO-Lean {v.GAP}", digest(upstream, files), v.GAP_DIRECT if a.bt_only else GAP_EXTRA)
    return graph, files, options, sorted(lake)


def replay(root, pto, lean, env, names):
    # Windows command lines cannot hold thousands of names. Change only
    # how the module list reaches the pinned replay program.
    source = v.data(pto / "Replay.lean").decode("utf-8")
    old = '  let localDeps := args.contains "--local"'
    if source.count(old) != 1:
        raise SystemExit("Unexpected replay driver")
    new = ('  let args := (← IO.FS.readFile "Replay.modules").splitOn "\\n"\n'
           '  let localDeps := false')
    program = source.replace(old, new).replace("def main (args :", "def main (_args :")
    (root / "CombinedReplay.lean").write_bytes(program.encode("utf-8"))
    (root / "Replay.modules").write_bytes("\n".join(names).encode("utf-8"))
    print("Replaying", len(names), "modules", flush=True)
    log = v.run([lean, "--run", "CombinedReplay.lean"], root, env)
    print(log, end="", flush=True)
    if "joint kernel replay complete" not in log:
        raise SystemExit("Missing kernel replay confirmation")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("pto", "gap", "iblp", "btb", "tb1", "weak"):
        p.add_argument("--" + name, type=Path, required=name not in ("weak", "tb1"))
    p.add_argument("--bt-only", action="store_true", help="stop at the strict BTBMS embedding")
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--env", action="store_true", help="use caller's Lean and LEAN_PATH")
    p.add_argument("--list", action="store_true", help="only audit sources and list external targets")
    p.add_argument("--prepare", action="store_true", help="run lake build for external targets")
    p.add_argument("--temp", type=Path, help="parent of a fresh temporary build directory")
    p.add_argument("--keep", type=Path, help="build in this new directory and keep the results")
    a = p.parse_args()
    if a.jobs < 1 or (not a.bt_only and (not a.tb1 or not a.weak)):
        p.error("need positive --jobs and both --tb1 and --weak for the iBLP bounds")
    a.pto = a.pto.resolve()
    graph, files, opts, lake = collect(a)
    print("External targets:", *lake, flush=True)
    if a.list:
        return
    if a.prepare:
        subprocess.run(["lake", "build", *lake], cwd=a.pto, check=True)
    lean, env = v.environment(a.pto, a.env)
    start = time.monotonic()

    def check(root):
        print("Fresh build in", root, flush=True)
        env["LEAN_PATH"] = str(root) + os.pathsep + env["LEAN_PATH"]
        v.build(graph, files, root, a.jobs, lean, env, options=opts, audit=AUDIT, local=LOCAL)
        if files != collect(a)[1]:
            raise SystemExit("A source changed during compilation")
        replay(root, a.pto, lean, env, list(TopologicalSorter(graph).static_order()))

    if a.keep:
        a.keep.mkdir(parents=True)
        check(a.keep.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="btbl-", dir=a.temp) as work:
            check(Path(work).resolve())
    print(f"All requested checks passed in {time.monotonic()-start:.1f} s", flush=True)


if __name__ == "__main__":
    main()
