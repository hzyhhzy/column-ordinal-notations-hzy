"""Rebuild the WBM-C project with Lean and audit the theorem dependencies.

The default performs a clean build. --verify-only checks the receipt
against the current files, without invoking the Lean compiler.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = (ROOT / "lean-toolchain").read_text(encoding="utf8").strip().split(":v")[-1]
RECEIPT = ROOT / "audit.json"
LIB = ROOT.parent / "WBM"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def inventory():
    # Import the ordinary WBM kernel. Its audit driver is a separate root.
    if (ROOT / "lean-toolchain").read_bytes() != (LIB / "lean-toolchain").read_bytes():
        raise ValueError("The WBM and WBM-C projects must use the same toolchain")
    sources = sorted(ROOT.glob("*.lean"))
    shared = sorted(p for p in LIB.glob("*.lean") if p.stem != "Main")
    if {p.stem for p in sources} & {p.stem for p in shared}:
        raise ValueError("A local module shadows a WBM module")
    todo = {p.stem: p for p in sources + shared}
    order = []
    seen = set()

    def visit(module):
        if module in seen:
            return
        path = todo.pop(module)
        body = path.read_text(encoding="utf8")
        if re.search(r"(?m)^\s*(?:axiom|opaque|unsafe)\s|\b(?:sorry|admit)\b", body):
            raise ValueError("Unexpected declaration in " + path.name)
        for dep in re.findall(r"^import ([\w.]+)$", body, re.M):
            if dep not in {"Std", "Init"}:
                visit(dep)
        seen.add(module)
        order.append(path)

    visit("Main")
    unused = [p.name for p in todo.values() if p.parent == ROOT]
    if unused:
        raise ValueError("Unreachable WBM-C modules " + repr(unused))
    names = re.findall(
        r"^#print axioms ([\w.]+)$", (ROOT / "Main.lean").read_text(encoding="utf8"), re.M)
    required = {"WBMC.strict_well_order", "WBMC.digit_wellFounded",
                "WBMC.display_injective", "WBMC.generated", "WBMC.compare_digits",
                "WBMC.normal_iff", "WBMC.summand_in_wbm", "WBMC.cantor_lex", "WBMC.sum_standard",
                "WBMC.add_associative", "WBMC.atom_embedding"}
    if not required <= set(names) or len(names) != len(set(names)):
        raise ValueError("Missing or duplicate audit entry")
    return order, names


def metadata(paths):
    return {"version": VERSION, "modules": len(paths),
            "sha256_lf": {p.relative_to(ROOT.parent).as_posix(): digest(p) for p in
                          paths + [ROOT / "lean-toolchain", ROOT / "check.py"]}}


def validate(audit, names):
    if set(audit) != set(names):
        raise ValueError("Unexpected theorem list " + repr(set(names) ^ set(audit)))
    for name, deps in audit.items():
        if set(deps) - ALLOWED:
            raise ValueError("Unexpected dependency of " + name + " " + repr(deps))


def verify():
    paths, names = inventory()
    saved = json.loads(RECEIPT.read_text(encoding="utf8"))
    audit = saved.pop("axioms")
    if saved != metadata(paths):
        raise ValueError("WBM-C source files and receipt differ")
    validate(audit, names)
    print(f"WBM-C source receipt matches {len(paths)} modules and {len(names)} reports")


def run(lean, write):
    lean = lean or shutil.which("lean")
    if not lean:
        raise SystemExit("Provide --lean PATH or put Lean on PATH")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True,
                                      encoding="utf8", timeout=30).strip()
    if "version " + VERSION + "," not in version:
        raise SystemExit("Wrong toolchain " + version)
    print(version, flush=True)
    paths, names = inventory()
    result = metadata(paths)
    deps = {}
    with tempfile.TemporaryDirectory(prefix="wbmc-") as out:
        env = dict(os.environ, LEAN_PATH=out, LEAN_NUM_THREADS="1")
        for path in paths:
            print("Checking", path.name, flush=True)
            target = Path(out) / (path.stem + ".olean")
            p = subprocess.run(
                [lean, "-j1", "-M1800", "-T2400000", "-o", target, path.name],
                cwd=path.parent, env=env, text=True, encoding="utf8", stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, timeout=160)
            if p.stdout:
                print(p.stdout.strip(), flush=True)
            if p.returncode or re.search(r"\b(sorry|admit)\b", p.stdout):
                raise SystemExit(p.returncode or 1)
            if path.stem == "Main":
                reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
                for key, raw in reports:
                    deps[key] = sorted(x.strip() for x in raw.split(",") if x.strip())
                for key in re.findall(r"'([^']+)' does not depend on any axioms", p.stdout):
                    deps[key] = []
    validate(deps, names)
    if metadata(paths) != result:
        raise ValueError("The sources changed during this build")
    result["axioms"] = deps
    if write:
        RECEIPT.write_bytes((json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
    elif json.loads(RECEIPT.read_text(encoding="utf8")) != result:
        raise ValueError("The build and the published receipt differ")
    print(f"Lean checked {len(paths)} WBM-C modules and {len(deps)} axiom reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--verify-only", action="store_true")
    group.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    if args.verify_only:
        verify()
    else:
        run(args.lean, args.write_receipt)
