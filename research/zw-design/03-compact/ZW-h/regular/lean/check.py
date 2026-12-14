"""Build exactly the selected modules and audit the exported theorems.

Use Lean 4.33.1 and its own library only. No Lake packages are needed.
"""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = (ROOT/"lean-toolchain").read_text().strip().split(":v")[-1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def build(out, args):
    lean = args.lean or shutil.which("lean")
    if not lean:
        raise SystemExit("Provide --lean PATH or put Lean on PATH")
    lean = Path(lean).resolve()
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    version = subprocess.check_output([lean,"--version"], cwd=ROOT, text=True).strip()
    if "version "+TOOLCHAIN+"," not in version:
        raise SystemExit(version)
    if not args.dev:
        print(version, flush=True)
    seen, audit = {}, set()
    def check(name):
        if name in seen:
            return seen[name]
        assert re.fullmatch(r"\w+", name)
        source, result = ROOT/(name+".lean"), out/(name+".olean")
        text = source.read_text(encoding="utf8")
        deps = [s for s in re.findall(r"^import ([\w.]+)$", text, re.M) if s not in {"Std", "Init"}]
        mt = max([source.stat().st_mtime_ns]+[check(s) for s in deps])
        if args.dev and name not in args.targets and result.exists() and result.stat().st_mtime_ns>mt:
            seen[name] = result.stat().st_mtime_ns
            return seen[name]
        if re.search(r"(?m)^\s*(?:axiom|opaque|unsafe)\s|\b(?:sorry|admit)\b",text):
            raise SystemExit("Unsupported declaration or placeholder in "+name)
        print("Checking "+name, flush=True)
        p = subprocess.run([lean,"-j1","-M1800","-T2400000","-o",result,source.name],
            env=env,cwd=ROOT,text=True,encoding="utf8",stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,timeout=140)
        if p.stdout:
            print(p.stdout.strip(),flush=True)
        if p.returncode:
            raise SystemExit(p.returncode)
        if "uses 'sorry'" in p.stdout or "uses 'admit'" in p.stdout:
            raise SystemExit("Placeholder in "+name)
        audit.update(re.findall(r"'([^']+)' does not depend on any axioms",p.stdout))
        for key, names in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",p.stdout):
            bad=set(names.split(", "))-ALLOWED
            if bad:
                raise SystemExit("Unexpected axioms: "+str(bad))
            audit.add(key)
        seen[name]=result.stat().st_mtime_ns
        return seen[name]
    for mod in args.targets:
        check(mod)
    if "Main" in args.targets:
        expected = set(re.findall(r"^#print axioms (\S+)",(ROOT/"Main.lean").read_text(encoding="utf8"),re.M))
        if "ZWr.wellFounded" not in expected or expected-audit:
            raise SystemExit("Incomplete theorem audit: "+str(expected-audit))
        print("OK,",len(seen),"modules,",len(audit),"theorems audited")


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--lean")
    parser.add_argument("--dev",action="store_true")
    parser.add_argument("targets",nargs="*",default=["Main"])
    args=parser.parse_args()
    if args.dev:
        dest=ROOT/".build"
        dest.mkdir(exist_ok=True)
        build(dest,args)
    else:
        with tempfile.TemporaryDirectory(prefix="zwr-",dir=ROOT) as p:
            build(Path(p),args)
