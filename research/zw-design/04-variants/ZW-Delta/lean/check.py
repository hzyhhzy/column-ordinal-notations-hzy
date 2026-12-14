"""Serial local Lean builder. No downloads, Lake packages or network calls."""
from pathlib import Path
import os, re, shutil, sys, subprocess, tempfile, argparse
if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(encoding='utf-8')

root = Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--lean',default=shutil.which('lean'))
p.add_argument('--cache',type=Path,help='optional directory for local build files')
modes=p.add_mutually_exclusive_group()
modes.add_argument('--zero',action='store_true',help='first cut fixed at zero')
modes.add_argument('--one',action='store_true',help='zero cuts plus compact finite multiples')
p.add_argument('target',default='Delta',nargs='?')
args=p.parse_args()
if not args.lean: p.error('Pass --lean PATH or put Lean 4.33.1 on PATH.')
exe=Path(args.lean).resolve()
version=subprocess.check_output([exe,'--version'],text=True).strip()
print(version,flush=True)
assert 'version 4.33.1,' in version
def build(d):
    d=d.resolve()
    if args.one:d=d/'one'
    elif args.zero:d=d/'zero'
    d.mkdir(parents=True,exist_ok=True)
    env={**os.environ,'LEAN_PATH':str(d),'LEAN_NUM_THREADS':'1'}
    done=set()
    audited=set()
    def visit(name):
        assert re.fullmatch(r'[a-zA-Z0-9_]+',name)
        src=root/(name+'.lean')
        if (args.zero or args.one) and (root/'zero'/src.name).exists():src=root/'zero'/src.name
        if args.one and (root/'one'/src.name).exists():src=root/'one'/src.name
        obj=d/(name+'.olean')
        if name in done:return obj.stat().st_mtime_ns
        s=src.read_text(encoding='utf-8')
        if re.search(r'(?m)^\s*(?:axiom|unsafe|opaque)\s|\b(?:sorry|admit)\b', s):
            raise RuntimeError('placeholder or unsupported declaration in '+name)
        deps=[v for v in re.findall(r'(?m)^import ([a-zA-Z0-9_]+)$',s) if v not in ('Std','Init')]
        m=max([src.stat().st_mtime_ns]+[visit(v) for v in deps])
        if name==args.target or not obj.exists() or obj.stat().st_mtime_ns<m:
            print('Checking '+name,flush=True)
            q=subprocess.run([exe,'-j1','-M1800','-T2400000','-o',obj,src.name],
                env=env,cwd=src.parent,text=True,encoding='utf8',stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,timeout=180)
            if q.stdout.strip():print(q.stdout.strip(),flush=True)
            if q.returncode:sys.exit(q.returncode)
            assert "uses 'sorry'" not in q.stdout
            audited.update(re.findall(r"'([^']+)' does not depend on any axioms",q.stdout))
            for key,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",q.stdout):
                assert not set(ax.split(', '))-{'propext','Classical.choice','Quot.sound'},(key,ax)
                audited.add(key)
        done.add(name)
        return obj.stat().st_mtime_ns
    visit(args.target)
    if args.target=='Delta':
        assert {'ZWDelta.'+s for s in ('wellFounded','display_unique','no_infinite_chain',
            'good_top','supply_lt','fs_start','standard_iff','fs_strict','exact_descent',
            'fresh_extend','fresh_double','fresh_digits','seed_double',
            'fresh_repeat','omega_multiples')} <= audited, audited
    print('OK',len(done),'modules',len(audited),'theorems audited')
if args.cache:build(args.cache)
else:
    with tempfile.TemporaryDirectory(prefix='zw-delta-') as d:build(Path(d))
