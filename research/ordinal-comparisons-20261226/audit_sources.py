"""Offline provenance audit, independent of checkout line endings. Python 3.10+.
This checks recorded source identities. It does not run Lean.
"""
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
import re,sys,subprocess

ROOT=Path(__file__).resolve().parent
REPO=ROOT/"tmp/refs/IBLP-PTO-Lean"

def git(repo,*args):
    return check_output(["git","-C",str(repo),*args])

def audit_iblp():
    sys.path.insert(0,str(REPO/"lean"))
    import verify2
    snap=(REPO/"checks/default").read_text(encoding="utf8").strip()
    main=(REPO/"checks"/(snap+".modules")).read_text(encoding="utf8").split()
    log=(REPO/"checks"/(snap+".log")).read_text(encoding="utf8")
    expected=set(re.findall(r"^\[\d+/\d+\] (\S+)",log,re.M))
    graph,paths=verify2.local_graph([],main)
    assert set(graph)==expected
    digest=sha256()
    changed=0
    proc=subprocess.Popen(["git","-C",str(REPO),"cat-file","--batch"],
            stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        for mod in sorted(graph):
            path=paths[mod]
            rel=path.resolve().relative_to(REPO).as_posix()
            proc.stdin.write(("HEAD:"+rel+"\n").encode()); proc.stdin.flush()
            ident,kind,n=proc.stdout.readline().split()
            assert kind==b"blob"
            raw=proc.stdout.read(int(n))
            assert proc.stdout.read(1)==b"\n"
            disk=path.read_bytes()
            if raw!=disk:
                assert raw==disk.replace(b"\r\n",b"\n"),rel
                changed+=1
            digest.update(mod.encode()+b"\0"+sha256(raw).digest())
    finally:
        proc.stdin.close()
        proc.wait()
        proc.stdout.close()
    assert proc.returncode==0
    assert "Local source digest "+digest.hexdigest() in log
    assert log.count("joint kernel replay complete")==2 and "All requested checks passed" in log
    print("IBLP-PTO-Lean",git(REPO,"rev-parse","HEAD").decode().strip())
    print(snap,len(graph),"modules",changed,"CRLF conversions")
    print("matches recorded digest",digest.hexdigest())
    print("The two kernel replays are upstream records. No new kernel replay performed.")
if __name__=="__main__":
    audit_iblp()
