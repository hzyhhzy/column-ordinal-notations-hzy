"""Compare the adapter to the Python reference. Single Python process,
then single-threaded Node with a one-worker pool. No third-party packages.
"""
from support import fs,code,text,cmp,examples,islim,raw,G,W,E,one
from check_v import universe,cmp_to_key
from gwc_bridge import to_g,L,untree
from pathlib import Path
import sys,json,subprocess,os,random

def cases(n):
    yield from sorted(sum(universe(n),[]),key=cmp_to_key(cmp))
    yield from examples().values()
    r=random.Random(207)
    for i in range(630):
        z=raw(None,r.randint(4,10))
        for j in range(r.randint(3,20)):
            if len(z)>65 or not z:break
            z=raw(z,r.choice([0,1,1,2,3,3,4,5]))
        if len(z)<=90:yield [(None,z)]
    for e in sum(universe(5),[]):
        if all(t[0]==[] for t in e):
            a=E(L+e+one)
            for j in range(4):yield fs(a,j)

def main(n):
    a=None
    data=[]
    ok=0
    for b in cases(n):
        try:g=to_g(b);ok+=1
        except ValueError:g=None
        data.append([text(b),code(b),[code(fs(b,j)) for j in range(4)],islim(b),g,cmp(a,b)])
        a=b
    env={**os.environ,'UV_THREADPOOL_SIZE':'1'}
    p=subprocess.run(['node','--single-threaded','--v8-pool-size=1','--max-old-space-size=350',
                      str(Path(__file__).with_suffix('.cjs'))],
                     env=env,timeout=130,input=json.dumps(data,separators=(',',':')),
                     text=True,encoding='utf8',stdout=subprocess.PIPE,check=True)
    assert json.loads(p.stdout)==dict(records=len(data),matched=ok)
    print('Python / Node OK',p.stdout)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 6)
