"""Cross-check the NER adapter against the 30-line core. Node runs after Python's search."""
import sys, time, random, json, hashlib, os, subprocess
from pathlib import Path
clean='--one' in sys.argv
zero='--zero' in sys.argv
if clean:
    sys.argv.remove('--one')
    from zw_delta1 import fs,key
elif zero:
    sys.argv.remove('--zero')
    from zw_delta0 import fs,key
else:
    from zw_delta import fs,key

def table(a):
    result=[]
    size=0
    for h,w,p in a:
        r=[]
        size+=1+2*len(w)
        if size>6500: return None
        for t,i,f in w:
            size+=len(f)
            if size>6500:return None
            r.append(f"{t}/{i}/"+('.'.join(map(str,f)) or '-'))
        result.append(f"[{h}"+(f"@{p}" if p>=0 else '')+('|'+';'.join(r) if r else '')+']')
    return ''.join(result) if a else '0'

def pack(x): return json.dumps(x,separators=(',',':'))
def update(h,x): h.update((pack(x)+'\n').encode())
def data(a): return [key(a)[1],table(a),key(fs(a,3))[1]]

def main(cap):
    start=time.monotonic()
    h=hashlib.sha256()
    g=hashlib.sha256()
    a=fs(None,cap)
    n=0
    while a:
        d=data(a)
        assert d[1]
        update(g,d)
        update(h,d[0])
        n+=1
        a=fs(a,cap-len(a)+1)[:cap]
        if not n%2048: assert time.monotonic()-start<100
    paths=[]
    r=random.Random(24137)
    for _ in range(2400):
        path=[r.randint(3,10)]
        a=fs(None,path[0])
        for _ in range(r.randint(2,19)):
            if not a or len(a)>90: break
            k=r.choice([0,1,1,2,2,3,4,6])
            a=fs(a,k)
            path.append(k)
        if len(a)<=200:
            paths.append([path,*data(a)])
    report=dict(cap=cap,n=n,words=h.hexdigest(),records=g.hexdigest(),paths=len(paths))
    env={**os.environ,'UV_THREADPOOL_SIZE':'1'}
    p=subprocess.run(['node','--single-threaded','--v8-pool-size=1','--max-old-space-size=420',
                      str(Path(__file__).with_suffix('.cjs')),str(cap),'one' if clean else 'zero' if zero else 'base'],
                     input=pack(paths), text=True,encoding='utf-8',stdout=subprocess.PIPE,
                     env=env,timeout=100,check=True)
    assert json.loads(p.stdout)==report, (p.stdout, report)
    print('Python / Node OK', report)

if __name__ == '__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 12)
