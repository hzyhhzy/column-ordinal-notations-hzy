"""Cross-check the local J, Phi and interval views using actual expansions."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_maximum import sample
from phi_index import diagonal, enclosing, maximum
from gwc_phi import Col, counts, expand


def digits(D):
    return ','.join(map(str,counts(D))) or '0'


def interval(D,d,r):
    P,equals = maximum(D)
    p = str(len(P)) if all(not x.rows for x in P) else f'J({digits(P)})'
    f = f'Φ[{d},{r}]'
    a = f'J({digits(D)})'
    if equals:
        return f'{a} = {f}({p})'
    q = p+'+1' if p.startswith('J') else str(int(p)+1)
    return f'{f}({p}) < {a} < {f}({q})'


def packet(d,r,D,W):
    # One extra application uses *all* prefixes of the previous chain.
    U = enclosing(W,range(len(W)+1),d,r)
    return [d,r,digits(D),digits(W),digits(U),interval(D,d,r),interval(W,d,r)]


JS = r"""
const assert=require("node:assert/strict"),fs=require("node:fs");
const G=require("./GWC-Phi.ne-rewritten.js");
const P=G.display.from_display, T=G.display_equiv["Φ区间"], A=G.display_equiv["幂式"];
const end=Date.now()+120000;
let k=0,large=0;
for(const raw of fs.readFileSync(0,"utf8").trim().split("\n")){
  assert(Date.now()<end);
  const [d,r,D,W,U,p,q]=JSON.parse(raw),v="["+d+","+r+"]";
  const proj=(s)=>[1,d+1,...Array(r-1).fill(4),...s.split(",").map(x=>String(BigInt(x)+2n))].join(",");
  const X=P("J"+v+"("+D+")"),Y=P("Phi"+v+"("+D+")"),Z=P("Φ"+v+"^2("+D+")");
  assert.equal(X.join(","),proj(D));
  assert.equal(Y.join(","),proj(W));
  assert.equal(Z.join(","),proj(U));
  assert.equal(T.plain(X),p);
  assert.equal(T.plain(Y),q);
  assert.equal(P("Φ"+v+"("+D+")[2]").join(","),G.FS(Y,2).join(","));
  large+=Y.some(x=>typeof x==="string");
  if(++k%23===0)assert(!/undefined|NaN/.test(A.plain(Z)));
}
assert.equal(P("Phi(1,2)").join(","),"1,3,3,5,8");
assert.equal(P("Phi[2,1]^3(0)").join(","),"1,3,3,5,9");
assert.equal(A.plain(P("Phi(1,3,5,7,10,1)")),"ε[λ+Φ[2,1](J[2,1](1,3,5,7,10,1))]");
for(const s of ["Phi(1,4)","Phi[2,0](1)","J(0,1)","J^2(1)","Phi^5000(0)","Phi(1,0)","Phi(1,2,9)"])assert.throws(()=>P(s));
assert(large>0);
console.log({forests:k,large});
"""


def run(n):
    with tempfile.TemporaryFile('w+',encoding='utf-8',newline='\n') as f:
        def test(*args):
            f.write(json.dumps(packet(*args),ensure_ascii=False)+'\n')
            if f.tell()>100000000:
                raise RuntimeError("test size limit")
        for d,r,F,W,_,G,U in sample(n,1482):
            test(d,r,F,W)
        for m in (54,64,81,128):
            F = diagonal(m)
            W = diagonal(m+1)
            test(2,1,F,W)
            B = F[:-1]+(Col(),)
            ids=list(range(m))+[m-1]*(m-1)+[m]
            test(2,1,B,enclosing(B,ids))
            test(2,1,expand(F,3),expand(W,3))
        f.seek(0)
        subprocess.run(['node','--v8-pool-size=1','--max-old-space-size=640','-e',JS],
                       env={**os.environ,'UV_THREADPOOL_SIZE':'1'},stdin=f,timeout=160,
                       check=True,cwd=Path(__file__).resolve().parent)


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 6000)
