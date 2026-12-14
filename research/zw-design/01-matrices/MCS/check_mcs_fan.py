"""Bounded cross-check of Python vs the NER script with a single Node worker."""
import json
from collections import deque
from pathlib import Path
import subprocess
import sys
from time import monotonic
from random import Random

import mcs_fan as fan
from probe_loss import losses
from functools import partial

grouped="--grouped" in sys.argv
if grouped:
    import mcs_group as old
else:
    import mcs as old
expand=partial(fan.fs,grouped=grouped)

root = Path(__file__).resolve().parent
deadline = monotonic()+20
rng = Random(91233)
inputs = {}
stats = dict(cases=0, arity2=0, nesting=0, gaps=0, edges=0, different=0)
for m in range(1,6):
    for r in [2,3,4,None]:
        a=expand(fan.seed(m),4,r)
        assert len(a)-1-a[-1][-1][1][-1][0]==m*(4 if r is None else min(4,r-1))

queue=deque(fan.seed(m) for m in range(6))
x=fan.seed(2)
for index in (2,1,0,0,0,1,1,1,0,1,1,0):
    x=fan.fs(x,index)
assert x[-1][-1]==(0,((2,6),(3,7),(6,8)))
assert next(losses(x))[3]=={4,5}
if not grouped: queue.append(x)
for _ in range(420):
    a=fan.seed(rng.randrange(1,6))
    for k in range(12):
        if not a or len(a)>26 or sum(map(len,a))>44: break
        if k and a[-1] and rng.random()<0.23:
            a=a[:-1]+(a[-1][:rng.randint(1,len(a[-1]))],)
        if a[-1] and len(a[-1][-1][1])>1: queue.append(a)
        a=expand(a,rng.choice([0,1,1,2,2,3]) if k else rng.randrange(1,5))
        assert monotonic()<deadline
while queue and len(inputs)<1100:
    assert monotonic()<deadline
    a=queue.popleft()
    if a in inputs or len(a)>27 or sum(map(len,a))>90:continue
    inputs[a]=[]
    stats["cases"]+=1
    if a and a[-1]:
        h,f=a[-1][-1]
        c,p=f[0][0],f[-1][0]
        stats["nesting"]+=len(f)>1
        stats["gaps"]+=len(f)<p+1-c
    prev=()
    for n in range(4):
        b=expand(a,n)
        assert expand(a,n,2)==old.fs(a,n)
        stats["arity2"]+=1
        if n==1:assert old.fs(a,n)==b
        if a: assert fan.key(b)<fan.key(a)
        assert b[:len(prev)]==prev
        prev=b
        for j,w in enumerate(b[len(a)-1:],len(a)-1):
            for h,g in w:
                u,p=g[0][0],g[-1][0]
                assert g[-1][1]==j and h<=u+1
                dom=set(dict(g))
                if grouped: assert len(dom)==p-u+1
                assert all(x<y and (y>=p or y in dom) for x,y in g)
                assert all(x<xx and y<yy for (x,y),(xx,yy) in zip(g,g[1:]))
        if len(b)<=27 and len(queue)<2800:queue.append(b)
        if len(b)>80 or sum(map(len,b))>640:continue
        inputs[a].append((n,fan.show(b)))
        stats["different"]+=int(old.fs(a,n)!=b)
        if a:stats["edges"]+=1

js=r"""
const M=require('./MCS-fan.ne-rewritten.js'),assert=require('node:assert/strict');
const data=JSON.parse(require('fs').readFileSync(0,'utf8'));
const init=M.init();
for(let i=1;i<init.length;i++)assert(M.compare(init[i-1],init[i])>0);
let counts=0,states=0,edges=0;
for(const [s,children] of data) {
  const a=M.display.from_display(s);
  assert.equal(M.display.plain(a),s);
  for(const k of ['竖排箭头','多列对应']) {
    const v=M.display_equiv[k];
    assert.deepEqual(v.from_display(v.plain(a)),a);
    assert(!/undefined|NaN/.test(v.html(a)+v.latex(a)));
  }
  if(a.length<=8&&counts<130) {
    const count=M.display_equiv['计数序列'];
    const text=count.plain(a);
    if(!text.includes('?')) {
      assert.deepEqual(count.from_display(text),a);
      counts++;
    }
  }
  for(const [n,want] of children) {
    const b=M.FS(a,n);
    assert.equal(M.display.plain(b),want);
    if(a.length){assert(M.compare(b,a)<0);edges++;}
  }
  states++;
}
console.log({states,edges,counts});
"""
print(stats,flush=True)
if grouped: js=js.replace("MCS-fan.ne-rewritten.js","MCS-fan-grouped.ne-rewritten.js")
subprocess.run(["node","--single-threaded","--v8-pool-size=1","--max-old-space-size=192","-e",js],
               cwd=root,input=json.dumps([(fan.show(a),b) for a,b in inputs.items()]),
               text=True,encoding="utf-8",timeout=18,check=True)
