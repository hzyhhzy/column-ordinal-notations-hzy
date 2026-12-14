"use strict";
const assert=require("node:assert/strict");
const M=require("./MCS-grouped.ne-rewritten.js");
const L=M.display, C=M.display_equiv["计数序列"], A=M.display_equiv["竖排箭头"];
const samples=JSON.parse(require("fs").readFileSync(0,"utf8"));
let prev, counted=0, decoded=0;
assert.throws(()=>L.from_display("[][][][0>2,1]"));
for(const [s,n,ys] of samples){
  const x=L.from_display(s);
  if(prev) assert(M.compare(prev,x)<0);
  prev=x;
  assert.equal(L.plain(x),s);
  assert.deepEqual(A.from_display(A.plain(x)),x);
  assert(!/undefined|NaN/.test(A.html(x)));
  ys.forEach((want,k)=>assert.equal(L.plain(M.FS(x,k)),want));
  if(n!==null) {
    const z=C.plain(x);
    assert.equal(z.split(",").at(-1),String(n));
    counted++;
    if(x.length<=10 && z.split(",").every(t=>Number(t)<=60)){
      assert.deepEqual(C.from_display(z),x);
      decoded++;
    }
  }
}
console.log({samples:samples.length, crossChecks:4*samples.length,counted,decoded});
