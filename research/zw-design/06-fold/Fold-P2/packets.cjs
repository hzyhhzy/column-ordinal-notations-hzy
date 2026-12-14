/* Cross-check positions inside the actual exponent, in addition to the external counts. */
"use strict";
const R=require("./Fold-P2.ne-rewritten.js");
const {parse,decode,step,counts}=R.fold;
const fs=require("node:fs"),assert=require("node:assert/strict");
const eq=assert.deepEqual;
const cases=fs.readFileSync(process.argv[2]||"observations.jsonl","utf8").trim().split(/\r?\n/);
let inner=0,steps=0;
for(const line of cases){
  const z=JSON.parse(line),c=parse(z.a+z.u.map(n=>"["+n+"]").join(""));
  eq(c,z.c);
  let H=decode(c);
  for(let i=0;i<3;i++)H=step(H,1);
  const W=H.at(-1)[0][1].at(-1);
  eq(W.length,3);eq(W.at(-1)[0][2],-1);
  const K=step(W,2);
  eq(K.length,W.length+2*z.m);
  for(let t=0;t<2*z.m;t++){
    const A=K.slice(0,W.length+t+1);
    const B=step(A,2);
    eq(A.at(-1)[0][2],t<z.m?-2:-3);
    eq(counts(B),z.inner[t]);
    const first=counts(step(A,1));
    eq(counts(B).slice(0,first.length),first);
    assert(R.compare(counts(B),counts(A))<0);
    inner++;
  }
  for(const [k,d] of z.fs){
    eq(counts(step(H,k)),d);
    eq(R.FS(counts(H),k),d);
    eq(counts(decode(d)),d);
    steps++;
  }
}
console.log({examples:cases.length,inner,steps});
