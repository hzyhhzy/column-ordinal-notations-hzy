"use strict";
// Test the additive-index epsilon family, including the literal FS identities.
const assert=require("node:assert/strict");
const R=require("./Fold-BM.ne-rewritten.js");
const {parse,epsilon,chunks,unchunk,decode,counts}=R.fold;
const D=R.compare, F=R.FS;
let cases=0,steps=0;
function check(k,ws){
  const x=chunks(k,ws);
  assert.deepEqual(unchunk(x),{k,words:ws});
  assert.deepEqual(counts(decode(x)),x);
  const h=ws.at(-1);
  if(!h.length){
    assert.deepEqual(F(x,0),ws.length===1?[1,k,2,k+1]:chunks(k,ws.slice(0,-1)));
    steps++;
    const r=x.slice(2,-1);
    for(const n of [1,2,4]){
      const y=[1,k];
      for(let j=0;j<=n;j++)y.push(...r.map(d=>d+j));
      assert.deepEqual(F(x,n),y);
      steps++;
    }
  }else for(const n of [0,1,2,4]){
    const repl=R.is_limit(h)?[F(h,n)]:Array(n+1).fill(h.slice(0,-1));
    const y=chunks(k,ws.slice(0,-1).concat(repl));
    assert.deepEqual(F(x,n),y);
    steps++;
  }
  cases++;
}
function* oneRow(c,d){
  try{parse(c.join(","));}catch(e){if(e instanceof SyntaxError)return;throw e;}
  yield c;
  if(d)for(let j=1;j<=c.at(-1)+1;j++)yield* oneRow(c.concat([j]),d-1);
}
for(const k of [3,4,5,8]){
  for(const x of oneRow([1],6)){
    const v=epsilon(k,x);
    const w=unchunk(v);
    assert.equal(w.k,k);
    if(R.is_limit(x))for(const i of [0,1,3]){
      assert.deepEqual(F(v,i),epsilon(k,F(x,i)));steps++;
    }
    cases++;
  }
  const p=epsilon(k,parse("E0"));
  for(let i=0;i<6;i++)assert.deepEqual(F(p,i),epsilon(k,Array.from({length:3+i},(_,j)=>j+1)));
  const xs=["0","1","1,1","ω","1,2,1","1,2,3","E0","Z0","PW","G0","BHO","BO","BM3","λ",
      "EL","1,3,6","1,3,7","T3","T4","TBMS","ET","S4","S5"].map(parse).filter(x=>D(x,[1,k])<=0);
  for(const x of xs){
    check(k,[x]);
    if(!D(x,[1,k]))continue;
    for(const y of xs)if(D(x,y)>=0)check(k,[x,y]);
  }
}
for(const [a,b] of [["E(E0)[0]","E(1,2,3)"],["E(1,2,3,3)[0]","EWW"],
    ["E4(1)","ET"],["L3(0)","EL"],["L3(ω)","E(1,2,3)"],["L4(T3)","1,4,2,5,4,5,7,14"],
    ["L3(BO/ω/0)","1,3,2,4,4,5,6,8,12,4,5,6,4"]])assert.deepEqual(parse(a),parse(b));
for(const bad of ["L3(ω/BO)","L3(T3)","L4(T/T)","E(E0/1)","L3(0/)","E(1,2,5)","L2(0)"])
  assert.throws(()=>parse(bad));
console.log({cases,steps});
