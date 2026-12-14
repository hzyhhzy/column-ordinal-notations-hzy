"use strict";
const {E}=require("./e0-prefix.cjs"), M=require("./MCS-grouped.ne-rewritten.js");
const {check,simulate,expose}=require("./grouped-e0-upper.cjs");
const assert=require("node:assert/strict");
const single=A=>A.map(w=>w.filter(x=>x[1].length===2));
const root=E.FS(E.FS("Limit",3),2);
const stats={states:0,edges:0,open:0,hidden:0,intermediate:0};
const V=expose(root,1,E.debug.parseOrd("ω^ω+1"),stats);
assert(E.compare(V,root)<0);
console.log(E.debug.exprToPlain(V));
const queue=[],seen=new Set(),deadline=Date.now()+14000;
function add(real,H) {
  const A=single(real),key=JSON.stringify(real);
  check(H,A);
  if(!seen.has(key)&&A.length<=15&&queue.length<2200) {
    queue.push([real,A,H]);seen.add(key);
  }
}
for(let n=0;n<=10;n++)add(M.FS(null,n),E.FS(V,3*n+1));
for(const [real,A,H] of queue) {
  if(stats.states>=1600||Date.now()>deadline) break;
  assert(process.memoryUsage().rss<400*1024*1024);
  stats.states++;
  if(!A.length)continue;
  const ctrl=A.at(-1).at(-1);
  if(ctrl&&ctrl[0]===ctrl[1][0]+1) stats.open++;
  if(real.at(-1).length>A.at(-1).length) stats.hidden++;
  // Crop the multi-pair tail only at the active column, using the prefix lemma.
  const ready=real.slice(0,-1).concat([A.at(-1)]);
  let previous=[];
  for(let n=0;n<=3;n++) {
    const B=M.FS(ready,n),K=simulate(H,A,n,stats);
    assert.deepEqual(single(B),single(M.FS(A,n)));
    assert(E.compare(K,H)<0);
    assert.deepEqual(K.slice(0,previous.length),previous);
    add(B,K);stats.edges++;previous=K;
  }
}
console.log(stats);
// The forgotten tail matters. The complete step strictly increases its projection.
const X=M.FS(M.FS(null,2),1),Y=M.FS(X,1);
assert(M.compare(Y,X)<0);
assert(M.compare(single(Y),single(X))>0);
console.log("projection reversal",JSON.stringify(X),JSON.stringify(Y));
