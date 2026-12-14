"use strict";
const assert=require("node:assert/strict");
const {E}=require("./e0-prefix.cjs"), M=require("./MCS-grouped.ne-rewritten.js");
const U=E.FS("Limit",2), P=M.FS(null,1);
const lam=E.debug.parseOrd("ω^ω");
const f=i=>3*i+2;
const power=(n,q)=>({exp:[{exp:[],coeff:n}],coeff:q});
function cmp(x,y) {
  for(let i=0;i<Math.min(x.length,y.length);i++) {
    const d=cmp(x[i].exp,y[i].exp)||x[i].coeff-y[i].coeff;
    if(d) return d;
  }
  return x.length-y.length;
}
function psi(stack) {
  let out=[];
  for(let i=0,j;i<stack.length;i=j) {
    j=i+1;
    while(j<stack.length && stack[i]===stack[j]) j++;
    const q=j-i,a=Math.floor((Math.sqrt(8*q+1)-1)/2),b=q-a*(a+1)/2;
    out.push(power(f(stack[i]),a));
    if(b) out.push(power(f(stack[i])-1,b));
  }
  return out;
}
function demands(col,j) {
  let last=j,rep=0,stack=[];
  return col.map(([h,v])=>{
    const p=v[0];
    assert(v.length===2&&v[1]===j&&p<=last&&h<=p+1);
    if(h===p+1) {
      assert.equal(col.length,1);
      return [f(p),lam];
    }
    rep=p===last?rep+1:1;
    assert(rep<=p+1);
    last=p;
    while(stack.length&&stack.at(-1)<h) stack.pop();
    stack.push(h);
    return [f(p),psi(stack)];
  });
}
function ancestor(H,u,v,beta) {
  const todo=[u], seen=new Set();
  while(todo.length) {
    const a=todo.pop();
    if(a===v) return true;
    if(a<v||seen.has(a)) continue;
    seen.add(a);
    for(const r of H[a]) if(cmp(r.x,beta)>=0) todo.push(r.a-1);
  }
  return false;
}
function check(H,A) {
  assert.equal(H.length,3*A.length);
  assert(E.debug.isLegalExpr(H));
  A.forEach((col,j)=>{
    for(const [v,beta] of demands(col,j)) assert(ancestor(H,f(j),v,beta));
  });
}
function expose(H,v,beta,stats) {
  for(let i=0;i<H.length;i++) {
    const w=H.at(-1), k=w.findIndex(r=>cmp(r.x,beta)>=0);
    assert(k>=0&&w[k].a>v);
    const pre=H.slice(0,-1).concat([[...w.slice(0,k),{a:w[k].a,x:beta}]]);
    assert(E.compare(pre,H)<=0);
    if(w[k].a===v+1) return pre;
    H=E.debug.down(pre);
    stats.intermediate++;
  }
  assert.fail("parent did not decrease");
}
function simulate(H,A,n,stats) {
  if(!n||!A.at(-1).length) {
    for(let i=0;i<3;i++) H=E.FS(H,0);
    return H;
  }
  const ctrl=demands(A.at(-1),A.length-1).at(-1);
  H=expose(H,...ctrl,stats);
  return E.FS(E.FS(E.FS(H,n),0),0);
}
function run() {
  const deadline=Date.now()+16000,stats={states:0,edges:0,intermediate:0,multiple:0};
  const todo=[],seen=new Set();
  function queue(A,H) {
    const key=JSON.stringify(A);
    if(!seen.has(key)&&A.length<=13&&todo.length<2300) {
      todo.push([A,H]);seen.add(key);
    }
  }
  for(let n=0;n<=9;n++) {
    const A=M.FS(P,n),H=E.FS(U,f(n));
    check(H,A);queue(A,H);
  }
  for(const [A,H] of todo) {
    if(stats.states>=1800||Date.now()>deadline) break;
    assert(process.memoryUsage().rss<400*1024*1024);
    stats.states++;
    if(!A.length) continue;
    if(A.at(-1).length>1) stats.multiple++;
    let prev=[];
    for(let n=0;n<=3;n++) {
      const B=M.FS(A,n),K=simulate(H,A,n,stats);
      assert(E.compare(K,H)<0);
      assert.deepEqual(K.slice(0,prev.length),prev);
      check(K,B);stats.edges++;queue(B,K);prev=K;
    }
  }
  console.log(stats);
}
if(require.main===module) run();
module.exports={cmp,ancestor,expose,psi,check,demands,simulate};
