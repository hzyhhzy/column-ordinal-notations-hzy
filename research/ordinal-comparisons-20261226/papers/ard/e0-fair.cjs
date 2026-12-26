'use strict';
// Run with Node 24+, no dependencies. Internal columns and support addresses are one-based.
// Exposing a huge row uses the proven finite normalization macro, not a bounded search.
const fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const assert=require('node:assert/strict');
const raw=fs.readFileSync(path.join(__dirname,'../../tmp/refs/ne-rewritten/src/notations/MN/e0MN.ts'),'utf8');
const source=raw.slice(raw.indexOf('type Term ='),raw.indexOf('function shortExpansion'));
const ner=vm.runInNewContext(require('node:module').stripTypeScriptTypes(source)+
  '\n({FS,down,ordCompare,exprCompare,isLegalExpr,seed:infinity_FS,ordFS,shiftOrdNumbers})',{}, {timeout:2000});
let seed=0x3454567;
const draw=n=>{assert(n>0);seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>4)%n};
const cnt={starts:0,resets:0,payments:0,interior:0,properDiscount:0,wordPrices:0,letters:0,
  exposures:0,pivots:0,exactDown:0,fs:0,checkedPositive:0,maxPoints:0,maxWidth:0};
const z=[],mono=(exp,coeff=1)=>({exp,coeff}),nat=x=>x?[mono(z,x)]:z;
const one=nat(1),two=nat(2),omega=[mono(one)],TOP=Infinity;
const eq=(x,y)=>assert.equal(JSON.stringify(x),JSON.stringify(y));
const lt=(x,y)=>ner.ordCompare(x,y)<0;
function high(q,p){ // Strict tuple comparison, where null is the global maximum price.
  if(q===null)return false;
  if(p===null)return true;
  for(let j=0;j<Math.min(q.length,p.length);j++)
    for(let k=0;k<2;k++)if(q[j][k]!==p[j][k])return q[j][k]<p[j][k];
  return q.length<p.length;
}
function move(q,f){return q===null?q:q.map(([t,v])=>[f(t),v===TOP?TOP:f(v)])}
function encode(q,d){
  const terms=q===null?[mono([mono(two)])]:q.map(([t,v])=>{
    const exponent=[mono(one,d[t]+1)];
    if(v===TOP)exponent.push(mono(z));
    return mono(exponent,v===TOP?1:d[v]+1);
  });
  return [...terms,mono(z,3)];
}
const maxWord=k=>k<0?[]:[[k,TOP]];
function preceding(q,x,ceiling=x){ // Largest strictly lower price whose support is <=x.
  if(q===null)return maxWord(ceiling);
  if(!q.length)return undefined;
  const [[t,v],...rest]=q;
  if(t>ceiling)return maxWord(ceiling);
  if(v!==TOP && v<=x && rest.length)
    return [[t,v],...preceding(rest,x,t-1)];
  const c=Math.min(v-1,x);
  return c<0?maxWord(t-1):[[t,c],...maxWord(t-1)];
}
function randomPrice(x){
  const points=[];
  for(let t=x;t>=0 && points.length<6;t--){
    if(!draw(3) && t>0)continue;
    const v=draw(6)?draw(x+1):TOP;
    points.push([t,v]);
    if(v===TOP || !draw(3))break;
  }
  return points;
}
function checkPrice(q,x){
  if(q===null)return;
  q.forEach(([t,v],i)=>{
    assert(0<=t && t<=x && (!i || t<q[i-1][0]));
    assert(v===TOP?i+1===q.length:v>=0 && v<=x);
  });
}
function reaches(G,a,b,t){
  const todo=[b],seen=new Set();
  while(todo.length){
    const v=todo.pop();
    if(v===a)return true;
    if(v<a || seen.has(v))continue;
    seen.add(v);
    for(const edge of G[v-1])if(!lt(edge.x,t))todo.push(edge.a);
  }
  return false;
}
function step(G,m){
  const H=ner.FS(G,m);
  cnt.fs++;
  assert(ner.exprCompare(H,G)<0 && ner.isLegalExpr(H));
  return H;
}
function expose(G,a,t,exact=false){
  assert(reaches(G,a,G.length,t));
  cnt.exposures++;
  const start=G;
  while(true){
    const C=G.at(-1),j=C.findIndex(p=>!lt(p.x,t));
    assert(j>=0);
    const v=C[j].a;
    assert(v>=a);
    G=[...G.slice(0,-1),[...C.slice(0,j),{a:v,x:t}]];
    assert(ner.isLegalExpr(G));
    if(v===a)break;
    G=ner.down(G); cnt.pivots++;
    assert(reaches(G,a,G.length,t));
  }
  if(exact){
    let A=start;
    while(JSON.stringify(A.at(-1))!==JSON.stringify(G.at(-1))){
      assert(cnt.exactDown<100000);
      A=ner.down(A);cnt.exactDown++;
    }
    eq(A,G);
  }
  return G;
}
function audit(p){
  const {G,d,x,S,k,F}=p;
  assert.equal(S+k,G.length);
  assert(ner.isLegalExpr(G));
  cnt.maxWidth=Math.max(G.length,cnt.maxWidth);
  cnt.maxPoints=Math.max(d.length,cnt.maxPoints);
  const slots=d.flatMap(a=>[a,a+1]);
  assert(slots[0]>4 && slots.at(-1)<S);
  for(let i=1;i<slots.length;i++)
    assert(slots[i-1]<slots[i] && reaches(G,slots[i-1],slots[i],two));
  assert(reaches(G,slots.at(-1),S,one) && reaches(G,d[x],S,two));
  for(let j=S+1;j<=S+k;j++)assert(reaches(G,j-1,j,one));
  for(const [a,b,q] of F){
    checkPrice(q,a);assert(a<b && b<d.length);
    assert(reaches(G,d[a],d[b],encode(q,d)));
    cnt.checkedPositive++;
  }
}
function start(){
  cnt.starts++;
  const p={G:step(ner.seed(3),9),d:[5,7],x:1,S:9,k:1,F:[[0,1,null]]};
  audit(p);return p;
}
function prepare(p,m){
  p.G=step(expose(p.G,p.S,two),m);
  p.k=m;
  audit(p);
}
function pay(p){
  const {G,d,S,x,k,F}=p,L=G.length;
  assert(k>0);
  const [c,u,cap]=F[draw(F.length)];
  const ask=randomPrice(c);
  const q=draw(4) && high(ask,cap)?ask:cap;
  const a=d[c],b=d[u],t=encode(q,d),D=L-a;
  const newName=i=>i<c?i:i+u-c;
  const oldEdges=F.map(([v,w,r])=>[newName(v),newName(w),move(r,newName)]);
  const left=F.filter(([v,w])=>w<u);
  const ends=[];
  for(const [v,w,r] of F)if(w===u){
    const z=high(r,q)?r:preceding(q,v);
    if(z!==undefined){
      checkPrice(z,v);assert(high(z,q) && !high(r,z));
      assert(lt(encode(z,d),t));ends.push([v,u,z]);
    }
  }
  const H=ner.down(expose(G,b,one));
  eq(H.at(-1),G[b-1]);
  p.G=step(expose(H,a,t),1);
  p.F=[...oldEdges,...left,...ends];
  p.d=[...d.slice(0,u),...d.slice(c).map(v=>v+D)];
  p.S=S+D;p.x=newName(x);p.k=k-1;
  cnt.payments++;
  if(u+1<d.length)cnt.interior++;
  if(high(q,cap))cnt.properDiscount++;
  if(q && q.length){cnt.wordPrices++;cnt.letters+=q.length}
  audit(p);
}
function reset(p){
  assert.equal(p.k,0);
  const {G,d,x,S}=p;
  assert(x>0);
  p.G=step(expose(G,d[x],two),1).slice(0,S+1);
  p.k=1;p.x=x-1;
  assert(reaches(p.G,S,S+1,two));
  cnt.resets++;audit(p);
}
module.exports={ner,draw,cnt,mono,nat,one,two,omega,TOP,eq,lt,reaches,step,expose};
if(require.main===module){
for(let length=4;length<=11;length++){
  const G=step(ner.seed(1),length-1);
  for(let a=2;a<length;a++)expose(G,a,one,true);
}
function allWords(x,t=x){
  const A=[[]];
  for(let i=0;i<=t;i++){
    const tail=allWords(x,i-1);
    for(let v=0;v<=x;v++)for(const q of tail)A.push([[i,v],...q]);
    A.push([[i,TOP]]);
  }
  return A;
}
for(let x=0;x<=3;x++){
  const d=[5,7,9,11],A=[...allWords(x),null];
  for(let i=1;i<A.length;i++){
    assert(high(A[i-1],A[i]) && lt(encode(A[i-1],d),encode(A[i],d)));
    for(let a=0;a<=x;a++){
      const legal=q=>q.every(([t,v])=>t<=a && (v===TOP||v<=a));
      const best=A.slice(0,i).findLast(legal);
      assert.deepEqual(preceding(A[i],a),best);
      cnt.lowerPrice=(cnt.lowerPrice||0)+1;
    }
  }
}
for(let trial=0;trial<48;trial++){
  const p=start();
  for(let i=0;i<3;i++){
    const old=p.G,n=1+draw(3);
    prepare(p,n);
    for(let j=0;j<n;j++)pay(p);
    if(p.x===0)break;
    reset(p);
    assert(ner.exprCompare(p.G,old)<0);
  }
}
assert(cnt.resets && cnt.interior && cnt.wordPrices && cnt.properDiscount);
console.log(JSON.stringify(cnt,null,2));
}
