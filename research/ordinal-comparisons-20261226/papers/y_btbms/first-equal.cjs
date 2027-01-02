'use strict';
// Two finite tests. Explicit native witnesses, then a simultaneous simulation.
// In the latter, q-calls are always trimmed to one or two entry roots.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y,walkTo}=require('./bridge.cjs');
const {F,G}=require('./capsule.cjs');
const {chain,H,Y17}=require('./chain.cjs');
const {prefix,alter}=require('./pricing.cjs');
const {B17,shape,R}=require('./extended.cjs');
const {relativeBlock}=require('./forest.cjs');
const hit={},cnt=(k,i=1)=>hit[k]=(hit[k]||0)+i;
const eq=(u,v)=>same.deepStrictEqual(u,v);
const e=(value,height=[])=>({value,height}), bare=i=>[e(i)], dual=i=>[e(i),e(0)];
const height=(v,h)=>alter(h,v-2), f=n=>chain(2,n), w=[bare(2)];
const replace=(a,c)=>a.slice(0,-1).concat([c]);
const sk=n=>G(B17,n), ph=n=>G(H,n-1);
function actual(a,b,label='path'){
  if(B.compare(a,b)===0){eq(a,b);return}
  const ns=walkTo(a,b,3000,36);
  eq(ns.reduce(G,a),b);cnt(label);cnt('nativeSteps',ns.length);
}

function initLine(a,n,len,verify){
  const j=a.length-1,p=j-1;
  eq(a.at(-1),[e(p,chain(j,n+1))]);
  const t=replace(a,[e(p,chain(j,n)),e(p)]);
  if(verify)actual(a,t,'seed');
  const r=len?G(t,len):a.slice(0,-1);
  eq(r,a.slice(0,-1).concat(Array.from({length:len},(_,i)=>[e(j+i-1,chain(j+i,n))])));
  return r;
}
function native(max){
  for(let n=1;n<=max;n++){
    actual(ph(n+1),ph(n).concat([bare(2)]),'auxExtend');
    const b=sk(n+1),target=replace(b,[e(2,chain(3,n).concat([bare(3)]))]);
    actual(b,target,'realExtend');
    const a=initLine(b,n,2,true);
    eq(a.slice(0,-1),sk(n));
    const d=replace(a,dual(3));actual(a,d,'forceQ');
    const power=G(d,1);
    eq(power,sk(n).concat(relativeBlock(sk(n),4,3)));cnt('power');
    if(n>=2) initLine(ph(n+2),n,2*n,true);
  }
  // Relative rank parameters in a shadow. The preceding V is a dual;
  // after the marked block another V has just been removed.
  const blocks=[[[]],[[],[]],B.parse('(0)(1)'),B.parse('(0)(1,1)'),R.slice(0,2)];
  for(const u of blocks){
    const letter=[dual(2)].concat(relativeBlock(u,4,3));
    const request=letter.concat([bare(2)]);
    actual(ph(3),prefix.concat(request),'paramAux');
    const a=sk(4),entry=h=>e(2,height(3,h));
    const b=replace(a,[entry(request)]);
    actual(a,b,'paramReal');
    const c=G(b,2);
    eq(c,replace(a,Array(3).fill(entry(letter))));
    const d=replace(c,[entry(letter),entry(letter),entry(f(1)),entry(w),entry(w),e(2),e(2)]);
    // f(1) can be larger than the block with a single bare column.
    if(B.compare(letter,f(1))>0)actual(c,d,'paramMixed');
  }
}
function cmp(a,b){
  for(let j=0;j<Math.min(a.length,b.length);j++){
    const v=B.compare(a[j],b[j]); if(v)return v;
  }
  return a.length-b.length;
}
function add(a,b){
  const u=a.slice();
  while(u.length&&B.compare(u.at(-1),b)<0)u.pop();
  u.push(b);return u;
}
function heads(a,j){
  let end=[];
  return a[j].map(({value:p,height:h})=>({p,end:end=add(end,alter(h,2-j))}));
}
function greedy(a,x,y,d){
  while(x>y){
    const h=heads(a,x).find(z=>cmp(z.end,d)>=0);
    if(!h)return false;
    assert(h.p<x);
    x=h.p;
  }
  return x===y;
}
function remainder(old,d){
  let i=0;
  while(i<old.length&&i<d.length&&B.compare(old[i],d[i])===0)i++;
  const rest=d.slice(i);
  assert(cmp(rest.reduce(add,old),d)===0);
  return rest;
}
const sampleLimit=+process.env.SAMPLE||50;
function expose(a,y,d){
  const x=a.length-1,target=d.concat([[]]),bottom=a[x][0].value;
  assert(greedy(a,x,y,target));
  for(let j=0;j<x+1;j++){
    const r=heads(a,x),k=r.findIndex(z=>cmp(z.end,target)>=0);
    assert(k>=0);
    const p=r[k].p,old=k?r[k-1].end:[];
    const rest=remainder(old,d);
    const letter=alter(a[x][k].height,2-x);
    for(const g of rest)assert(B.compare(g,letter)<0);
    const u=replace(a,a[x].slice(0,k).concat(rest.map(g=>e(p,height(x,g))),[e(p)]));
    assert.equal(u[x][0].value,bottom);
    assert(cmp(heads(u,x).at(-1).end,target)===0);
    assert(B.compare(a,u)>=0);
    cnt('rewrites');
    const tag=rest.some(h=>h.length&&h[0].length===2&&
      (h.length!==2||h[1][0].height.length===0))?'mixedSamples':'samples';
    if((hit[tag]||0)<sampleLimit && a.length<16 && JSON.stringify(a).length<9000){
      actual(a,u,tag);
    }
    if(p===y)return u;
    assert(p>y);
    a=G(u,1).slice(0,x+1);cnt('via');
    assert(a.at(-1).length>0);
  }
  assert.fail('walk stalled');
}
function first(g,u){return g[u][1].length&&g[u][1][0]===g[u][0][0]}
function second(g,u){return g[u][1].length&&!first(g,u)}
function tip(g,u){return g[u][1][0]}
function chainTo(g,x,y,r){
  while(x>y&&g[x][0].length>r)x=g[x][0][r];
  return x===y;
}
function end(g,u){
  let j=u+1;
  while(j<g.length&&chainTo(g,j,u,0)){
    let v=j;while(g[v][0][0]>u)v=g[v][0][0];
    if(!second(g,v))break;
    j++;
  }
  return j;
}
function owners(g,j){
  const t=tip(g,j)??j,o=[];
  for(let u=g[t][0][0];u>=5;u=g[u][0][0]){
    const v=tip(g,u);
    if(first(g,u)&&chainTo(g,t,v,g[v][0].length))o.unshift(u);
  }
  return o;
}
function demand(s,j,r){
  let last=0,a=[];
  for(const u of owners(s.g,j)){
    const t=tip(s.g,u),z=s.g[t][0].length;
    if(z>r)break;
    assert(z>last);last=z;
    const h=s.A.get(u).slice(3);
    if(h.length)cnt('realOwner'); else cnt('emptyOwner');
    a=add(a,h.length?h:w);
  }
  return a.concat(Array(r-last+1).fill([]));
}
function C(s,j){return 3*(s.m-s.I[j])+2}
function address(u,j){if(j===1)return 0;return u===null?j-3:j-u+2}
function inspect(s,u,a){
  cnt(u===null?'main':'aux');
  const g=s.g,hi=u===null?g.length:end(g,u),lo=u===null?5:u+1;
  const i=j=>address(u,j);
  assert.equal(i(hi),a.length);
  if(u!==null){
    eq(a.slice(0,3),prefix);
    assert(B.compare(a,ph(C(s,u)))<=0);
  }
  for(let y=lo;y<hi;y++){
    const [P,U]=g[y],x=i(y),c=a[x];
    if(u!==null&&P[0]===u){eq(c,dual(2));continue}
    assert.equal(c[0].value,i(P[0]));
    if(P.length===1){eq(c,bare(i(P[0])));continue}
    const z=heads(a,x);
    for(let j=1;j<c.length;j++)assert(greedy(a,z[j-1].p,z[j].p,z[j-1].end.concat([[]])));
    for(let r=0;r<P.length;r++){
      const d=demand(s,y,r);
      assert(cmp(d,[f(C(s,y))])<0);
      assert(greedy(a,x,i(P[r]),d),'uncovered y='+y+' r='+r+' u='+u);
      cnt('prices');
    }
    if(U.length)assert(greedy(a,x,i(U[0]),[f(C(s,y)+1)]));
  }
}
function check(s){
  const g=s.g;
  assert.equal(g.length,s.I.length);
  inspect(s,null,s.b);
  const last=new Map();
  for(let u=5;u<g.length;u++)if(first(g,u)){
    const a=s.A.get(u),t=tip(g,u);
    inspect(s,u,a);
    if(last.has(t)){assert(B.compare(last.get(t),a)>=0);cnt('sameRoot')}
    last.set(t,a);
  }
  return s;
}
function start(m,verify=false){
  const y=F(Y17,m),g=shape(y),I=Array(5).fill(-1);
  const s={m,y,g,I,A:new Map(),b:initLine(sk(3*m+4),3*m+3,3*m+2,verify)};
  for(let i=0;i<=m;i++){
    const u=6+3*i;
    I.push(i,i,i);
    const k=C(s,u);
    s.A.set(u,i===m?prefix.concat([dual(2)]):initLine(ph(k),k-2,3*(m-i),verify));
  }
  return check(s);
}
function step(s,n,qcount=1,trim=Infinity){
  const x=s.y.length-1,[P,T]=s.g[x];
  const c=T[0]??P.at(-1),closure=n&&c===1&&P.length===2;
  if(n&&c===1&&!closure)return null;
  let y=F(s.y,n),I=s.I.slice(0,-1);
  if(closure){
    // Shorten H to its first root; for a pair, instead retain root
    // and first tip and take three [1] steps.
    y=y.slice(0,x+qcount);
    if(qcount===2)for(let j=0;j<3;j++)y=F(y,1);
    assert.equal(y.length,x+qcount);
    for(const p of shape(y).slice(x))eq(p,[[P[0]],[]]);
    I.push(...Array(qcount).fill(-1));cnt('pair',qcount-1);cnt('closure');
  }else if(n){
    for(let i=0;i<n;i++)I.push(...s.I.slice(c,x));
    cnt(T.length?(second(s.g,x)?'V':'U'):(P.length===1?'bottom':'plain'));
    if(P.length===1&&second(s.g,c))cnt('bottomV');
  }
  assert.equal(y.length,I.length);
  y=y.slice(0,trim);I=I.slice(0,trim);
  const g=shape(y),A=new Map();
  function project(u,a){
    const j=address(u,x);
    assert.equal(j,a.length-1);
    if(!n||u!==null&&P[0]===u)return a.slice(0,-1);
    if(P.length===1)return G(a,n);
    const d=T.length?[f(C(s,x))]:demand(s,x,P.length-1).slice(0,-1);
    const z=expose(a,address(u,c),d);
    if(!closure)return G(z,n);
    const p=address(u,P[0]);
    eq(z.at(-1),dual(p));
    const out=z.slice(0,-1).concat(Array.from({length:qcount},()=>bare(p)));
    const raw=G(z,1);
    eq(raw,z.slice(0,-1).concat(relativeBlock(z.slice(0,-1),j,p)));
    if((hit.localTrim||0)<10)actual(raw,out,'localTrim');
    return out;
  }
  const b=project(null,s.b).slice(0,address(null,y.length));
  const cache=new Map();
  for(let v=6;v<y.length;v++)if(first(g,v)){
    const u=v<x?v:c+(v-x)%(x-c);
    if(!cache.has(u)){
      const a=s.A.get(u);
      cache.set(u,end(s.g,u)===x+1?project(u,a):a);
    }
    const prev=s.A.get(u),a=cache.get(u).slice(0,3+end(g,v)-v-1);
    assert(B.compare(a,prev)<=0);
    if(x>=5&&second(s.g,x)&&P[0]===u){
      assert(B.compare(a,prev)<0);cnt('strict');
    }
    A.set(v,a);
  }
  assert(B.compare(b,s.b)<0);
  return check({m:s.m,y,g,I,A,b});
}
function run(){
  native(+process.env.N||6);
  const initial=Array.from({length:4},(_,m)=>start(m,m<3));
  let a=start(1);
  for(let j=0;j<2;j++)a=step(a,0);
  for(let i=1;i<=3;i++)for(let k=1;k<=2;k++){
    let b=step(a,i,k);
    b=step(b,2);
    for(let t=0;t<k-1;t++)b=step(b,0);
    b=step(b,2);
    b=step(b,1);
    initial.push(b);
  }
  let seed=134291417;
  const rand=k=>{seed=(1664525*seed+1013904223)>>>0;return Math.floor(seed*k/4294967296)};
  for(let j=0;j<(+process.env.BATCH||100);j++){
    let s=initial[rand(initial.length)];
    for(let d=0;d<26&&s&&s.y.length>5;d++){
      const n=rand(10),v=n<3?0:n<8?1:2,trim=rand(2)?20:Math.min(21,s.y.length+rand(4));
      s=step(s,v,1+rand(2),trim);
    }
  }
  console.log(hit);
}
if(require.main===module)run();
module.exports={native,start,step,hit,check,expose,demand};
