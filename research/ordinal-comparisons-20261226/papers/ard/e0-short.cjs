'use strict';
// Run with Node 24+. Uses the original NER operations loaded by e0-fair.cjs.
const assert=require('node:assert/strict');
const {ner,draw,cnt,mono,nat,one,two,omega,TOP,eq,lt,reaches,step,expose}=require('./e0-fair.cjs');
const zero=[],qclass=5;
Object.assign(cnt,{prices:0,renamings:0,classesPaid:Array(7).fill(0),topOwners:0,topCoefficients:0});
const row=[mono(omega),mono(one)];
const root=step(ner.seed(3),2),W=expose(root,2,row,true);
const path=cnt.exactDown;
let C=root;
for(let k=0;k<path;k++)C=step(C,1);
eq(C,W);
assert.equal(C.length,3);
eq(C[1],[{a:1,x:[mono(omega)]}]);
eq(C[2],[{a:2,x:row}]);
const first=step(W,24);
eq(first,step(step(W,25),0));
for(let i=2;i<=25;i++)eq(first[i],[{a:i,x:[mono(omega),mono(zero,i)]}]);
function cmp(a,b){
  if(!Array.isArray(a))return a===b?0:a>b?1:-1;
  for(let i=0;i<Math.min(a.length,b.length);i++){const q=cmp(a[i],b[i]);if(q)return q}
  return a.length-b.length;
}
function move(q,f){
  const [kind,a,u,b,A,i,z]=q,g=x=>x===TOP?TOP:f(x);
  switch(kind){
    case 0:return q;
    case 1:case 3:case 6:return [kind,f(a)];
    case 2:case 4:return [kind,f(a),f(u)];
    case 5:return [kind,f(a),g(u),b,A.map(([t,c])=>[f(t),g(c)]),i,f(z)];
    default:assert.fail();
  }
}
function encode(q,d){
  const [kind,a,u,b,A,i,z]=q,N=x=>d[x]+1,k=(e,x=1)=>mono(nat(e),x);
  const end=[k(0,3)];
  switch(kind){
    case 0:return nat(a);
    case 1:return nat(N(a));
    case 2:return [k(2,N(a)),k(1,N(u)),...end];
    case 3:return [k(3),k(1,N(a)),...end];
    case 4:return [k(4),k(2,N(a)),k(1,N(u)),...end];
    case 5:return [k(N(a)+5),u===TOP?k(N(a)+4):k(N(a)+3,N(u)),k(N(a)+2,b+1),
      ...A.map(([t,c])=>c===TOP?k(N(t)+1):k(N(t),N(c))),k(2,i+1),k(1,N(z)),...end];
    case 6:return [mono(omega),k(0,N(a))];
    default:assert.fail();
  }
}
function* words(n,h){
  yield [];
  for(let t=0;t<=h;t++){
    for(let c=0;c<n;c++)for(const v of words(n,t-1))yield [[t,c],...v];
    yield [[t,TOP]];
  }
}
function* prices(n){
  for(let j=3;j<=6;j++)yield [0,j];
  for(let j=1;j<=4;j++)for(let a=0;a<n;a++){
    if(j%2)yield [j,a];
    else for(let z=0;z<n;z++)yield [j,a,z];
  }
  for(let a=0;a<n;a++)for(let u=0;u<=n;u++)for(let b=0;b<3;b++)
    for(const A of words(n,a))for(let i=0;i<3;i++)for(let z=0;z<n;z++)
      yield [qclass,a,u===n?TOP:u,b,A,i,z];
  for(let z=0;z<n;z++)yield [6,z];
}
const d0=[9,16,23];
let last;
for(const q of prices(3)){
  const x=encode(q,d0);
  assert(!last||cmp(last,q)<0&&lt(encode(last,d0),x));
  for(let c=0;c<3;c++){
    const D=60-d0[c],f=v=>v<c?v:v+2,d=[...d0.slice(0,c),d0[c],d0[c]+7,...d0.slice(c).map(y=>y+D)];
    eq(ner.shiftOrdNumbers(x,d0[c],D),encode(move(q,f),d));
    cnt.renamings++;
  }
  cnt.prices++;last=q;
}
function randomPrice(y){
  const next=()=>draw(y+1),w=()=>draw(4)?next():TOP;
  const kind=draw(2)?5:draw(7);
  if(!kind)return [kind,3+draw(4)];
  if(kind===1||kind===3||kind===6)return [kind,next()];
  if(kind===2||kind===4)return [kind,next(),next()];
  const a=next(),A=[];
  for(let t=a;t>=0&&A.length<5;t--){
    if(!draw(4))continue;
    const c=w();A.push([t,c]);
    if(c===TOP)break;
  }
  return [kind,a,w(),draw(3),A,draw(3),next()];
}
function audit(p){
  const {G,d,x,S,k,F}=p;
  assert.equal(S+k,G.length);
  assert(ner.isLegalExpr(G)&&d[0]>8&&d.at(-1)+1<S);
  cnt.maxPoints=Math.max(cnt.maxPoints,d.length);cnt.maxWidth=Math.max(cnt.maxWidth,G.length);
  for(let i=0;i<d.length;i++){
    if(i)assert(d[i]-d[i-1]>=7&&reaches(G,d[i-1]+1,d[i],two));
    assert(reaches(G,d[i],d[i]+1,two));
  }
  assert(reaches(G,d.at(-1)+1,S,one)&&reaches(G,d[x],S,two));
  for(let j=S+1;j<=S+k;j++)assert(reaches(G,j-1,j,one));
  for(const [a,b,q] of F){
    assert(a<b&&b<d.length);
    move(q,v=>{assert(v>=0&&v<=a);return v});
    assert(reaches(G,d[a],d[b],encode(q,d)));cnt.checkedPositive++;
  }
}
function pay(p){
  const {G,d,F,S,k,x}=p,L=G.length;
  const h=draw(3)?F[draw(F.length)]:F.find(v=>v[2][0]===6);
  const [c,u,cap]=h,ask=randomPrice(c),q=draw(6)&&cmp(ask,cap)<0?ask:cap;
  const a=d[c],b=d[u],D=L-a,f=i=>i<c?i:i+u-c;
  const A=F.map(([v,w,r])=>[f(v),f(w),move(r,f)]),left=F.filter(v=>v[1]<u);
  const ends=[];
  for(const [v,w,r] of F)if(w===u){
    let t=cmp(r,q)<0?r:null;
    for(let j=0;j<4;j++){
      const z=randomPrice(v);
      if(cmp(z,q)<0&&cmp(z,r)<=0&&(!t||cmp(t,z)<0))t=z;
    }
    if(!t&&cmp([0,3],q)<0)t=[0,3];
    if(t){
      assert(lt(encode(t,d),encode(q,d))&&cmp(t,r)<=0);
      ends.push([v,u,t]);
    }
  }
  const H=ner.down(expose(G,b,one));
  eq(H.at(-1),G[b-1]);
  p.G=step(expose(H,a,encode(q,d)),1);
  p.d=[...d.slice(0,u),...d.slice(c).map(j=>j+D)];
  p.F=[...A,...left,...ends];p.S=S+D;p.k=k-1;p.x=f(x);
  cnt.classesPaid[q[0]]++;cnt.payments++;
  if(u+1<d.length)cnt.interior++;
  if(cmp(q,cap)<0)cnt.properDiscount++;
  if(q[0]===5){
    if(q[4].length)cnt.wordPrices++;
    cnt.letters+=q[4].length;
    if(q[2]===TOP)cnt.topOwners++;
    if(q[4].some(v=>v[1]===TOP))cnt.topCoefficients++;
  }
  audit(p);
}
for(let trial=0;trial<36;trial++){
  const p={G:first,d:d0,x:2,S:25,k:1,F:[[0,1,[0,6]],[1,2,[6,0]]]};
  audit(p);cnt.starts++;
  for(let cycle=0;cycle<3;cycle++){
    const old=p.G,m=1+draw(3);
    p.G=step(expose(p.G,p.S,two),m);p.k=m;audit(p);
    while(p.k)pay(p);
    if(!p.x)break;
    p.G=step(expose(p.G,p.d[p.x],two),1).slice(0,p.S+1);
    p.k=1;p.x--;
    cnt.resets++;audit(p);
    assert(reaches(p.G,p.S,p.S+1,two)&&ner.exprCompare(p.G,old)<0);
  }
}
assert(cnt.topOwners&&cnt.topCoefficients&&cnt.classesPaid.every(x=>x>0));
console.log(JSON.stringify(cnt,null,2));
