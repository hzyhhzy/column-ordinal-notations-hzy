"use strict";
// Bounded native simulations. Every local drop is a default FS(1) and actual deletions.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {E,toY,Y,Z}=require("./e0-prefix.cjs");
let R;
new Function("register_notation",fs.readFileSync(path.join(__dirname,
    "../../../../notations/RPD/RPD-mountain.ne-rewritten.js"),"utf8"))(r=>R=r);
const W=toY.slice(0,14).reduce((x,n)=>E.FS(x,n),E.FS("Limit",2));
const S=R.FS("Limit",1), T=R.FS(S,2), D=n=>R.FS(T,n);
const width=(sys,a)=>sys===E?a.length:Number(R.debug.graph(a).size);
const omega=E.debug.parseOrd("ω");
const finite=x=>!x.length?0:x.length===1&&x[0].exp.length===0?x[0].coeff:NaN;
function eread(a) {
  const leaf=new Set();
  return a.map((col,i)=>col.map(({a:p,x})=>{
    assert(!leaf.has(p-1));
    let r=finite(x);
    if(!Number.isFinite(r)) {
      assert.deepEqual(x,omega);
      assert.equal(p,i);assert.equal(col.length,1);
      leaf.add(i);r=p+1;
    }
    assert(r>0 && r<=p+1);
    return [p-1,r];
  }));
}
function rread(a) {
  return R.debug.adjacency(a).map(col=>{
    const sky=[];
    for(const [k,p,q] of col.map(e=>e.map(Number))) {
      assert.equal(k,0);
      if(!sky.length||sky.at(-1)[1]<q) sky.push([p,q]);
    }
    return sky;
  });
}
function reaches(h,j,p,r) {
  const stack=[j],seen=new Set();
  while(stack.length) {
    const t=stack.pop();
    if(t===p) return true;
    if(t<p || seen.has(t)) continue;
    seen.add(t);
    for(const [v,k] of h[t]) if(k>=r) stack.push(v);
  }
  return false;
}
let native=0, drops=0;
function step(sys,a,n) {
  assert(++native<600000);
  return sys.FS(a,n);
}
function down(sys,a) {
  const w=width(sys,a);
  let b=step(sys,a,1);drops++;
  for(let k=width(sys,b)-w;k>0;k--) b=step(sys,b,0);
  assert.equal(width(sys,b),w);
  assert(sys.compare(b,a)<0);
  return b;
}
const H=[1,2,3].reduce(a=>down(R,a),D(2));
const V=down(R,D(1));
const er={source:E,target:R,src:eread,tgt:rread,f:i=>i+1,label:r=>r-1,
    len:w=>w+1,initial:n=>[E.FS(W,n),D(2*n+1)]};
const re={source:R,target:E,src:rread,tgt:eread,f:i=>2*i,label:q=>2*q+2,
    len:w=>Math.max(0,2*w-1),initial:n=>[D(n),E.FS(E.FS(W,n+1),0)]};
const yr={...er,initial:n=>[E.FS(Y,n),R.FS(H,n+1)]};
const vy={...re,initial:n=>[R.FS(V,n),E.FS(Y,2*n)]};
function yv(n) {
  const d=n+3;
  return {...er,f:i=>i+d,label:r=>r+d-2,len:w=>w+d,
    initial:k=>[E.FS(Y,k),R.FS(R.FS(V,k+2),1)]};
}
function verify(m,a,b) {
  const g=m.src(a), h=m.tgt(b);
  assert.equal(h.length,m.len(g.length));
  for(let j=0;j<g.length;j++) for(const [p,t] of g[j]) {
    assert(reaches(h,m.f(j),m.f(p),m.label(t)),JSON.stringify([g,h,j,p,t]));
  }
}
function prepare(m,b,ctrl,stats) {
  const [p,t]=ctrl,c=m.f(p),r=m.label(t);
  for(let k=0;k<1000;k++) {
    const h=m.tgt(b), [v,q]=h.at(-1).at(-1);
    assert(reaches(h,h.length-1,c,r));
    if(v===c&&q===r) {stats.maxDrops=Math.max(stats.maxDrops,k);return b;}
    assert(q>=r);
    if(q===r) stats.parentJumps++;
    b=down(m.target,b);
  }
  throw Error("local limit");
}
function audit(base,limit) {
  const deadline=Date.now()+15500,stats={states:0,edges:0,maxDrops:0,parentJumps:0,nonlocal:0,empty:0};
  const todo=[],seen=new Set();
  function add(m,a,b) {
    verify(m,a,b);
    const key=m.f(0)+"|"+(m.source===E?E.debug.exprToPlain(a):a);
    if(todo.length<1300 && width(m.source,a)<=11&&!seen.has(key)) {
      todo.push([m,a,b]);seen.add(key);
    }
  }
  for(let n=0;n<=5;n++) {
    const m=typeof base==="function"?base(n):base;
    add(m,...m.initial(n));
  }
  for(const [m,a,b] of todo) {
    if(stats.states>=limit||Date.now()>=deadline) break;
    assert(process.memoryUsage().rss<450*1024*1024);
    const g=m.src(a);stats.states++;
    if(!g.length) continue;
    const ctrl=g.at(-1).at(-1);
    if(!ctrl)stats.empty++;
    if(ctrl&&ctrl[0]<g.length-2)stats.nonlocal++;
    const ready=ctrl?prepare(m,b,ctrl,stats):b;
    let prev=null;
    for(let n=0;n<=3;n++) {
      const child=m.source.FS(a,n),w=m.len(width(m.source,child));
      let img=n&&ctrl?step(m.target,ready,n):b;
      for(let k=width(m.target,img)-w;k>0;k--) img=step(m.target,img,0);
      assert(m.target.compare(img,b)<0);
      assert.equal(width(m.target,img),w);
      if(prev!==null) assert.deepEqual(m.tgt(img).slice(0,width(m.target,prev)),m.tgt(prev));
      add(m,child,img);stats.edges++;prev=img;
    }
  }
  return stats;
}
if(require.main===module) {
  console.log(E.debug.exprToPlain(W),E.debug.countText(W),E.debug.countText(Y));
  for(const x of [S,T,D(2),V]) console.log(x,R.debug.column_numbers(x));
  for(let n=0;n<8;n++) {
    assert.deepEqual(E.FS(Y,n),Z(n+2));
    const vs=rread(R.FS(V,n));
    assert.equal(vs.length,n+2);
    for(let j=1;j<vs.length;j++) assert.deepEqual(vs[j],[[0,0]]);
    const d=n+3, star=rread(yv(n).initial(n)[1]);
    assert.equal(star.length,2*d);
    assert.deepEqual(star[d],[]);
    for(let j=d+1;j<star.length;j++) assert.deepEqual(star[j],[[d,d]]);
    const g=rread(D(n));assert.equal(g.length,n+2);
    for(let j=1;j<g.length;j++) assert.deepEqual(g[j],[[j-1,j-1]]);
    const a=eread(E.FS(W,n));assert.equal(a.length,2*n+2);
    for(let j=1;j<a.length;j++) assert.deepEqual(a[j],j%2?[[j-1,j+1]]:[[j-2,j]]);
  }
  console.log("E to R",audit(er,550));console.log("R to E",audit(re,700));
  console.log("Y to V",audit(yv,600));console.log("V to Y",audit(vy,600));
  console.log({native,drops});
}
module.exports={W,S,T,D,H,V,R,E,eread,rread,reaches,step,down,er,re,yr,yv,vy,verify,prepare,audit};
