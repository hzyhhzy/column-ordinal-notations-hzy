'use strict';
/* Node 24+, no npm packages. Run on the pinned checkouts in tmp/refs/. */
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), vm = require('node:vm');
const {stripTypeScriptTypes} = require('node:module');
const source = f => fs.readFileSync(path.join(__dirname, '../../tmp/refs',f), 'utf8');
function load(f,ts) {
  const raw = source(f);
  const start = raw.indexOf(ts?'type Term =':"const LIMIT = 'Limit'");
  const end = raw.indexOf(ts?'function shortExpansion':'function FSShort');
  assert(start>=0 && end>start);
  const block = raw.slice(start,end);
  const js = ts ? stripTypeScriptTypes(block) : block;
  const api = '({FS,ordFS,ordCompare,exprCompare,isLegalExpr,parseExpr,exprToPlain,down,rfl,seed:'+
        (ts?'infinity_FS':'makeLimit')+'})';
  return vm.runInNewContext(js+'\n'+api,{}, {timeout:1500});
}
const ner=load('ne-rewritten/src/notations/MN/e0MN.ts',true);
const older=load('../../../../external/e0MN/e0MN-fast-counting.ne-rewritten.js',false);

const eq = (x,y)=>assert.equal(JSON.stringify(x),JSON.stringify(y));
const cnt = {seeds:0, inputGraphs:0, FS:0, rfl:0, rows:0, shifted:0,
             noSkip:0, matchedOmissions:0, maxWidth:0, maxDepth:0};
function normal(x,m,can=true,depth=1) {
  cnt.maxDepth=Math.max(cnt.maxDepth,depth-1);
  x.forEach(({exp,coeff},i)=>{
    if (i) assert(ner.ordCompare(x[i-1].exp,exp)>0);
    assert(1<=coeff && coeff<=m);
    const last=i+1===x.length;
    if (coeff===m) assert(can && last);
    normal(exp,m,can && last && coeff===1,depth+1);
  });
}
function check(G) {
  cnt.maxWidth=Math.max(cnt.maxWidth,G.length);
  assert(ner.isLegalExpr(G) && older.isLegalExpr(G));
  G.forEach((C,j)=>C.forEach(({x})=>{++cnt.rows; normal(x,j)}));
}
// Coefficient q>1 points to column q-1 (one-based); gap labels are symbolic.
function subst(x,f) {
  return x.map(({coeff,exp})=>({coeff:coeff===1?1:f(coeff-1),exp:subst(exp,f)}));
}
function oneRfl(G) {
  ++cnt.rfl;
  const l=G.length, C=G.at(-1), {a:c,x}=C.at(-1), d=l-c;
  const y=ner.ordFS(x,l-1);
  eq(y,older.ordFS(x,l-1));
  assert(ner.ordCompare(y,x)<0);
  if (C.length>1) {
    const s=ner.ordCompare(C.at(-2).x,y);
    assert(s<=0);
    if (s===0) ++cnt.matchedOmissions;
  }
  const m=G.length-1, F=i=>11+i*i+3*i;
  const G1=ner.rfl(G);
  eq(G1,older.rfl(G)); check(G1);
  const move=p=>p<c?p:p+d;
  // Use a left inverse only on the image.
  const F1=p=>{assert(p<c || p>=c+d); return F(p<c?p:p-d)};
  for(let j=c;j<=l;j++) {
    const old=G[j-1], neo=G1[j+d-1];
    for(const z of old) {
      if(j===c && ner.ordCompare(z.x,x)<0) continue;
      const w=neo.find(w=>w.a===move(z.a));
      assert(w);
      eq(subst(z.x,F),subst(w.x,F1));
      if (ner.ordCompare(z.x,w.x)!==0) ++cnt.shifted;
    }
  }
  for(const z of G1[m]) {
    if(z.a>=c) assert(ner.ordCompare(subst(z.x,F),subst(x,F))<0);
  }
  return G1;
}
// All one-step results for the explored sources, and the exact prefix relation.
function children(G) {
  ++cnt.inputGraphs;check(G);
  const results=[];
  let H=G;
  for(let i=0;i<4;i++) {
    if(i && G.at(-1)?.length) H=oneRfl(H);
    const child=ner.FS(G,i);
    eq(child,older.FS(G,i));eq(child,H.slice(0,-1));
    check(child);assert(ner.exprCompare(child,G)<0);
    if(i) eq(child.slice(0,results.at(-1).length),results.at(-1));
    results.push(child);++cnt.FS;
  }
  return results;
}
let rng=0x4bd093;
function random(n) {rng=(Math.imul(1664525,rng)+1013904223)>>>0; return rng%n;}
for(let h=0;h<=7;h++) {
  const seed=ner.seed(h);eq(seed,older.seed(h)); ++cnt.seeds;
  if(h) eq(ner.FS(seed,1),ner.seed(h-1));
  const seen=new Set(), queue=[seed];
  for(let i=0;i<queue.length && seen.size<170;i++) {
    const g=queue[i],k=JSON.stringify(g);
    if(!g.length || seen.has(k) || g.length>15) continue;
    seen.add(k);queue.push(...children(g));
  }
  for(let j=0;j<5;j++) {
    let g=seed;
    for(let t=0;g.length && t<30;t++) {
      const z=children(g);
      g=z[random(4)];
      if(g.length>33) g=g.slice(0,7+random(25));
    }
  }
}
// Force a return across several columns in the generated polynomial region.
// Each down is [1] followed by deletion back to the original width.
for (const [h,k,steps] of [[1,9,80],[2,4,250],[3,3,140]]) {
  let G=ner.FS(ner.seed(h),k);
  for(let t=0;t<steps && G.at(-1)?.length;t++) {
    const [_,child]=children(G);
    const next=child.slice(0,G.length);
    eq(next,ner.down(G));G=next;
  }
}
assert(cnt.shifted>0);
// A bounded list of regular CNFs. Test every pair of adjacent entries in it.
function gen(exps,m,len) {
  let all=[[]];
  for(const exp of exps) {
    const next=all.slice();
    for(const x of all) if(x.length<len) for(let c=1;c<=m;c++) {
      const y=[{exp,coeff:c},...x];
      if((c===m && x.length) || (hasMax(exp,m)&&(x.length || c>1))) continue;
      next.push(y);
    }
    all=next;
  }
  return all.sort(ner.ordCompare);
}
function hasMax(x,m) {return x.some(t=>t.coeff===m || hasMax(t.exp,m))}
for(let m=1;m<=4;m++) {
  const exp=gen([[]],m,1).slice(0,3), mids=gen(exp,m,2);
  // 'gen' prepends exponents in ascending order; limit size before deeper levels.
  const cases=gen(mids.slice(0,13),m,3);
  for(let i=1;i<cases.length;i++) {
    normal(cases[i],m);
    const d=ner.ordFS(cases[i],m);
    normal(d,m);
    assert(ner.ordCompare(cases[i-1],d)<=0);
    assert(ner.ordCompare(d,cases[i])<0);
    ++cnt.noSkip;
  }
}
// Raw, syntactically legal counterexample to ignoring regularity.
const raw=ner.parseExpr('()(1:1)(2:ω2+1;1:ω^2)');
assert(ner.isLegalExpr(raw));assert(ner.isLegalExpr(ner.down(raw)));
assert(!older.isLegalExpr(older.down(raw)));
console.log(JSON.stringify({counts:cnt,raw:ner.exprToPlain(raw),
     oldDown:older.exprToPlain(older.down(raw)),newDown:ner.exprToPlain(ner.down(raw))},null,2));
