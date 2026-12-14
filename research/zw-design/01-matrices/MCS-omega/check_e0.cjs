// python -B check_e0.py --js | node --single-threaded --v8-pool-size=1 --max-old-space-size=192 check_e0.cjs
"use strict";
const assert=require("node:assert/strict");
const {E,toY}=require("../MCS/e0-prefix.cjs");
const upper=process.argv.includes("--bound");
const chain=process.argv.includes("--chain");
const T=toY.slice(0,chain?8:upper?9:13).reduce((a,n)=>E.FS(a,n),E.FS("Limit",2));
assert.equal(E.debug.exprToPlain(T),chain?"()(1:ω)(2:2)":upper?"()(1:ω)(2:1;1:ω)":"()(1:ω)(2:1)");
assert.equal(E.debug.countText(T),chain?"1,3,8":upper?"1,3,7":"1,3,5");
const omega=E.debug.parseOrd("ω");
function pairs(g) {
  return g.map(w=>w.map(({a,x})=>{
    assert.equal(x.length,1);
    if (x[0].exp.length) assert.deepEqual(x,omega);
    return [a-1,x[0].exp.length?-1:x[0].coeff];
  }));
}
const input=JSON.parse(require("node:fs").readFileSync(0,"utf8"));
assert(input.length>0 && input.length<=4000);
const deadline=Date.now()+10000;
const actual=[];
let count=0;
for(const [path,g,hs] of input){
  assert(Date.now()<deadline && path.length<=55);
  const a=path.reduce((u,n)=>{
    assert(u.length<=140 && n<=12);
    return E.FS(u,n);
  },T);
  assert.deepEqual(pairs(a),g);
  assert(E.debug.isLegalExpr(a));
  assert(E.compare(a,T)<0 || (upper && !path.length));
  actual.push(a);
  hs.forEach((b,n)=>{
    const child=E.FS(a,n);
    assert.deepEqual(pairs(child),b);
    assert(E.debug.isLegalExpr(child));
    assert(E.compare(child,a)<0);
    count++;
  });
}
actual.sort((a,b)=>E.compare(a,b));
for(let i=1;i<actual.length;i++) assert(E.compare(actual[i-1],actual[i])<0);
console.log({root:E.debug.exprToPlain(T),cases:input.length,jsSteps:count});
