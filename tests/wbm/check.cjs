/* python -B tests/wbm/fixtures.py | node --single-threaded --v8-pool-size=1 tests/wbm/check.cjs
 * Or: node --single-threaded --v8-pool-size=1 tests/wbm/check.cjs --quick
 * KaTeX optional. Only built-ins required. */
"use strict";
const path=require("node:path"), fs=require("node:fs"), crypto=require("node:crypto");
const assert=require("node:assert/strict");
const code=fs.readFileSync(path.join(__dirname,"../../notations/WBM/WBM.ne-rewritten.js"),"utf8");
let W;
new Function("register_notation","register_category",code)(d=>{assert(!W);W=d},()=>assert.fail());
const D=W.display, views=[D,...Object.values(W.display_equiv)], init=W.init();
let katex=null;
try {katex=require("katex");} catch (e) {if(e.code!=="MODULE_NOT_FOUND") throw e;}
const until=Date.now()+120000;
let words=0, steps=0, rendered=0, returns=0, lists=0;
assert.equal(new Set(views.map(d=>d.name)).size,4);
function checkView(a) {
  for(const v of views) {
    assert.deepEqual(v.from_display(v.plain(a)),a);
    const h=v.html(a), t=v.latex(a);
    assert(h && t && !(/undefined|NaN|<script/.test(h)));
    if(katex) {katex.renderToString(t,{strict:"ignore",throwOnError:true});rendered++;}
  }
}
for (let i=0;i<init.length;i++) {
  checkView(init[i]);
  if(i) assert.equal(W.compare(init[i-1],init[i]),1);
}
for(let i=0;i<60;i++) assert.deepEqual(D.from_display("S"+i),W.FS(null,i));
for(const s of ["1,0","1,1,2","1,2,7","?","[][1.1:2:0]","S2[-1]","[][0:2:7]","1e50","<u>","1,,3","[][2]","[][2:0;1;0][2:1,1;2;0]"]) {
  assert.throws(()=>D.from_display(s));
}
for(const s of ["S3[4]","S4[3][1][2]","S4[4][3]","S4[3][1][1][1]","1,2,1,2,1,2","1,2,2,2","S100000001"]) {
  checkView(D.from_display(s));
}
const dig=s=>D.plain(D.from_display(s));
assert.equal(dig("1，3，5 8"),"1,3,5,8");
assert.equal(dig("S3[4]"),"1,2,4,8,16");
assert.equal(dig("S4[3][1][2]"),"1,3,5,7,5,9,5");
assert.equal(D.plain(W.FS(D.from_display("1,2,2,2"),4)),Array(5).fill("1,2,2").join(","));
const diag=D.from_display("S3[100]");
assert.equal(D.plain(diag).split(",").at(-1),String(2n**100n));
assert.deepEqual(D.from_display(D.plain(diag)),diag);
const goal=D.plain(diag).split(",");
goal[100]=String((2n**93n)+1352817n);
const jumped=D.from_display(goal.join(","));
assert.equal(D.plain(jumped),goal.join(","));
assert.deepEqual(D.from_display(W.debug.list(jumped)),jumped);
const a10=D.from_display("S4[3][1][10]");
assert.equal(a10.length,23);
if(!process.argv.includes("--quick")) {
  const input=fs.readFileSync(0,"utf8").trim().split(/\r?\n/);
  assert.equal(input.length,2246,"Expected the complete deterministic fixture stream");
  for(const line of input) {
    const [a,c,reference,dir]=JSON.parse(line);
    assert.deepEqual(reference.map(([n])=>n),[0,1,2,5]);
    assert(Date.now()<until);
    assert.equal(D.plain(a),c);
    assert.deepEqual(D.from_display(c),a);
    const list=W.debug.list(a);
    assert.deepEqual(D.from_display(list),a);lists++;
    if(!(words%80) || (list.includes("@") && rendered<300)) checkView(a);
    assert.equal(W.is_limit(a),!!a.at(-1)?.[0]);
    const before=JSON.stringify(a);
    if(a.length) {assert.deepEqual(W.debug.returns(a),dir);returns+=dir.length;}
    let prev;
    for(const [n,hash] of reference) {
      const b=W.FS(a,n);
      const actual=crypto.createHash("sha256").update(JSON.stringify(b)).digest("hex");
      assert.equal(actual,hash,"FS("+c+","+n+")");
      if(a.length) assert(W.compare(b,a)<0);
      if(prev) assert.deepEqual(b.slice(0,prev.length),prev);
      prev=b;steps++;
    }
    assert.equal(before,JSON.stringify(a));words++;
  }
  assert.equal(steps,8984);
  assert.equal(returns,12148);
}
console.log({words,steps,returns,lists,renderedKaTeX:rendered});
