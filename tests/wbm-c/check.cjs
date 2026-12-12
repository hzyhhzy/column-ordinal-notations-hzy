/* python -B tests/wbm-c/fixtures.py | node --single-threaded --v8-pool-size=1 tests/wbm-c/check.cjs
 * Or: node --single-threaded --v8-pool-size=1 tests/wbm-c/check.cjs --quick
 * KaTeX optional. Only built-ins required. */
"use strict";
const path=require("node:path"), fs=require("node:fs"), crypto=require("node:crypto");
const assert=require("node:assert/strict");
const code=fs.readFileSync(path.join(__dirname,"../../notations/WBM-C/WBM-C.ne-rewritten.js"),"utf8");
let W;
new Function("register_notation","register_category",code)(d=>{assert(!W);W=d},()=>assert.fail());
const D=W.display, views=[D,...Object.values(W.display_equiv)], init=W.init();
let katex=null;
try {katex=require("katex");} catch (e) {if(e.code!=="MODULE_NOT_FOUND") throw e;}
const until=Date.now()+180000; // Includes waiting for the Python fixture stream.
let words=0, steps=0, rendered=0, returns=0, lists=0;
assert.equal(new Set(views.map(d=>d.name)).size,5);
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
const lastSeed=W.FS(null,1000000002);
for(const view of views) assert.deepEqual(view.from_display(view.plain(lastSeed)),lastSeed);
assert.throws(()=>D.from_display("1,1000000003"));
assert.throws(()=>W.FS(null,1000000003));
assert.throws(()=>D.from_display("1,2,1,3"));
for (const [word,idx,expected] of [
  ["1,2",4,"1,1,1,1,1"],
  ["1,2,4",4,"1,2,3,4,5,6"],
  ["1,3",4,"1,2,4,8,16"],
  ["1,3,1,3",4,"1,3,1,2,4,8,16"],
  ["1,3,2",4,"1,3,1,3,1,3,1,3,1,3"],
  ["1,3,4",4,"1,3,3,4,5,6"],
  ["1,4",4,"1,3,4,8,16"]
]) assert.equal(D.plain(W.FS(D.from_display(word),idx)),expected);
assert.equal(dig("1，3，4 7"),"1,3,4,7");
assert.equal(dig("S3[4]"),"1,2,4,8,16");
assert.equal(dig("S4[3][1][2]"),"1,3,4,6,4,8,4");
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
assert.equal(dig("(1,3)·2 + (1,2,4)"),"1,3,1,3,1,2,4");
assert.equal(dig("S4[5]"),"1,3,4,8,16,32");
for (const t of ["1,3,2,3,4","(1,3)·0","(1,4,1)","(1,3,4)·5400000"]) assert.throws(()=>D.from_display(t));
for (let n=1;n<7;n++) {
  const w=D.from_display("1,3,1,3,1,2,4");
  assert.equal(D.plain(W.FS(w,n)),"1,3,1,3,"+D.plain(W.FS(D.from_display("1,2,4"),n)));
}
if(!process.argv.includes("--quick")) {
  const input=fs.readFileSync(0,"utf8").trim().split(/\r?\n/);
  assert.equal(input.length,2452,"the complete fixture stream is required");
  for(const line of input) {
    const [a,c,reference,dir]=JSON.parse(line);
    assert(Date.now()<until);
    assert.equal(D.plain(a),c);
    assert.deepEqual(D.from_display(c),a);
    const view=W.display_equiv["分段和"];
    assert.deepEqual(view.from_display(view.plain(a)),a);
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
}
console.log({words,steps,returns,lists,renderedKaTeX:rendered});
