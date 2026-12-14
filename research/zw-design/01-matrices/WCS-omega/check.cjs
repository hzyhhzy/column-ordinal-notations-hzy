/* Exercise the public NER interface in a fresh script context.
   Run: python -B fixtures.py | node --single-threaded --v8-pool-size=1 check.cjs
   Or:  node --single-threaded --v8-pool-size=1 check.cjs --quick  */
"use strict";
const path = require("node:path"), fs = require("node:fs"), assert=require("node:assert/strict");
const code = fs.readFileSync(path.join(__dirname,"WCS-omega.ne-rewritten.js"),"utf8");
let W;
new Function("register_notation", "register_category", code)(d=>{assert(!W);W=d}, ()=>assert.fail());
const init = W.init(), D = W.display, views = [D,...Object.values(W.display_equiv)];
assert.equal(new Set(views.map(v=>v.name)).size,4);
const k = "../../.research-ne-rewritten/node_modules/katex";
const katex = fs.existsSync(path.resolve(__dirname,k)) ? require(k) : null;
let nb=0, calc=0, tex=0, returned=0;
function checkView(a,all) {
  for (const v of views) {
    assert.deepEqual(v.from_display(v.plain(a)),a);
    if (all) {
      const h=v.html(a), t=v.latex(a);
      assert(h && t && !(/undefined|NaN|<script/.test(h)));
      if (katex) {katex.renderToString(t,{strict:"ignore",throwOnError:true});tex++;}
    }
  }
}
for (let i=0;i<init.length;i++) {
  checkView(init[i],true);
  if (i) assert.equal(W.compare(init[i-1],init[i]),1);
}
for (let i=0;i<60;i++) assert.deepEqual(D.from_display("S"+i),W.FS(null,i));
for (const s of ["1,0","1,1,2","1,2,7","?","[][1.1:2:0]","S2[-1]","[][0:2:7]","1e50","<u>","1,,3"]) {
  assert.throws(()=>D.from_display(s));
}
for (const s of ["S4[4][2][2]","S4[3][2][5][1]","S4[3][2][5][1][4]","1,2,3,4,5","S120000000000"])
  checkView(D.from_display(s),true);
assert.equal(D.plain(D.from_display("S4[4][2][2]")),"1,3,4,5,5,4,4,5");
assert.equal(D.plain(D.from_display("1，3，4 5 5 4 4 5")),"1,3,4,5,5,4,4,5");
const fork=D.from_display("S4[3][2][5][1]");
assert.deepEqual(Array.from(W.debug.controls(fork))[2],[4,[[1,1],[1,12],[2,2]],1]);
assert.equal(D.plain(W.FS(fork,4)),"1,3,4,4,3,3,4,3,4,3,4,3,2,3,3,4,3,5,3");
const until=Date.now()+60000;
if (!process.argv.includes("--quick")) {
  const rows = fs.readFileSync(0,"utf8").trim().split(/\r?\n/);
  assert(rows.length>=500);
  for (const line of rows) {
    const [a, c, reference, ctrl] = JSON.parse(line);
    assert(Date.now()<until);
    assert.equal(D.plain(a), c.join(",")||"0");
    assert.deepEqual(D.from_display(c.join(",")||"0"),a);
    if (!(nb%35)) checkView(a,!(nb%210));
    const before=JSON.stringify(a);
    assert.equal(W.is_limit(a),!!a.at(-1)?.[0][0]);
    if (ctrl!==null) {
      const it=W.debug.controls(a);
      for (const r of ctrl) {assert.deepEqual(it.next().value,r);returned++;}
      if(ctrl.length<48) assert(it.next().done);
    }
    let prev=null;
    for (const [n,b] of reference) {
      const y=W.FS(a,n);
      assert.deepEqual(y,b);
      if (a.length) assert(W.compare(y,a)<0);
      if (prev) assert.deepEqual(y.slice(0,prev.length),prev);
      prev=y;calc++;
    }
    assert.equal(before,JSON.stringify(a));
    nb++;
  }
}
console.log({words:nb, steps:calc, controls:returned, renderedKaTeX:tex});
