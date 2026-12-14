"use strict";
const fs = require("node:fs"), assert = require("node:assert/strict"), vm = require("node:vm");
const path = require("node:path");
let M;
vm.runInNewContext(fs.readFileSync(path.join(__dirname,"MCS.ne-rewritten.js"),"utf8"), {
  register_notation: n => {assert.equal(M,undefined);M=n;}
}, {timeout:1000});
const D=M.display, C=M.display_equiv["计数序列"], A=M.display_equiv["竖排箭头"];
const terms=JSON.parse(fs.readFileSync(0,"utf8"));
const initial=M.init();
for(let i=1;i<initial.length;i++) assert(M.compare(initial[i-1],initial[i])>0);
for (const s of ["[0]","[][0^2]","[][1*]","[][0][0>2,1]","[][0][1>1,0]"]) assert.throws(()=>D.from_display(s));
assert.equal(D.plain(D.from_display("[][0*][0][2*;0>2,1]")), "[][0^1][0][2^3;0>2,1]");
assert.equal(D.plain(D.from_display("[][0^0]")), "[][0]");
assert.equal(D.plain(A.from_display("[][][][][][(2→4,3→5)⋆]")), "[][][][][][2>4,3^3]");
assert.equal(D.plain(M.FS(D.from_display("P2"),1)),"[][0^1][0][2^3;0>2,1]");
assert.equal(A.plain(A.from_display("[][0][(0→1,1→2)^1]")),"[][0][(0→1,1→2)^1]");
// Same last source. Open levels outrank a larger ordinary label and compare
// against another open level by the graph, even if their codes differ.
const open=D.from_display("[][][][0>1,2^1]");
assert(M.compare(open,D.from_display("[][][][2^2]"))>0);
assert(M.compare(open,D.from_display("[][][][2^3]"))<0);
assert(M.compare(open,D.from_display("[][][][2^1]"))>0);
assert.throws(()=>M.FS(D.from_display("P1"),Number.MAX_SAFE_INTEGER));
for(const special of ["TOP","0","[]"]) {
  const a=A.from_display(special);
  if (special==="[]") assert(A.html(a).startsWith("<svg "));
  else assert.equal(A.html(a),special);
  assert.equal(A.plain(a),special);
}
const example=[2,1].reduce(M.FS,D.from_display("P2"));
assert(A.plain(example).endsWith("[4^2;4^2;(2→4,3→5,4→6)^1]"));
assert(A.html(example).includes("<title>2→3</title>"));
assert(A.latex(example).includes(String.raw`\begin{smallmatrix}2&\to 4\\3&\to 5\\4&\to 6\end{smallmatrix}`));
assert.throws(()=>A.from_display("[][0][(0→1,1→3)]"));
assert.throws(()=>A.from_display("[][0][(0→1,1→2)^2]"));
assert.throws(()=>A.from_display("[][0][(0→2,1→2)]"));
let prev, transitions=0, countChecks=0, arrowChecks=0;
for(const [s,seq,children] of terms){
  const a=D.from_display(s);
  assert.equal(D.plain(a),s);
  assert.equal(D.plain(A.from_display(A.plain(a))),s);
  const svg=A.html(a);
  assert(!/NaN|undefined|Infinity/.test(svg));
  assert(!/[*⋆]|\\star/.test(svg+A.latex(a)+D.plain(a)));
  if (a.length) {
    assert(svg.startsWith("<svg ") && svg.endsWith("</svg>"));
    const expected=a.flat().reduce((n,[,f])=>n+(f.length===2?0:f.length/2),0);
    assert.equal((svg.match(/h10m-3\.5/g)||[]).length,expected);
  }
  arrowChecks++;
  if(prev!==undefined) assert(M.compare(prev,a)<0);
  prev=a;
  if(seq!==null) {
    assert.equal(C.plain(a),seq,s);
    assert.equal(D.plain(C.from_display(seq)),s);
    countChecks++;
  }
  for(const [i,child] of children.entries()){
    const y=M.FS(a,i);
    assert.equal(D.plain(y),child);
    if (s!=="0") assert(M.compare(y,a)<0);
    transitions++;
  }
}
console.log({countChecks, transitions, arrowChecks});
