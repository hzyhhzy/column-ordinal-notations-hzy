/* Standalone GWC-L count-word census. No packages needed. */
"use strict";
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const W = require("./GWC-L.ne-rewritten.js");
const dot = W.display_equiv["点列"];
const parse = W.display.from_display;

function census(width, seed, expected, digest) {
  const hash = createHash("sha256");
  const deadline = Date.now()+45000;
  let A = W.FS(null,seed);
  for (let i=0; i<expected; i++) {
    assert(Date.now()<deadline && A.length>0 && A.length<=width);
    const dotted = dot.plain(A);
    hash.update(dotted.replaceAll("·","-")+"\n");
    if (i%32===0) assert.deepEqual(parse(dotted),A);
    const B = W.FS(A,width-A.length+1).slice(0,width);
    assert(W.compare(B,A)<0);
    assert.equal(B.length,A.at(-1)===1 ? A.length-1 : width);
    A = B;
  }
  assert.deepEqual(A,[]);
  assert.equal(hash.digest("hex"),digest);
  console.log("Width, seed, nonzero terms:",width,seed,expected);
}

for (const input of ["1,3,·4,·5","S4[3][2][3][1]","S4[3][2][2][1][1]","(1,3)·2 + (1,2,4)"]) {
  const a = parse(input);
  for (const view of [W.display,...Object.values(W.display_equiv)]) {
    assert.deepEqual(parse(view.plain(a)),a);
    assert(!/NaN|Infinity|undefined/.test(view.html(a)));
  }
}
assert.deepEqual(parse("S4[3][2][3][1]"),[1,3,4,4,5,5,5,4,5]);
assert.equal(parse("S1000000000[3][2][2][1][1]").length,10);
census(9,7,232322,"716c3e7c5efc2733a5c0ed17907469b4c0bc4f7ece8b4bc54dd677e1187fb27c");
census(10,4,45976,"5084b34ef5fc076d01e581c22e249560b790884622b6c38dabf95c4746e0559d");
