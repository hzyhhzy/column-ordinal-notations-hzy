/* Standalone GWC-B count-word census. No packages needed. */
"use strict";
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const W = require("./GWC-B.ne-rewritten.js");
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
const x = parse("S3[3][3][2]");
assert.deepEqual(x,[1,2,4,4,5,5,5]);
for(let m=0;m<13;m++) {
  assert.deepEqual(W.FS(x,m),[1,2,4,4,5,5,...Array.from({length:m},()=>[4,5]).flat()]);
}
for(const a of [parse("1,3,4,5"),parse("S14[10]"),parse("S10[5][3][2][2]"),parse("S4[3][4][2][2]")]) {
  const w=W.FS(a,1).length-a.length+1;
  for(let m=0;m<=9;m++) {
    const b=W.FS(a,m);
    assert.equal(b.length,a.length-1+w*m);
    assert.deepEqual(b,W.FS(a,m+1).slice(0,b.length));
  }
}
assert.equal(parse("S1000000000[3][3][2][4]").length,14);
census(10,4,45953,"42fb5c8d00e813ff62f34df9cdf7cfc866c212aca0a8e6f06768e404eda38363");
census(9,7,232317,"508186977580207d0f44f77d39a1ecb852cd1187f486e26c2206604a7a8d9ad8");
census(12,3,107729,"f553e3687591a088a367deb80acd34e5fe86a3492a419da06333d0336db08e69");
