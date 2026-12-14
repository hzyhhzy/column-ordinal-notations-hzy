"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), vm=require("node:vm");
const {createHash}=require("node:crypto");
const file="./ZW-Delta"+(process.argv[3]==="one"?"1":process.argv[3]==="zero"?"0":"")+".ne-rewritten.js";
const src=fs.readFileSync(__dirname+"/"+file,"utf8");
let captured=[];
vm.runInNewContext(src,{register_notation:n=>captured.push(n)});
assert.equal(captured.length,1);
const R=require(file), F=R.FS, P=R.display.from_display;
const V=Object.values(R.display_equiv)[0];
for (const a of R.init()) {
  assert.deepEqual(P(R.display.plain(a)),a);
  assert.deepEqual(P(V.plain(a)),a);
  assert.deepEqual(P(captured[0].display.plain(a)),a);
}
assert.deepEqual(P("S4[3][1]"),[1,2,3,3,3,2]);
assert.deepEqual(P("1,2,3,3,3,2[3]"),[1,2,3,3,3,1,3,3,1,3,5,1,3,7]);
for(const bad of ["1,3","1,1,4","-1","1,-1","S3[-1]","0,1","[3@0]","S3[1.2]"]) assert.throws(()=>P(bad),bad);
const cap=Number(process.argv[2]||12);
let a=F(null,cap), n=0, at=Date.now();
const digest=createHash("sha256"), full=createHash("sha256");
function record(a) {
  const t=V.plain(a), b=F(a,3);
  assert.deepEqual(P(t),a);
  assert.deepEqual(P(R.display.plain(a)),a);
  assert.deepEqual(F(a,0),a.slice(0,-1));
  assert.deepEqual(F(a,1),b.slice(0,a.length-1+(b.length-a.length+1)/3));
  assert(R.compare(a,b)>0);
  full.update(JSON.stringify([a,t,b])+"\n");
}
while(a.length) {
  record(a);
  digest.update(JSON.stringify(a)+"\n");
  a=F(a,cap-a.length+1).slice(0,cap);
  if (++n%2000===0) assert(Date.now()-at<90000);
}
const cases=JSON.parse(fs.readFileSync(0,"utf8")||"[]");
for (const [path,d,t,b] of cases) {
  let a=null;
  for (const i of path) a=F(a,i);
  assert.deepEqual(a,d);
  assert.deepEqual(F(a,3),b);
  if (t) assert.equal(V.plain(a),t);
  assert.deepEqual(P(R.display.plain(a)),a);
}
for(const m of [1,7,19,100,1000,3000,7000]){
  const x=P("S4[3][1]["+m+"]");
  assert.equal(x.at(-1),2*m+1);
  assert.equal(x.length,5+3*m);
  assert.deepEqual(P(R.display.plain(x)),x);
  assert.equal(F(x,1).at(-1),2*m);
}
assert.equal(P("S4[11000][1][1]").length,22002);
assert.throws(()=>P("S4[12000][1][1]"),/上限/);
console.log(JSON.stringify({cap,n,words:digest.digest("hex"),records:full.digest("hex"),paths:cases.length}));
