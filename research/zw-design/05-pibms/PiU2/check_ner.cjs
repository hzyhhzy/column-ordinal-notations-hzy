"use strict";
const vm=require("node:vm"),fs=require("node:fs"),assert=require("node:assert/strict");
const path=__dirname+"/PiU2.ne-rewritten.js",api=[],source=fs.readFileSync(path,"utf8");
vm.runInNewContext(source,{register_notation:n=>api.push(n)});
assert.equal(api.length,1);
const R=api[0],D=R.debug,P=R.display.from_display,L=R.display.plain,F=R.FS;
const H=require("node:crypto").createHash("sha256"),seen=new Set();
let tests=0;
function check(A){
  tests++;
  const a=L(A);
  const T=[0,1,2,3,4,5].map(i=>F(A,i));
  H.update([a,...T.map(L)].join(" ")+"\n");
  assert.equal(a,L(A));
  if(seen.has(a))return;
  seen.add(a);
  assert.equal(L(P(a)),a);
  assert.equal(L(P(D.address(A))),a);
  const d=R.is_limit(A);
  for(let i=0;i<6;i++){
    const t=T[i];
    if(a!=="0")assert(R.compare(t,A)<0,a);
    if(i)assert.equal(R.compare(T[i-1],t),d?-1:0,a);
    assert.equal(L(P(a+"["+i+"]")),L(t));
    assert.equal(L(P(D.address(t))),L(t));
    assert.equal(L(R.FS_short(A,i)),L(t));
    assert.equal(L(R.FS_alter(A,i)),L(t));
  }
  const diag=R.draw_diagram.draw_diagram(A,{});
  if(diag)assert(diag.width>0&&diag.height>0&&diag.elements.every(e=>e.type==="text"?Number.isFinite(e.x)&&Number.isFinite(e.y):e.type==="line"));
}
function visit(A,k){
  check(A);
  if(k)for(let i=0;i<4;i++)visit(F(A,i),k-1);
}
const init=R.init();
assert.equal(L(init[0]),"TOP");
init.forEach((v,i)=>{
  if(i)assert(R.compare(init[i-1],v)>0);
  assert.equal(L(P(D.address(v))),L(v));
});
visit(null,0);
for(let j=1;j<=7;j++)visit(F(null,j),4);
for(const path of ['355','455','535','654','754','62222','44333','53423','63222','73223','433422','65511','92332','5222222','423333','322231']){
  let T=null;
  for(const i of path)T=F(T,+i);
  check(T);
}
for(const [s,a] of [["ω","1,2"],["ε₀","2"],["ε₁","2,3,4"],["e(w^0)","2,3,4"],["ε(ω)","2,4"],["e(w^2)","2,4,6"],["3[5]","2,4,6,8,10"],["TOP[3][2]","2,4"],["2[5][5]","1,2,3,4,4,10,20,35,56"],["E0[3]","1,2,3"],["2，2","2,2"]])assert.equal(L(P(s)),a,s);
for(const s of ["0,1","1,0","1,3","-1","3[2]a","3[-1]","@0.1","@2.0","3[2.5]","foo"])assert.throws(()=>P(s),s);
const z=P("2[28][50]");assert(z.some(t=>typeof t==="string"));
assert.equal(L(P(L(z))),L(z));assert.equal(L(P(D.address(z))),L(z));
const result={tests,distinct:seen.size,digest:H.digest("hex")};
console.log(R.id,result);
assert.deepEqual(result,{"tests":2404,"distinct":457,"digest":"3151201821b25d721f3f7848dfe62256aa094ff85d9dea10e8420b49b348fc36"});
