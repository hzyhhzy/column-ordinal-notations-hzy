"use strict";
const fs=require("node:fs"), vm=require("node:vm"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const src=fs.readFileSync(__dirname+"/ZW-Psi.ne-rewritten.js","utf8");
const captured=[];
vm.runInNewContext(src,{register_notation:r=>captured.push(r)});
assert.equal(captured.length,1);
const R=require("./ZW-Psi.ne-rewritten.js"), F=R.FS, P=R.psi.parse;
const shape=R.display_equiv["结构简码"].plain;
for(const a of R.init()){
  assert.deepEqual(P(R.display.plain(a)),a);
  assert.deepEqual(P(shape(a)),a);
  assert.equal(JSON.stringify(captured[0].FS(a,3)),JSON.stringify(F(a,3)));
}
assert.deepEqual(P("P2.1"),[1,6]);
assert.deepEqual(P("S3[1][5]"),[1,5,8,10,12,14,16]);
assert.deepEqual(P("S3[5]"),[1,6,9,12,15,18]);
assert.deepEqual(P("1，3，5 [1]"),[1,3,4,7]);
assert.deepEqual(P("1,3,2[2]"),[1,3,1,3,1,3]);
assert.deepEqual(R.psi.compose(1,[[[],1]],[1,3]),[1,3,6,7,9,10,13]);
assert.deepEqual(R.psi.compose(0,[[[],1]],[1,3]),P('1,3,5[1]'));
assert.deepEqual(R.psi.compose(0,[[[1],1]],[1]),P('1,3,5,6,7,9'));
assert.throws(()=>R.psi.compose(0,[[[],1],[[1],1]],[1]));
assert.deepEqual(P("G0"),P("P1.1[2]"));
assert.deepEqual(P("H"),P("P1.1[3][1][1]"));
assert.deepEqual(P("Ee[2]"),P("Eww"));
assert.deepEqual(P("Ee[3][1]"),P("Ez"));
assert.deepEqual(R.psi.parents(P("Eww")),[{u:P("Ee"),n:2}]);
assert.deepEqual(P("[]"),[]);
assert.deepEqual(P("0[4]"),[]);
for(const bad of ["2","1,1,3","1,2,4","1,-2","1,0","S1[-1]","0.2","1,3,4.1","S3[0.4]","[]x","1,3 | nonsense"]){
  assert.throws(()=>P(bad),undefined,bad);
}
assert.throws(()=>F(null,12001),/上限/);
assert.throws(()=>P("S2[1000000]"),/上限/);
assert.throws(()=>P("1,99999999999999"),/上限/);
assert.throws(()=>P("S3[9007199254740992]"));
assert.equal(P("S3[2000]").length,2001);

function records(X){
  function table(){
    const map=new Map,rows=[];
    return {rows,index(o){
      const k=JSON.stringify(o);
      if(!map.has(k)){map.set(k,rows.length);rows.push(o);}
      return map.get(k);
    }};
  }
  const batches=new Map,states=table(),terms=table(),words=table();
  const wt=new Map(),tt=new Map(),sr=new Map();
  function state({A,V,W}){
    let m=sr.get(W);
    if(!m){m=new Map();sr.set(W,m);}
    if(m.has(V)&&m.get(V).a===A)return m.get(V).v;
    const env=W.map(e=>{
      if(!batches.has(e.P))batches.set(e.P,batches.size);
      return [batches.get(e.P),state({A:e.A,V:e.P,W:e.L}),e.s,e.f];
    });
    const v=states.index([word(A),V,env]);
    m.set(V,{a:A,v});return v;
  }
  function term(t){
    if(!t)return -1;
    if(!tt.has(t)){
      const {d,r,K,B}=t;
      tt.set(t,terms.index(d<0?[d,r,state(K)]:[d,r,word(B),word(K)]));
    }
    return tt.get(t);
  }
  function word(x){
    if(!wt.has(x))wt.set(x,words.index(x.map(q=>[q.h,term(q.t)])));
    return wt.get(x);
  }
  return [word(X),states.rows,terms.rows,words.rows];
}
const width=Number(process.argv[2]||6),d=Number(process.argv[3]||3);
const hash=createHash("sha256");
let size=0;
function record(a,extra=false){
  if(!extra)size++;
  const lines=[0,1,2,5].map(n=>F(a,n)), A=R.psi.decode(a);
  assert.deepEqual(R.psi.counts(A),a);
  assert.deepEqual(P(shape(a)),a);
  if(extra){
    assert(R.psi.parents(lines[3]).some(q=>q.n===5&&!R.compare(q.u,a)));
  }
  hash.update(JSON.stringify([a,R.psi.kind(a),lines,records(A),R.psi.parents(a).map(({u,n})=>[u,n])])+"\n");
}
function visit(stream,j){
  while(j<stream.length){
    const a=stream.slice(0,j+1);
    record(a);
    if(a.length<width)visit(stream,j+1);
    if(a[j]===1)break;
    stream=F(a,width-j);
  }
}
if(width){
  record([1]);
  if(width>1)visit(F(null,d),1);
}
for(const a of JSON.parse(fs.readFileSync(0,"utf8")||"[]"))record(a,true);
console.log("js",size,hash.digest("hex"));
