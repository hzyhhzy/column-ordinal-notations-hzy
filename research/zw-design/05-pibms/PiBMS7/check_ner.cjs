"use strict";
// node check_ner.cjs [--full]. No browser, packages, subprocesses or network.
const fs=require("node:fs"),vm=require("node:vm"),assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const path=__dirname+"/PiBMS.ne-rewritten.js", source=fs.readFileSync(path,"utf8"), captured=[];
vm.runInNewContext(source,{register_notation:r=>captured.push(r)});
assert.equal(captured.length,1);
const R=require(path),D=R.debug,P=D.parse,F=R.FS;
const full=process.argv.includes("--full"), say=process.argv.includes("--report")?()=>{}:console.log;
for(const a of R.init()){
  assert.deepEqual(P(R.display.plain(a)),a);
  assert.deepEqual(P(D.shape(a)),a);
  assert.deepEqual(D.counts(D.decode(a)),a);
  assert.equal(JSON.stringify(captured[0].FS(a,2)),JSON.stringify(R.FS(a,2)));
  if(a?.length){
    let diag=R.draw_diagram.draw_diagram(a,{depth:true});
    assert(diag.elements.every(e=>e.type==="text"?Number.isFinite(e.x)&&Number.isFinite(e.y):e.type==="line"));
    assert(diag.width>0&&diag.height>0);
  }
}
assert.deepEqual(P("0"),[]);assert.deepEqual(P("[]"),[]);
assert.equal(P("TOP"),null);
assert.deepEqual(P("TOP[4][2][3]"),[1,4,8,13,19]);
assert.deepEqual(P("1，3，2，3 [1][0]"),[1,3,2,2,4]);
assert.deepEqual(P("EL2[1]"),P("Eww"));
assert.deepEqual(P("G1"),P("Gw[1]"));
assert.deepEqual(P("ee0"),[1,2,3,3,4,4,5,6]);
assert.deepEqual(P("ε₀"),P("D(2)"));
assert.deepEqual(P("D(μ·ω)[5]"),[1,4,7,10,13,16,19,22,25]);
assert.deepEqual(P("TBMS[5]"),[1,3,6,10,15,21]);
for(let i=1;i<=15;i++)assert.deepEqual(P("F"+i),F(P("Fω"),i));
assert.deepEqual(P("F1[1]"),P("D(μ·2)"));
assert.deepEqual(P("1,5[5]"),[1,4,9,17,29,46]);
assert.deepEqual(P("1,6[4]"),[1,5,13,27,49]);
assert.deepEqual(P("F{w^w}"),P("1,5"));
assert.deepEqual(P("Fω+2"),[1,4,9,15,22]);
assert.deepEqual(P("F@4.1"),P("F{e(w^2)}"));
assert.deepEqual(P("Fe0"),[1,5,12,22,40]);
assert.deepEqual(P("F{ε1}"),[1,5,12,22,40,72]);
assert.deepEqual(P("Fe1[5][5]"),[1,5,12,22,40,71,126,223,388,655,1093,1882,3489,7025]);
for(const s of ["F0","F7","Fw","Fw+2","F{w^2}","F{w^w}","F{w^(w+2)}","F{w^(w*2+1)}","F{w^(w^w)}","Fe0","F{e1}","F{e(w)}","F{e(w*2+1)}","F@4.1","F@4.2","F@5","F@7.2.3"]){
  const a=P(s), M=D.toQ(a), z=D.uCensus(a);
  assert.deepEqual(P(D.qText(M)),a);
  assert.deepEqual(P(D.qText(M,true)),a);
  assert.deepEqual(D.fromQ(D.qText(M)),a);
  assert.deepEqual(P("Q:()(1^"+D.qText(M)+")"),a);
  assert.deepEqual(P(z.index),a);
  assert.deepEqual(D.uFixed(z.h),a);
  assert.deepEqual(z.next.counts.slice(0,-1),a);
  assert.deepEqual(z.block.counts.slice(0,-1),a);
  assert(z.power.counts.length<=a.length+2);
  for(const k of [z.next,z.block,z.power])assert.deepEqual(P(k.name),k.counts);
  if(z.branch){
    for(const [j,k] of z.items.entries()){
      assert.deepEqual(P(k.name),F(a,j+1));
      assert.equal(D.tbCmp(D.qFS(M,j),D.toQ(F(a,j+1))),0);
    }
  }else for(let n=2;n<6;n++)assert.equal(D.tbCmp(D.toQ(F(a,n)),D.qFS(M,n+Number(s==="F0"))),0);
}
for(const s of ["F@2.1","F@0","F@3.0","F@3.1.0.0","F{3+2}","F{w+w}","F{e(x)}","F@1.5","F{1+w}"])assert.throws(()=>P(s));
assert.deepEqual(P("BM:0 111 11 21 11 21"),[1,2,3,4,3,4,5,3,4,5]);
assert.equal(D.bmProjection(P("BM:0 111 11 21 11 21")).s,"(0)(1,1,1)(1,1)(2,1)(1,1)(2,1)");
assert.deepEqual(P("TB:()(1^w)"),[1,3]);
assert.deepEqual(P("()(1^()(1^ω))"),[1,3,6]);
assert.deepEqual(P("TBM:()(1^w)(1,1,1)(2,2,2,1^w)"),[1,3,2,3,4,4,6]);
assert.deepEqual(P("TB:()(1^()(1^w)(2,2))"),[1,3,6,9,12,16,21]);
assert.deepEqual(P("F1[2][2][1]"),P("D(μ²)"));
assert.deepEqual(P("D(μ·λ)[3][2]"),[1,4,7,10,14,19,24,31]);
const fixed=D.tbStudy(P("1,3,6,9,12,16,21"));
assert.equal(fixed.delta,-1);assert.equal(fixed.eq,true);
for(const z of fixed.items)if(z.n>=2)assert(z.eq&&z.index===z.n-1);
assert.equal(D.tbStudy(P("1,3,2,3,4,4,6")).delta,-4);
assert.equal(D.tbStudy(P("1,3,6,5,7,9,12")).delta,3);
assert.equal(D.tbStudy(P("BM:0 111 11 21 11 21")).eq,false);
assert.deepEqual(D.restore(D.single(P("1,5,5,8,12,17,5,8,12,17")).table),P("1,5,5,8,12,17,5,8,12,17"));
for(const x of ["TB:()(2)","TB:()(0)","TB:(1)","TB:()(2)(1)","TB:()(1^0)","TB:()(1,1^w)","TB:()(1^)","TB:()(1^()())","TB:xyz"]){
  assert.throws(()=>P(x),undefined,x);
}
assert.throws(()=>D.toTB(P("TBMS")));
assert.throws(()=>D.toQ(null));
assert.throws(()=>P("TB:()(1^F0)"));
for(const s of ["Q:F-1","Q:F10000","Q:()(1^F-1)","Q:()(1,1^F0)","Q:()(1^F2)(4)","Q:()(1^F)"]){
  assert.throws(()=>P(s),undefined,s);
}
for(let i=0;i<=14;i++){
  const a=P("F"+i);
  assert.deepEqual(P("Q:F"+i),a);
  assert.deepEqual(P("()(1^F_"+i+")"),a);
  assert.equal(D.qText(D.toQ(a)),"F"+i);
  for(const n of [2,3,5]){
    assert.equal(D.tbCmp(D.toQ(F(a,n)),D.qFS(D.toQ(a),n+(i===0))),0);
  }
}
assert.deepEqual(P("Q:()(1^F0,1)"),P("D(μ+1)"));
assert.deepEqual(P("Q:()(1^F0)(1)(2,1^F0)"),[1,4,2,2,5]);
const away=D.qStudy(P("1,4,7,10,14,19,24,31"));
assert.equal(away.delta,-1);assert(away.eq);
assert(!away.items[1].eq);
assert(away.items.slice(2).every(x=>x.eq&&x.index===x.n-1));
assert.equal(R.compare(P("TBMS"),P("BMS")),1);
for(const s of ["-1","1.0","1,0","1,2,4","1,3,7","1,1,2","1,2,,3","1,2,3[1.2]","1,2[","TOP[-1]","1,2|[]","top[]","1,9007199254740992"]){
  assert.throws(()=>P(s),undefined,s);
}
assert.throws(()=>F([1,3],1.5));
assert.throws(()=>F([1,3],-1));
assert.throws(()=>F([1,3],1000000),/上限/);
assert.throws(()=>P("TOP[999999]"),/上限/);
for(const a of [[1],[],[1,1],[1,2],P("G1"),P("G*"),P("EL2"),P("TOP[4][2][5]")]){
  assert.deepEqual(D.route(null,a).reduce(F,null),a);
  assert.deepEqual(D.series(a,0,6),Array.from({length:7},(_,i)=>F(a,i)));
}
function* enumerate(w,top){
  function* descend(j,S){
    while(j<S.length){
      const t=S.slice(0,j+1);
      yield t;
      if(j+1<w)yield* descend(j+1,S);
      if(t[j]===1)break;
      S=F(t,w-j);
    }
  }
  if(w)yield [1];
  if(w>=2)yield* descend(1,F(null,top));
}
function add(a,H,extra){
  const A=D.decode(a);
  const copy=JSON.stringify(a);
  const c1=F(a,1),c2=F(a,2),c5=F(a,5);
  assert.equal(copy,JSON.stringify(a));
  assert.equal(R.compare(a,c5),1);
  assert.deepEqual(c2.slice(0,c1.length),c1);
  assert.deepEqual(c5.slice(0,c2.length),c2);
  assert.deepEqual(D.counts(A),a);
  H.update(JSON.stringify([a,A,c1.length,c2.length,c5])+"\n");
  if(extra){
    assert.deepEqual(P(D.shape(a)),a);
    assert.deepEqual(D.route(null,a).reduce(F,null),a);
    assert.deepEqual(D.series(a,0,5)[2],c2);
    for(const {a:src,n} of D.parents(a))assert.deepEqual(F(src,n),a);
    if(R.is_limit(a)){
      for(const [n,target] of [[1,c1],[2,c2],[5,c5]])
        assert(D.parents(target).some(p=>p.n===n&&R.compare(p.a,a)===0));
    }
    const q=D.single(a);
    assert.equal(q.table.length,q.keep.length);
    if(a.length<=7)assert.deepEqual(D.restore(q.table),a);
    if(R.compare(a,[1,4])<0&&a.length<=7){
      const T=D.toTB(a);
      assert.deepEqual(D.fromTB(D.tbText(T)),a);
      assert.deepEqual(D.tbFS(T,2),D.parseTB(D.tbText(D.tbFS(T,2))));
    }
    if(a.length<=7){
      const T=D.toQ(a);
      assert.deepEqual(D.fromQ(D.qText(T)),a);
      for(const i of [1,3]){
        const v=D.qFS(T,i);
        assert.equal(D.tbCmp(D.toQ(D.fromQ(D.qText(v))),v),0);
      }
    }
    if(R.compare(a,[1,3])<0){
      const b=D.bmProjection(a);
      assert.deepEqual(b.keep,q.keep);
      assert.deepEqual(D.fromBM(b.matrix),a);
    }
    const {rows,lines}=D.grid(a);
    for(let i=0;i<rows.length;i++){
      for(const l of lines)assert(l.cells[i].d>=0&&l.cells[i].d<=i);
    }
  }
}
function census(w,top){
  const H=createHash("sha256");let count=0;
  for(const a of enumerate(w,top)){
    count++;
    add(a,H,count%239===1||a.length<=4);
    if(count%25000===0)say("examined",count);
  }
  return {w,top,count,hash:H.digest("hex")};
}
function deep(){
  const H=createHash("sha256"),paths=["444444444444","5444321","42222222222","6333222","7333322","62342212","9423132253","2523212","3524135314","5223333","522365"];
  for(const word of paths){
    const p=Array.from(word,Number), a=p.reduce(F,null);
    assert.deepEqual(P("TOP"+p.map(i=>"["+i+"]").join("")),a);
    add(a,H,true);
  }
  return {paths:paths.length,hash:H.digest("hex")};
}
const d=deep(),c=census(full?7:5,5);
const record={census:c,deep:d};
console.log(JSON.stringify(record));
if(!process.argv.includes("--emit")&&fs.existsSync(__dirname+"/checks.json")){
  const reference=require("./checks.json");
  assert.deepEqual(record,reference[full?"full":"quick"]);
}
