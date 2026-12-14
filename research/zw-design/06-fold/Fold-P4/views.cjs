/* Reconstruct every small example and compare all secondary formats. */
"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const R=require("./Fold-P4.ne-rewritten.js");
const {parse,history,links,returns,diagram,inspect,trace}=R.fold;
let count=0,routes=0,diagrams=0,replayed=0,viewed=0,deferred=0;
const replayedItems=new Set();
function checkImg(c,mode,active=false){
  const q=diagram(c,{mode,active,terms:4});
  assert(Number.isFinite(q.width)&&q.width>0&&q.height>0);
  assert(!q.extra_text.some(t=>/undefined|\[object Object\]|NaN|交互预算/.test(t.text)),JSON.stringify(q.extra_text.slice(0,2)));
  for(const {text,x,y} of q.extra_text){
    assert.equal(typeof text,"string");assert(x>=0&&x<q.width&&y>=0&&y<q.height);
  }
  for(const z of q.elements)for(const k of ["x1","y1","x2","y2","x","y"])if(z[k]!=null){
    assert(Number.isFinite(z[k])&&z[k]>=0&&z[k]<=(k[0]==="x"?q.width:q.height));
  }
  diagrams++;
}
function check(c,images){
  const sig=R.display.plain(c);
  if(replayedItems.has(sig))return;
  replayedItems.add(sig);
  try{
    const h=history(c),d=inspect(c),v=links(c);
    if(h.actions.reduce((a,t)=>a+Number(t.times),0)<=120&&c?.length<100||!c){
      assert.deepEqual(parse(h.formula),c,h.formula);
      replayed++;
    }else deferred++;
    for(const b of h.batches)assert(b.n>0&&b.end>=b.at&&b.span>0&&b.trim>=0&&b.trim<b.span+b.root);
    for(const t of v){
      for(const j of t.bases){
        assert(typeof j==="number"&&0<=j&&j<t.j,sig+"  "+j);
        if(t.kind==="arm")assert.equal(v[j].kind,"arm");
      }
    }
    if(d.last?.kind==="arm"){
      const r=returns(c),a=r.rows.filter(t=>t.g);
      assert.deepEqual(a.map(t=>[t.g,t.levels,t.cut,t.size]),d.last.paths.map(t=>[t.g,t.levels,t.cut,t.saved]));
      assert.equal(a.length,r.positive);assert.equal(d.last.joins,r.joined);
      if(a.length)assert.deepEqual(a[0].trail.map(t=>t.at),d.last.route);
      for(const x of r.rows){
        routes++;
        let j=-1n;
        for(const z of x.trail){
          assert(BigInt(z.at)>j&&BigInt(z.at)<BigInt(z.until));j=BigInt(z.at);
          for(const v of z.low||[])assert(v.grade<z.layer&&v.to>=0&&v.from>=0);
        }
      }
    }
    for(const repr of Object.values(R.display_equiv)){
      assert.deepEqual(repr.from_display(repr.plain(c)),c);
      assert(!repr.html(c).includes("<script"));
      viewed++;
    }
    if(images){
      for(let mode=0;mode<=3;mode++)checkImg(c,mode);
      checkImg(c,0,true);
    }
    count++;
  }catch(err){console.log("Check failed at",sig);throw err;}
}
let prev;
for(const c of R.init()){
  if(prev!==undefined)assert(R.compare(prev,c)>0);
  prev=c;check(c,true);
}
for(const path of ["J[2][2][3]","REP[2]^11","REP[2]^37","REP[2]^131","1,2,2,2,2,2,2","2,2,2","6[3][2][3][1]","6[5][5][5][5]","λ[60]","4[6][9][1][1]","MIX[5][1][1]","Z[5]","A[5]","BO[3]"])check(parse(path),true);
assert.deepEqual(returns(parse("MIX")).rows.map(t=>t.g),[1,2]);
assert.equal(history(parse("REP[2]^11")).formula,"6[3][3][4][2][3][2]^11");
assert.throws(()=>parse("4 | spoofed view"));
if(process.argv[2]){
  let i=0;
  for(const line of fs.readFileSync(process.argv[2],"utf8").trim().split(/\r?\n/)){
    const row=JSON.parse(line);
    if(i++%5||!row.c||row.c.length>32)continue;
    check(row.c,false);
  }
}
console.log({count,routes,diagrams,replayed,viewed,deferred});
