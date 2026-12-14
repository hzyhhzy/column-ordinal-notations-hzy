/* Input is the JSONL stream from python -B verify.py --jsonl . */
"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
let reg=null;
global.register_notation=R=>{assert(!reg);reg=R;};
const R=require("./Fold-BM.ne-rewritten.js"),{parse,shape,decode,counts,inspect,parents}=R.fold;
assert.equal(R,reg);
const init=R.init();
for(const [j,a] of init.entries()){
  if(j)assert(R.compare(init[j-1],a)>0);
  assert.deepEqual(parse(R.display.plain(a)),a);
  assert.deepEqual(parse(shape(a)),a);
  assert.deepEqual(parse(R.fold.calibration(a)),a);
  assert.deepEqual(parse(R.fold.rowLabel(a)),a);
  if(a?.length)for(const pointers of [false,true]){
    const d=R.draw_diagram.draw_diagram(a,{pointers});
    assert(d.width>0&&d.height>0&&d.extra_text.every(t=>t.x>=0&&t.x<=d.width&&t.y>=0&&t.y<=d.height));
  }
}
for(const z of ["-1","2","1,0","1,1,2","1,,3","TOP[-1]","1,2,9","λ[2]X","1,4 | ()","1,9007199254740992"]){
  assert.throws(()=>parse(z));
}
for(const [q,v] of [["BO[1]","BHO"],["BHO[2]","G0"],["λ[4]","BM3"],["TBMS[2]","T3"],["EL[1]","1,3,2,4,3,5"],["TOP[3]","1,4"],["λ[2]","E0"]]){
  assert.deepEqual(parse(q),parse(v));
}
for(const [s,n,result] of [
  ["1,4,17,84,484",2,[[2,0],[2,1]]],
  ["B(ω^1@1,3,5,8,8)",3,[[3,0],[2,1]]],
  ["1,5,26,161,1228,11272",2,[[2,0],[2,0],[2,1]]],
  ["1,4,18,47,106",2,[[2,2]]]]){
  assert.deepEqual(R.fold.seams(parse(s),n).map(x=>[x.index,x.lost]),result);
}
let N=0;
for(const line of fs.readFileSync(process.argv[2]||0,"utf8").replace(/^\uFEFF/,"").trim().split(/\r?\n/)){
  if(!line)continue;
  const [a,A,i,b]=JSON.parse(line);
  try{
    assert.deepEqual(decode(a),A);
    assert.deepEqual(counts(A),a);
    assert.deepEqual(R.FS(a,i),b);
    if(R.is_limit(a)){
      const path=R.fold.seams(a,i);
      const S=path[0],u=decode(b),head=u[u.length-S.stride];
      const parent=A.at(-1).at(-1)[0];
      assert.equal(S.now,head.filter(([p])=>p<parent).length);
      assert(path.every(z=>z.lost>=0&&(!z.lost||i<=a.length-2)));
    }
    assert.deepEqual(R.FS(a,0),a.slice(0,-1));
    assert.deepEqual(parse(R.display.plain(b)),b);
    if(!(N%23)){
      assert.deepEqual(parse(shape(b)),b);
      assert.deepEqual(counts(decode(b)),b);
      assert.equal(inspect(b).columns.length,b.length);
      if(R.is_limit(a))assert(parents(b).some(z=>z.n===i&&!R.compare(a,z.u)));
    }
  }catch(e){console.error({N,a,b,i});throw e;}
  N++;
}
assert(N>0);
console.log("NER registration, aliases, invalid inputs, diagrams, and",N,"Python cases passed.");
