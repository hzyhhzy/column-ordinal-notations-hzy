/* Positive suffixes over an exterior parameter column. No knowledge of routes or compressed states is used. */
"use strict";
const R=require("./Fold-P4.ne-rewritten.js");
const {parse,decode,counts,step}=R.fold;
const assert=require("node:assert/strict");
const arm=C=>C?.[0]?.length===4;
let seed=137137;
function draw(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
const examples=[
  "6[2][3][1][1][2][1][1]","5,4,4,1,3,1,1,2","6[2][2][3][1][1][1][1][1][1]","5[2][3][2][1][1][1]","3","4","5","6","7","4[2]","4[3]","4[4]","4[5]","4[6]",
  "4[3][3]","4[4][4]","4[5][4][2]","5[2]","5[3]","5[2][2]",
  "5[2][3]","5[3][2]","5[4][1]","5[3][3]","5[3][2][3]",
  "5[4][3][2][3]","6[3][3]","6[3][3][3]","6[2][2][2][2]",
  "7[3][2][3][1]","8[3][3][2][2][2]"
];
const suffixes=[[1],[2],[1,1],[2,1],[1,3],[1,1,1],[2,1,1],[3,1,1],[9,1,1],[1,2,1],[3,2,1],[2,2,3],[3,3,3]];
for(let d=4;d<=8;d++){
  suffixes.push(Array(d).fill(1),[2,...Array(d-1).fill(1)]);
}
let ok=0,skip=0,visits=0,resumes=0,pairs=0,initial=0,inactive=0,deep=0,original=0;
function state(A){
  const C=A.at(-1);
  return arm(C)?C[0][2]+"/"+C[0][3].D[0].B.live.map(s=>s.g).join(","):"row";
}
function probe(S,path,fixed,c){
  const a=step(S,1),L=path.length;
  if(!arm(a.at(-1))){inactive++;return;}
  const heights=a.at(-1)[0][3].D.map(r=>r.g);
  const bound=g=>g===0?L:L<=g?1:2+Math.ceil(Math.log2(L-g+1));
  const n=fixed||Math.max(...heights.map(bound));
  assert(heights.every(g=>n>=bound(g)));
  const u=step(S,n),v=step(S,n+1);
  const i=u.length-1;
  let A=u,B=v;
  let x=0,y=0,p=0,through=false;
  for(const k of path){
    const z=state(A);
    const C=A.at(-1),D=B.at(-1);
    assert(arm(C)&&arm(D));assert.equal(C[0][2],D[0][2]);
    A=step(A,k);B=step(B,k);
    const ac=counts(A),bc=counts(B);
    assert.deepEqual(ac.slice(i),bc.slice(i+1),JSON.stringify({c,n,path,k,z,ac,bc}));
    x++;
    if(!arm(A.at(-1))){assert(!arm(B.at(-1)));p++;break;}
    if(!C[0][2])y++;
    if(C[0][3].D[0].B.live.some(s=>s.g>=2)&&C[0][3].D[0].B.live.some(s=>s.g===1))through=true;
  }
  ok++;visits+=x;resumes+=y;pairs+=p;deep+=Number(through);
  if(fixed)original++;
}
function test(s,exhaustive){
  let S;
  try{S=decode(parse(s));}
  catch(err){if(err instanceof RangeError){skip++;return;}throw err;}
  if(!arm(S.at(-1)))return;
  initial++;
  const list=exhaustive?suffixes:[Array.from({length:1+draw(6)},()=>1+draw(3))];
  for(const [idx,tail] of list.concat([[9,1,1]]).entries()){
    const fixed=idx===list.length?8:0;
    try{probe(S,tail,fixed,s);}
    catch(err){if(err instanceof RangeError){skip++;continue;}throw err;}
  }
}
for(const s of examples)test(s,true);
for(let j=0;j<500;j++){
  const a=4+draw(5),len=a-3+draw(6);
  test(a+Array.from({length:len},()=>"["+(1+draw(3))+"]").join(""),false);
}
assert(ok>400&&deep>20&&original>20);
console.log({initial,ok,visits,resumes,pairs,deep,original,inactive,skip});
