"use strict";
// Optional argument: the JSONL stream from verify.py --jsonl, captured as UTF-8.
const A=require("node:assert/strict");
const R=require("./Fold-BM.ne-rewritten.js");
const {parse,decode,counts,rowLabel,rows,rowTerms,band,step,shape}=R.fold;
const F=R.FS,D=R.compare;
let exact=0, limits=0, ties=0, probes=0, windows=0, wide=0, upperChecks=0;
function h(C){return C.length?C.at(-1)[1]:[]}
function max(A){let z=[];for(const C of A)if(D(z,h(C))<0)z=h(C);return z}
const asCodes=H=>H.map(([a,Y])=>[a,counts(Y)]);
function checkRow(c){
  const g=decode(c),t=band(c);
  A(t.exact);
  A.deepEqual(rows(t.terms),c);
  A.deepEqual(rowTerms(c),asCodes(max(g)));
  A.deepEqual(parse(t.lower),c);
  A.deepEqual(parse(rowLabel(c)),c);
  exact++;
  const z=h(g.at(-1));
  if(!z.length)return;
  const [a,Y]=z.at(-1);
  if(!a&&!Y.length)return;  // Successor height.
  limits++;
  const P=max(g.slice(0,-1));
  let prev;
  for(const n of [1,2,3,5]){
    const y=F(c,n),g2=decode(y),r=h(g2.at(-1));
    A.deepEqual(g2,step(g,n));
    A(g2.at(-1).every(([p])=>p===g2.length-2));
    A(D(r,P)>=0&&D(r,z)<0);
    if(prev)A(D(prev,r)<0);
    prev=r;
    if(D(r,P)===0){
      A.equal(n,1);
      A(!band(y).exact);
      A(D(y,rows(asCodes(r)))>0);
      ties++;
    }else{
      A.deepEqual(rowTerms(y),asCodes(r));
      A.deepEqual(rows(asCodes(r)),y);
    }
    probes++;
  }
}
function window(c,g){
  if(c.length<2)return;
  const H=max(g),s=asCodes(H),v=band(c);
  A.deepEqual(v.terms,s);
  const lo=rows(s);
  A(D(lo,c)<=0);
  A.equal(!D(lo,c),v.exact);
  if(!D(lo,c))checkRow(c);
  if(H.length<=4&&H.every(([a,Y])=>!a&&Y.length<=2)){
    const hi=rows(s.concat([[0,[]]]));
    A(D(c,hi)<0);
    A.deepEqual(parse(v.upper),hi);
    upperChecks++;
  }
  windows++;
}
for(const [s,t] of [["0","1,1"],["1","ω"],["2","E0"],["3","BO"],["4","BM3"],["ω","λ"],
    ["ω²","BWW"],["ω^ω","BWEXP"],["λ","T3"],["T3","T4"],["T4","T5"],["T","T"],
    ["S4","S4"],["ω^1@T","S4[2]"],["ω^1@1,3,5,8","1,4,17,84,484"],
    ["ω^2@1,4,17,84,484","1,5,26,161,1228,11272"]]){
  const c=parse("B("+s+")"); A.deepEqual(c,parse(t)); checkRow(c);
}
for(let a=0;a<4;a++){
  for(let i=1;i<=5;i++){
    const c=F([1,a+4],i),d=a? a+3+(i-1)*(a+4):3*i;
    A.deepEqual(rowTerms(F([1,a+4],i+1)),[[a,[1,d]]]);
    checkRow(c);
  }
}
for(const s of ["ω·2","ω·3","ω^3","ω^3·2","ω^2+ω·2","ω^2·2+ω","ω^ω+ω","ω^1,2,2",
    "E0","Z0","BHO","BO","BM3","ω^1@λ","ω^0@1,3,5,8","ω^1@1,3,5,8,8"])
  checkRow(parse("B("+s+")"));
function* finiteCNF(k,left,ts=[]){
  if(ts.length)yield ts;
  if(left)for(let j=k;j>=0;j--)yield* finiteCNF(j,left-1,ts.concat([[0,Array(j).fill(1)]]));
}
for(const ts of finiteCNF(6,4))checkRow(rows(ts));
for(const s of ["B(ω²)[1]","B(ω·3+2)","B(ω^BO+ω·2+3)","λ[55]","TBMS[20]"]){
  const c=parse(s);
  A.deepEqual(parse(rowLabel(c)),c);
  A.deepEqual(counts(decode(c)),c);
  A.deepEqual(JSON.parse(JSON.stringify(c)),c);
}
A.equal(parse("λ[55]").at(-1),"36028797018963968");
A.equal(parse("B(ω^BO+ω·2+3)").at(-1),"1122511105810240583");
A.deepEqual(parse("B(ω²)[2]"),parse("B(ω·2)"));
A.deepEqual(parse("T3[3]"),parse("B(BO)"));
A.deepEqual(parse("T3[4]"),parse("B(BM3)"));
A.deepEqual(parse("B(ω^0@1,6)"),parse("T4"));
A.deepEqual(parse("B(ω^1,3,10)"),parse("T4"));
for(const s of ["B(1+ω)","B(ω^0@1,3,10)","B(ω^TOP)","B(ω·0)","B(ω²+ω³)","B(ω^1,3,5,8)","B(T1)","B(5++)"])
  A.throws(()=>parse(s));
if(process.argv[2]){
  const data=require("node:fs").readFileSync(process.argv[2],"utf8").replace(/^\uFEFF/,"");
  for(const line of data.split(/\r?\n/)){
    if(!line)continue;
    const [c,g]=JSON.parse(line);try{window(c,g)}catch(e){console.error('failed at',c,JSON.stringify(band(c)));throw e}
  }
}
if(process.argv[3]){
  const data=require("node:fs").readFileSync(process.argv[3],"utf8").replace(/^\uFEFF/,"");
  for(const line of data.split(/\r?\n/)){
    if(!line)continue;
    const [a,k,c,g]=JSON.parse(line);
    A.deepEqual(decode(c),g);
    A.deepEqual(counts(g),c);
    A.deepEqual(rows(asCodes(max(g))),c);
    A.deepEqual(parse(rowLabel(c)),c);
    A(D(c,F(c,1))>0);
    wide++;
  }
}
console.log({exact,limits,ties,probes,windows,upperChecks,wide});
