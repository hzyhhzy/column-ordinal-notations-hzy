/* Compare a weighted traversal with literal [1] steps. Test the closed forms of ones.md. */
"use strict";
const R=require("./Fold-P2.ne-rewritten.js");
const assert=require("node:assert/strict");
const {parse,decode,inspect,ones,step}=R.fold;
assert.equal(ones(null),null);
assert.equal(ones(parse("BO")),null);
assert.equal(ones(parse("2[1]")),null);
assert.deepEqual(ones([]),{total:"0",tail:"0",joins:"0",resumed:"0"});
const seen=new Set();
let replayed=0,visited=0,joins=0,positive=0,formulas=0,large=0,other=0,skip=0,poly=0;
function replay(c){
  const k=c.join(",");
  if(seen.has(k))return;
  seen.add(k);
  const z=ones(c);
  if(!z){other++;return;}
  assert.deepEqual(z,R.fold.tableOnes(c),k);
  if(BigInt(z.total)>1200n){large++;return;}
  let A=decode(c),i=0,first=0,J=0,P=0;
  while(A.length){
    const row=A.at(-1)?.[0],E=row?.[2]===0?row[3]:null;
    A=step(A,1);
    if(E){J+=E.focus.steps;P+=Number(!!E.focus.g);}
    i++;
    if(!first&&A.length<c.length)first=i;
    assert(i<=1200,k);
  }
  assert.deepEqual(z,{total:String(i),tail:String(first),joins:String(J),resumed:String(P)},k);
  assert(BigInt(i)<=4n**BigInt(c.reduce((a,b)=>a+Number(b),0)),k);
  replayed++;visited+=i;joins+=J;positive+=P;
}
function attempt(s){
  try{replay(parse(s));}
  catch(e){if(e instanceof RangeError)skip++;else throw e;}
}
for(const s of [
  "0","1","2","3","4","5","6","7","1,1","4[4][8][1][1]","4[5][5][3]",
  "5[2][2][8]","5[3][3][3]","6[2][2][2][2][2][2]",
  "6[3][3][3]","6[5][5][5][5]","6[8][9][1][1]"
])attempt(s);
for(const a of [3,4,5,6,8,11]){
  for(const n of [1,2,3,4,5,6,7,8,9,10,12,18,25,40,64,92,128]){
    const c=parse(a+"["+n+"]");
    const t=BigInt(n),d=BigInt(a-2),u=2n**(t-1n);
    const expected=a===3?10n*t:9n*t+d*u;
    const z=ones(c);
    assert.equal(BigInt(z.total),expected,c.join(","));
    if(a>=4)assert.equal(BigInt(z.joins),u-t);
    formulas++;
    if(n<=8)attempt(a+"["+n+"]");
  }
}
let seed=20261214;
const draw=m=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)%m);
for(let j=0;j<420;j++){
  const a=3+draw(6);
  attempt(a+Array.from({length:1+draw(a+3)},()=>"["+(1+draw(3))+"]").join(""));
}
function diff(x,q=1n){return x.slice(1).map((a,i)=>a-q*x[i]);}
for(const s of ["3","4[1]","4[2]","4[3]","4[4]","4[5]","5[2][2]","5[3][3]",
    "5[4][4]","6[4][4][4]","6[5][5][5]","5[2]","5[4]","6[4][4]","7[4][4][4]"]){
  const c=parse(s),{levels,h}=inspect(c,false).last,k=levels.length;
  const N=2*k+7;
  const vals=Array.from({length:N},(_,i)=>ones(R.FS(c,i+1)));
  for(const key of ["total","tail","resumed","joins"]){
    const v=vals.map(z=>BigInt(z[key]));
    for(let u=v;u.length;u=diff(u))assert(u[0]>=0n,s+" "+key);
    let w=v;
    if(h>1)for(let i=0;i<=k;i++)w=diff(w,2n);
    // tail uses a single child, the others are totals over the whole term.
    const deg=h>1?k+Number(key!=="tail"):key==="joins"?k+1:Math.max(0,k-1)+Number(key!=="tail");
    if(h>1&&key==="tail")w=w.slice(1); // exceptional fresh-slot term at m=0
    for(let i=0;i<=deg;i++)w=diff(w);
    assert(w.length&&w.every(x=>!x),s+" "+key);
    poly++;
  }
}
assert.equal(ones(parse("6[5]")).total,"109");
assert.equal(ones(parse("4[4][8][1][1]")).total,"217");
assert.equal(ones(parse("6[5][5][5][5]")).total,"32565652");
assert(replayed>125&&positive>150);
console.log({replayed,visited,joins,positive,formulas,poly,large,other,skip});
