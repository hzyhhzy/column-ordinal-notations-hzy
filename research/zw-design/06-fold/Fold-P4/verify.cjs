/* Node smoke tests and differential checks. Optional argument from verify.py. */
"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
let registered;
global.register_notation=x=>{registered=x;};
const R=require("./Fold-P4.ne-rewritten.js");
delete global.register_notation;
assert.equal(registered,R);
const {parse,shape,calibrate,inspect,trace,decode,counts,step}=R.fold;
const show=R.display.plain,eq=assert.deepEqual;
let terms=0,arms=0,steps=0,ranks=0,pure=0,fastSteps=0;
function check(c){
  eq(parse(show(c)),c); eq(parse(shape(c)),c); eq(parse(calibrate(c)),c);
  eq(counts(decode(c)),c);
}
let previous;
for(const c of R.init()){
  if(previous!==undefined)assert(R.compare(previous,c)>0);
  previous=c;
  check(c);
  if(c?.length)assert(R.draw_diagram.draw_diagram(c).width>0);
}
for(const bad of ["","-1","1,,2","2,3","1,1,3","1,2,9","1,9","3,4","0,1","2[1.2]","2[-1]","1|π","__proto__","constructor"])
  assert.throws(()=>parse(bad),undefined,bad);
for(const m of [1,2,3,5,10,60,120]){
  const c=parse("λ["+m+"]");
  eq(c.map(BigInt),Array.from({length:m+1},(_,i)=>1n<<BigInt(i)));
  check(c);
  assert(R.compare(c,R.FS(c,1))>0);
}
for(let i=2;i<20;i++){
  eq(parse("T"+i),parse("2["+(i-1)+"][1][1][1][1][1]"));
  check(parse("T"+i));
}
function exact(x,s){
  const c=parse(x),a=inspect(c,false);
  eq(a.value,s,x);
  ranks++;
}
const power=n=>n===1?"ω":n===2?"ω²":n===3?"ω³":"ω^"+n;
const term=(n,k)=>power(n)+(k===1?"":"·"+k);
for(let m=1;m<=9;m++){
  exact("4[2]["+m+"]","U(ω + "+m+")");
  exact("5[2][1]["+m+"]","U(ε₀ + "+m+")");
  exact("5[2][2]["+m+"]","U(ε₀ + ω·"+(m+1)+")");
  for(const j of [1,4,9])exact("5[2][2]["+m+"]["+j+"]","U(ε₀ + "+term(1,m)+" + "+j+")");
  exact("4[3]["+m+"]","U(ω·"+(m+2)+")");
  exact("4[4]["+m+"]","U("+power(m+2)+")");
  exact("4[5]["+m+"]","U(ω^("+power(m+1)+"))");
  for(let n=1;n<=6;n++){
    const x="4[4]["+m+"]["+n+"]";
    exact(x,"U("+term(m+1,n+1)+")");
    for(const k of [1,2,4,7])exact(x+"["+k+"]","U("+term(m+1,n)+" + "+term(m,k)+")");
  }
}
exact("5[2][3]","U(ε₀ + ω^(ω·2))");
exact("5[2][3][1][1]","U(ε₀ + ω^(ω))");
const point="5[2][3][2][1][1][1]";
exact(point,"U(ε₀ + ω^(ω + 1) + ω²)");
eq(parse(point),[4,3,3,2,1,1,1,2]);
eq(inspect(parse("6[2][3][1][1][2][1][1]")).last.paths.map(t=>t.g),[1,2]);
for(let n=1;n<=18;n++){
  exact("5[2][3]["+n+"]","U(ε₀ + ω^(ω + "+n+"))");
  exact(point+"["+n+"]","U(ε₀ + ω^(ω + 1) + "+term(1,n)+")");
  exact("5[2][3][1][1]["+n+"]","U(ε₀ + "+(n===1?"ω²·2":power(n+1))+")");
  for(let k=1;k<=7;k++){
    const w=n===2?"ω + 1":"ω + "+(n-1);
    const val=n===1?"ω^(ω)"+(k===1?"":"·"+k):"ω^("+w+")·"+(k+1);
    exact("5[2][3]["+n+"]["+k+"]","U(ε₀ + "+val+")");
  }
}
for(let a=2;a<=16;a++){
  const c=parse("E("+a+"+1)");
  eq(c,[a,1,6,2,7,4]);
  for(const n of [0,1,3,5]){
    const expected=[a,1,6,2,7];
    for(let j=1;j<=n;j++)expected.push(j+2,j+7);
    eq(R.FS(c,n),expected);
  }
}
eq(parse("4[4][1][1]"),[3,3,3,1,2]);
eq(parse("4[4][5][5]"),[3,3,3,2,2,2,2,1,2,2,2,2,2]);
for(const path of ["4[2]","4[3]","4[4]","4[6]","5[3][3]","6[3][3][2]"]){
  const c=parse(path),t=trace(c,9);
  for(const a of t.terms)eq(a.count,R.FS(c,a.n));
}
if(process.argv[2]){
  for(const line of fs.readFileSync(process.argv[2],"utf8").trimEnd().split(/\r?\n/)){
    const z=JSON.parse(line),c=z.c;
    try{
      const A=decode(c),d=inspect(c);
      eq(counts(A),c);
      if(c&&d.columns.every(s=>s.kind!=="matrix")){pure++;fastSteps+=z.fs.length;}
      if(terms%30===0)check(c);
      eq(d.columns.filter(x=>x.kind==="arm").length,z.arms.length);
      for(const a of z.arms){
        const x=d.columns[a.j];
        for(const [k,v] of Object.entries(a))eq(x[k],v,k+" at "+a.j);
        arms++;
      }
      for(const [n,b] of z.fs){
        eq(R.FS(c,n),b);
        eq(counts(step(A,n)),b);
        if(c===null||c.length)assert(R.compare(c,b)>0);
        steps++;
      }
      terms++;
    }catch(err){
      console.error("Input",show(c));throw err;
    }
  }
  assert(terms>=1000);
}
console.log({terms,arms,steps,ranks,pure,fastSteps});
