"use strict";
const assert=require("node:assert/strict");
const G=require("./GWC-P.ne-rewritten.js");
const P=G.display.from_display,R=G.display_equiv["幂式"];
const katex=process.argv[2]&&require(require.resolve("katex",{paths:[require("node:path").resolve(process.argv[2])]}));
const end=Date.now()+40000;
const test=new Map([
 ["S3","λ"],["1,3,3","ε⁺(λ)"],["1,3,2,4","λ^(2)"],
 ["1,3,2,4,2,4","λ^(3)"],["1,3,2,3,5","λ·ε[0]"],["1,3,1,3","λ·2"],
 ["S4[2]","τ[2,1]"],["S4[2][1][2]","λ^(λ)"],["S4[2][1][3]","λ^(λ^(λ))"],
 ["S4[3]","τ[2,2]"],["S4[4]","τ[2,3]"],["S4[3][1]","ε⁺(τ[2,1])"],
 ["S4[3][1][1]","τ[2,1]^(2)"],["S4[2][2]","ε[λ+ω]"],
 ["S4[2][3]","ε[λ+ω^(ω)]"],["S4[2][3][1]","ε[λ+ω·2]"],
 ["S4[2][3][5]","ε[λ+ω^(5)]"],["S4[2][4]","ε[λ+ω^(ω^(ω))]"],
 ["S4[2][5]","ε[λ+ω^(ω^(ω^(2)))]"],
 ["1,3,4[8]","ε[λ+ω^(ω^(ω^(ω)))]"],["(1,3,4)[9]","ε[λ+ω^(ω^(ω^(ω^(2))))]"],
 ["S4[2][6]","ε[λ+ω^(ω^(ω^(3)))]"],["S4[2][7]","ε[λ+ω^(ω^(ω^(4)))]"],
 ["S4[2][8]","ε[λ+ω^(ω^(ω^(ω)))]"],["S4[2][9]","ε[λ+ω^(ω^(ω^(ω^(2))))]"],
 ["S4[2][8][2]","ε[λ+ω^(ω^(ω^(5)))]"],["S4[2][9][2]","ε[λ+ω^(ω^(ω^(ω·2)))]"],
 ["S4[2][8][2][2][2][1][1][2][1]","ε[λ+ω^(ω^(ω^(4)·2))]"],
 ["S4[2][9][2][2]","ε[λ+ω^(ω^(ω^(ω+2)))]"],
 ["S5[2]","τ[3,1]"],["S5[2][1]","ε⁺(Λ[3])"],["S5[2][1][1]","Λ[3]^(2)"],
 ["S5[2][1][1][3]","Λ[3]·τ[2,2]"]
]);
let formulas=0,rows=0;
function check(a) {
  assert(Date.now()<end);
  for(const view of Object.values(G.display_equiv)){
    const v=view.latex(a);
    if(katex)katex.renderToString(v,{throwOnError:true,strict:false,trust:false});
    assert(!/undefined|NaN|Infinity/.test(v));
    formulas++;
  }
  rows++;
}
for(const [s,val] of test){
  let a=P(s);assert.equal(R.plain(a),val,s);
  check(a);
}
for(let s=3;s<=7;s++){
  for(let i=0;i<=5;i++){
    for(let n=0;n<=10;n++){
      const a=P("S"+s+"["+i+"]["+n+"]");
      check(a);
      for(let j=1;j<=3;j++)check(G.FS(a,j));
    }
  }
}
console.log({exact:test.size,rows,formulas,katex:!!katex});
