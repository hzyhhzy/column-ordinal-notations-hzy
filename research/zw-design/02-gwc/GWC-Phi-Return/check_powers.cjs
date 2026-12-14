"use strict";
const assert=require("node:assert/strict");
const G=require("./GWC-Phi.ne-rewritten.js");
const P=G.display.from_display,R=G.display_equiv["幂式"];
const katex=process.argv[2]&&require(require.resolve("katex",{paths:[require("node:path").resolve(process.argv[2])]}));
const end=Date.now()+40000;
const test=new Map([
 ["S3","λ"],["1,3,3","ε⁺(λ)"],["1,3,2,4","λ^(2)"],
 ["1,3,2,4,2,4","λ^(3)"],["1,3,2,3,5","λ·ε[0]"],["1,3,1,3","λ·2"],
 ["1,2,3","ω^(ω)"],["1,2,2,2","ω^(3)"],["1,3,2,4,3","λ^(ω)"],
 ["S4[2]","μ[2,1]"],["S4[2][1][2]","λ^(λ)"],["S4[2][1][3]","λ^(λ^(λ))"],
 ["S4[3]","μ[2,2]"],["S4[4]","μ[2,3]"],["S4[3][1]","ε⁺(μ[2,1])"],
 ["S4[3][1][1]","μ[2,1]^(2)"],["S4[2][2]","ε[λ+ε[0]]"],
 ["S4[2][3]","ε[λ+Φ[2,1](ε[0])]"],["S4[2][3][1]","τ[2,1]"],
 ["S4[2][3][1][1]","ε[λ+ω^(ω^(ε[0]·2))]"],
 ["S4[2][3][1][2]","ε[λ+ε[ω]]"],["S4[2][3][1][3]","ε[λ+Φ[2,1](3)]"],
 ["S4[2][3][2]","ε[λ+Φ[2,1](ω^(ω))]"],
 ["1,3,4[8]","ε[λ+Φ[2,1]^(6)(ε[0])]"],
 ["(1,3,4)[9]","ε[λ+Φ[2,1]^(7)(ε[0])]"],
 ["S5[2]","μ[3,1]"],["S5[2][1]","ε⁺(Λ[3])"],["S5[2][1][1]","Λ[3]^(2)"],
 ["S5[2][1][1][3]","Λ[3]·μ[2,2]"],["S5[3][3][1]","τ[3,2]"]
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
const U=G.display_equiv["递推"];
let exactRows=0;
for (let d of [2,3,7])for(let k of [1,3]){
  const label=k===1?(d===2?"λ":"Λ["+d+"]"):"μ["+d+","+(k-1)+"]";
  for(let i=2;i<11;i++)for(let j=0;j<12;j++){
    const A=P("S"+(d+2)+"["+(k+1)+"]["+i+"]["+j+"]");
    const v=j===0?"1":j===1?"ω":"e^("+j+")(1)";
    const h=i-2;
    const right=h?"Φ["+d+","+k+"]"+(h>1?"^("+h+")":"")+"("+v+")":v;
    const value="ε["+label+"+"+right+"]";
    assert.equal(U.plain(A),value,A.join(","));
    exactRows++;
  }
}
console.log({exactRows,exact:test.size,rows,formulas,katex:!!katex});
