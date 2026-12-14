"use strict";
// node --single-threaded --v8-pool-size=1 check_tbms.cjs /path/to/ne-rewritten
// Only visible code in the source checkout is used, after checking the three blobs.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const vm=require("node:vm"),a=require("node:assert/strict");
const N=path.resolve(process.argv[2]||["../../.research-ne-rewritten","../../../.research-ne-rewritten"]
    .map(f=>path.join(__dirname,f)).find(p=>fs.existsSync(path.join(p,"src/notations/BM-like/TBM.ts"))));
const ts=require(require.resolve("typescript",{paths:[N]})),libs=new Map;
for(const [file,id] of [["utils.ts","73c24e7365dcbeabfad94a28322bff65ed833df5"],
 ["notations/notation_utils.ts","72e327731409179eca84996d0232c015fc230a4c"],
 ["notations/BM-like/TBM.ts","60a9ce1df9d68b22cecc10ce851558907ae87df1"]]){
 const s=fs.readFileSync(path.join(N,"src",file),"utf8").replaceAll("\r\n","\n");
 a.equal(crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+"\0"+s).digest("hex"),id);
 const js=ts.transpileModule(s,{compilerOptions:{target:ts.ScriptTarget.ES2022,
    module:ts.ModuleKind.CommonJS}}).outputText, exports={};
 vm.runInNewContext(js,{exports,require(f){a(libs.has(f));return libs.get(f)}},{filename:file,timeout:2000});
 libs.set("@/"+file,exports);
}
const tb=libs.get("@/notations/BM-like/TBM.ts"),FS=tb.TBM.FS,display=tb.TBM.display.plain;
const nat=tb.ONE(),w=tb.infinity_FS(1),anchor=t=>t?[[t,w]]:[];
const equal=(x,y)=>a.equal(tb.compare(x,y),0,display(x)+" != "+display(y));
const parents=X=>tb.parents(X,X.map(tb.column_verticals)).map(p=>p.map(q=>q[0]));

const P=tb.from_display("()(1^ω)"),P1=tb.from_display("()(1,1^ω)");
const gw=require("./GWC-Phi.ne-rewritten.js"), read=gw.display.from_display;
const F=(x,...s)=>s.reduce((z,j)=>FS(z,j),x), Z=tb.INFINITY();
const prefix=[3,1,2,1,1,0,2,0,1], C=tb.from_display("(1,1)");
equal(F(Z,...prefix,1),P.concat(C));
const target=F(Z,...prefix,2,1,0,1,1,1,0);
equal(target,tb.from_display("()(1^ω)(1,1)(2)(3,1^ω)"));
const check=(u,v)=>a.equal(read(u).join(","),v);
check("1,3,4[1]","1,3,3");
check("1,3,4[3][1]","1,3,3,5,8");
check("1,3,4[3][1][2]","1,3,3,5,7,10");
check("1,3,4[3][1][3][1]","1,3,3,5,7,10,13");
check("1,3,4[3][1][3][2][1]","1,3,3,5,7,10,13,16");
function L(Y,b=1){
  return Y.map(x=>x.length?[[x[0][0]+b,nat],...x.slice(1)]:[[b,nat]]);
}
const B=x=>C.concat(L(x,2)), repeat=(X,n)=>Array(n).fill(X).flat();
for(let j=0;j<15;j++){
  equal(FS(target,j),P.concat(B(FS(P1,j))));
  equal(F(target,0,j),tb.from_display("()(1^ω)(1,1)"+Array.from({length:j+1},(_,k)=>"("+(2+k)+")").join("")));
  const U=read("1,3,3["+j+"]");
  a.equal(U.join(","),Array.from({length:j+1},(_,k)=>[1+k,3+k]).flat().join(","));
}
let seed=52355;
function random(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%m}
let tests=0,roots=0,ordinary=0,seen=new Set(),start=Date.now();
for(let rep=0;rep<4000&&seen.size<1000;rep++){
 let Y=FS(P1,random(4));
 for(let step=0;step<15&&Y.length&&Y.length<28&&seen.size<1000;step++){
  a(Date.now()-start<45000);
  let id=display(Y);
  if(!seen.has(id)){
   seen.add(id);
   const tail=random(2)?B(tb.from_display("()(1)")):[];
   const W=P.concat(tail),U=P1.concat(tail), V=W.concat(B(Y)),V1=U.concat(B(Y));
   for(let n=0;n<4;n++){
    for(let X of [W,U]){
      if(Y.at(-1).length){
        equal(FS(X.concat(B(Y)),n),X.concat(B(FS(Y,n))));ordinary++;
      }else{
        equal(FS(X.concat(B(Y)),n),X.concat(repeat(B(Y.slice(0,-1)),n+1)));roots++;
      }
    }
    let result=V;
    for(let j=1;j<=n;j++)result=result.concat(L(V1,j));
    equal(FS(V.concat(C),n),result);
    for(let X of [V,V1]){
      let actual=FS(X.concat(L(Y)),n);
      equal(actual,Y.at(-1).length?X.concat(L(FS(Y,n))):repeat(X.concat(L(Y.slice(0,-1))),n+1));
    }
    tests+=5;
   }
  }
  Y=FS(Y,random(4));
 }
}
a.equal(seen.size,1000);a(roots>0&&ordinary>0);
console.log({target:display(target),words:seen.size,tests,roots,ordinary});
