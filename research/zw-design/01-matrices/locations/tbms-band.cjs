"use strict";
// Run at the workspace with node --single-threaded --max-old-space-size=256.
// Test the claimed alignment using stock TBMS.FS and its independent parent reader.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const vm=require("node:vm"),a=require("node:assert/strict");
const N=path.resolve(process.argv[2]||path.join(__dirname,"../../.research-ne-rewritten"));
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
const start=Date.now();let moves=0,trims=0,omissions=0,maximum=0,copies=0,blanks=0;
function step(A,j){
 a(A.length>0 && A.length<=150 && j>=0 && j<=6);
 a(++moves<45000 && Date.now()-start<45000);
 const B=FS(A,j);a(tb.compare(B,A)<0);
 maximum=Math.max(maximum,B.length);
 return B;
}
function trim(A,n){
 for(let k=0;A.length>n;k++){a(k<350);trims++;A=step(A,0)}
 a.equal(A.length,n);return A
}
let root=tb.INFINITY();
for(const j of [3,1,2,1,1,0]) root=step(root,j);
equal(root,[[],[[1,w],[1,nat]]]);
console.log("L[3][1][2][1][1][0] =",display(root));
const E=(t,c)=>c.map(([v])=>[v+t,nat]).concat(anchor(t));
function check({p,t,X,A,f}){
 if(X.length===1){equal(A,p);return;}
 a.equal(f.length,X.length);
 a.equal(f.at(-1),A.length-1);
 const P=parents(X),Q=parents(A);
 for(let i=0;i<X.length;i++){
   const b=f[i];equal([A[b]],[E(t,X[i])]);
   const z=t+(X[i][0]?.[0]||0);
   if(i+1<f.length) for(let j=b+1;j<f[i+1];j++){a(A[j].length && A[j][0][0]>z);omissions++;}
   a.equal(P[i].length,X[i].length);
   for(let r=0;r<P[i].length;r++)a.equal(Q[b][r],f[P[i][r]]);
 }
}
function seed(A,t,h){
 const p=A.slice(0,-1);
 const base=p.findLastIndex(c=>(c[0]?.[0]||0)===t);
 a(base>=0);equal([p[base]],[anchor(t)]);
 const X=[[],Array(h).fill([1,nat])];
 let B=step(A,h);
 B=trim(step(B,1),p.length+1);
 const obj={A:B,p,t,X,f:[base,p.length]};check(obj);return obj;
}
function sim({A,p,t,X,f},n){
 const i=X.length-1,x=f[i],old=X[i];
 a(i>0);
 const N=step(X,n);
 const prev=f.slice(0,-1);
 if(!old.length||!n){
    if(!old.length)blanks++;
    const B=trim(A,i===1?p.length:prev.at(-1)+1);
    return {A:B,p,t,X:N,f:prev}
 }
 for(let r=t;r>0;r--){
   A=trim(step(step(A,0),1),x+1);
   equal([A.at(-1)],[old.map(([v])=>[t+v,nat]).concat(anchor(r-1))]);
 }
 const pivot=parents(X)[i].at(-1);
 const y=f[pivot],span=x-y;
 const g=prev.slice();
 for(let j=1;j<=n;j++)for(let k=pivot;k<i;k++)g.push(f[k]+j*span);
 const B=trim(step(A,n),g.at(-1)+1);
 copies++;
 return {A:B,p,t,X:N,f:g};
}
let bits=425322;
function random(){bits=(Math.imul(bits,1664525)+1013904223)>>>0;return bits/4294967296}
let trials=0;
for(let t=0;t<=3;t++)for(let h=1;h<=5;h++)for(let run=0;run<12;run++){
  let A=step(root,t+1);
  // Build an extra prefix of columns by first preparing a larger simulated
  // matrix, splitting off an empty source column and using the next lower band.
  if(run%3===0){
    const u=t+1;A=step(root,u+1);
    let wider=seed(A,u,1);
    wider=sim(wider,2);check(wider);
    A=wider.A;
    equal([A.at(-1)],[anchor(t+1)]);
  }
  let e=seed(A,t,h);
  for(let i=0;i<15 && e.X.length>1;i++){
    const n=e.A.length<18 ? (i===0 ? 3 : Math.floor(4*random())):0;
    e=sim(e,n);check(e);trials++;
  }
}
console.log({trials,moves,trims,omissions,maximum,copies,blanks});
