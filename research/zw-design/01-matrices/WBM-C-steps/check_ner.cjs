/* Node 20+. Uses the WBM-C release and ne-rewritten's actual BM.ts.
   node check_ner.cjs [path-to-wbm-c-js] [path-to-ne-rewritten] */
"use strict";
const fs=require("node:fs"),path=require("node:path"), assert=require("node:assert/strict");
const base=path.resolve(__dirname,"../..");
const C=require(process.argv[2]?path.resolve(process.argv[2]):path.join(base,"01-matrices/WBM-CNF/WBM-C.ne-rewritten.js"));
const ner=process.argv[3]?path.resolve(process.argv[3]):path.join(base,".research-ne-rewritten");
const ts=require(require.resolve("typescript",{paths:[ner]}));
const src=fs.readFileSync(path.join(ner,"src/notations/BM-like/BM.ts"),"utf8");
const i=src.indexOf("export function parents("),j=src.indexOf("export function infinity_FS");
assert(i>0 && j>i);
const bm={};
Function("exports",ts.transpileModule(src.slice(i,j),{compilerOptions:{
  target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS
}}).outputText)(bm);

const end=Date.now()+25000;
function guard(A){assert(A.length<5000&&Date.now()<end,"size/time budget");return A}
const fsB=(A,n)=>guard(bm.expand(A,n,true));
const fsC=(A,n)=>guard(C.FS(A,n));
const read=w=>C.display.from_display(w.join(","));
const inner=A=>A.slice(1).map(c=>c[1].filter(x=>x>0).map(x=>x-1));
const r=[0,0], b=[[],r,[1,0]];
const E=k=>b.concat(Array(k).fill(r));
const L=(P,Z,p=0)=>P.concat(Z.map(x=>x.length?x.map(i=>i+P.length):[p]));
const e=X=>L(E(1),X,3);
const prefix=L(e(e(E(1))),e(E(3)));
const toValues=A=>{
  const M=[];
  for(let x of A) {
    M.push([0,1].map(k=>x.length>k?1+M[x[k]][k]:0));
  }
  assert.deepEqual(bm.parents(M),A);
  return M;
};
const cmp=(A,B)=>{
  for(let i=0;i<Math.min(A.length,B.length);i++)
    for(let k=0;k<2;k++)if(A[i][k]!==B[i][k])return A[i][k]-B[i][k];
  return A.length-B.length;
};
function standard(M){
  let a=[[0,0],[1,1],[2,2]],path=[];
  for(let i=0;i<1000;i++){
    if(!cmp(a,M)){
      console.log("standard",M.map(c=>c.join("")).join(" "),path.join(","));
      return;
    }
    assert(cmp(a,M)>0);
    let n=0;
    while(cmp(fsB(a,n),M)<0) assert(++n<=80);
    path.push(n);a=fsB(a,n);
  }
  throw Error("path bound");
}
const X=toValues(E(1).concat([[3,0]])), U=toValues(E(1).concat([[3]]));
const M=toValues(L(prefix,bm.parents(U)));
for(const a of [X,U,M])standard(a);
let k=E(1);
const W=[1,2,4,6,4,5,7,9,7,8,10,12,10,3,5,7,5,6,8,10,8,8,8,3,5,7,5,6];
for(let n=0;n<=80;n++){
  assert.deepEqual(bm.parents(fsB(X,n)),k);
  assert.deepEqual(inner(fsC(read([1,2,4,6,4,6]),n)),k);
  assert.deepEqual(bm.parents(fsB(U,n)),E(n+1));
  assert.deepEqual(bm.parents(fsB(M,n)),L(prefix,E(n+1)));
  assert.deepEqual(inner(fsC(read(W),n)),L(prefix,E(n+1)));
  k=L(E(1),k,3);
}
function stride(d,Z,x,s,word) {
  assert.equal(C.debug.returns(x).length,s);
  const y=read(word);
  assert.deepEqual(y,fsC(x,2).slice(0,y.length));
  assert.deepEqual(inner(y).at(-1),[Z.length]);
  let q=Z;
  for(let n=0;n<=18;n++){
    q=L(q,Z).concat(Array(s).fill(r));
    const z=fsC(y,n);
    assert.deepEqual(inner(z),q);
    assert(z.slice(y.length-1).every(c=>c[2]<2));
    assert.deepEqual(bm.parents(fsB(U,s*(n+1)-1)),E(s*(n+1)));
  }
}
for(let d=2;d<=26;d++){
  const P=[1,d+1,4,6,4],a=read(P),y=read(P.concat(4,6));
  assert.deepEqual(a,fsC(read([1,d+1,4,7]),1));
  assert.deepEqual(y,fsC(read(P.concat(5)),1).slice(0,7));
  assert.equal(C.debug.returns(a).length,d-1);
  let z=E(2);
  for(let n=0;n<=18;n++){
    const step=fsC(y,n);
    assert.deepEqual(inner(step),z);
    assert.deepEqual(step.slice(0,5),a);
    assert(step.slice(5).every(c=>c[2]<2));
    z=L(E(2),z,4);
  }
  stride(d,b,a,d-1,[1,d+1,4,6,3,5,7,...Array(d).fill(4)]);
}
stride(2,L(b,b),fsC(read([1,3,4,6,4]),1),3,[1,3,4,6,3,5,7,3,5,7,4,6,8,4,4,4,4]);
console.log("release WBM-C and BM.ts checks passed");
