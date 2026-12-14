"use strict";
// Run with node --single-threaded --max-old-space-size=256 tbms-exact.cjs [NE-rewritten-checkout].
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
const start=Date.now(), limit=38;
let tests=0, limitCuts=0, empties=0, finiteCuts=0, maxLen=0, distinct=0;
function plus1(c) {
    if(!c.length)return [[1,nat]];
    a.equal(tb.compare(c[0][1],nat),0);
    return [[c[0][0]+1,nat], ...c.slice(1)]
}
const lift=(X,A)=>X.concat(A.map(plus1));
const times=(A,n)=>Array(n).fill(A).flat();
function ladders(X,n){
    let Q=X.slice()
    for(let i=1;i<=n;i++)
        Q.push([[i,nat]],[[i+1,nat],[1,w]])
    return Q
}
const header=tb.from_display("()(1^ω)(1,1)")
let root=tb.INFINITY();
for (let k of [3,1,2,1,1,0,2,0,1,1]) root=FS(root,k);
console.log("path:",display(root));
equal(root,header);
for(let i=1;i<=8;i++){
    const S=FS(header,i);
    equal(S,ladders(P,i));
    equal(ladders(P1,i),lift(P1,ladders(P1,i-1)));
    equal(S,lift(P,ladders(P1,i-1)))
}
const checks=[];
function check(A) {
    a(A.length>0 && A.length<=limit);
    distinct++;
    a(Date.now()-start < 40000 && distinct<=3000)
    for(let n=0;n<4;n++){
        let B=FS(A,n);
        for(let X of [P,P1]) {
            let L=lift(X,A),H=FS(L,n)
            tests++;maxLen=Math.max(maxLen,H.length)
            if(A.at(-1).length){
                equal(H,lift(X,B))
                let s=A.at(-1).at(-1)[1]
                if(tb.compare(s,w)===0)limitCuts++;else finiteCuts++
                const M=parents(A),N=parents(L);
                for(let j=0;j<A.length;j++)
                    if(A[j].length) a.equal(JSON.stringify(N[j+X.length]),JSON.stringify(M[j].map(p=>p+X.length)))
            }else{
                equal(H,times(lift(X,A.slice(0,-1)),n+1))
                empties++
            }
        }
        if(n<3 && B.length && B.length<=limit) checks.push(B)
    }
}
for(let i=0;i<=5;i++)checks.push(ladders(P1,i))
for(let h=1;h<=6;h++){
    const A=[[],Array(h).fill([1,nat])];
    checks.push(A)
    if(h>=2)equal(FS(ladders(P,1),h-2),lift(P,A))
}
let seed=0x750021;
let seen=new Set;
for (let k=0;k<4400 && checks.length && distinct<1350;k++){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  const j=seed % checks.length,A=checks[j];
  checks[j]=checks.at(-1);checks.pop();
  const key=display(A);
  if(!seen.has(key)){seen.add(key);check(A)}
}
console.log({distinct,tests,limitCuts,finiteCuts,empties,maxLen,elapsed:Date.now()-start})
