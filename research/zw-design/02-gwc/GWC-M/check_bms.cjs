/* Node 20+. Local checks through 12445 and the larger endpoint 1244567.
 * node check_bms.cjs [path-to-ne-rewritten]
 * If the checkout is supplied, use its own BM.ts parent and expansion functions.
 */
"use strict";
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const text=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
const body=text("GWC-M-BMS.html").match(/<script id="engine">([\s\S]*?)<\/script>/)[1];
const {G,T,Mfs,top:upper,parse,locationInBms,speed,pair,lex,inv}=Function(body+
    "\nreturn {G,T:translate,Mfs:bmfs,top:TOP_PAIR,parse:parseView,locationInBms,speed,pair:pairsPlain,lex:lexA,inv:toGWC}")();
const rule=require("./GWC-M.ne-rewritten.js");
const top=parse("12445");
const BM={};
if(process.argv[2]) {
  const base=path.resolve(process.argv[2]);
  const ts=require(require.resolve("typescript",{paths:[base]}));
  const src=fs.readFileSync(path.join(base,"src/notations/BM-like/BM.ts"),"utf8");
  const start=src.indexOf("export function parents("),end=src.indexOf("export function infinity_FS");
  assert(start>=0 && end>start);
  const js=ts.transpileModule(src.slice(start,end),{compilerOptions:{
    target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS}}).outputText;
  Function("exports",js)(BM);
}
const expand=(m,n)=>BM.expand?BM.expand(m,n,true):Mfs(m,n);
const cmp=(M,N)=>{
  for(let i=0;i<Math.min(M.length,N.length);i++){
    const d=lex(M[i],N[i]);if(d)return d;
  }
  return Math.sign(M.length-N.length);
};
const deadline=Date.now()+110000;
const budget=()=>assert(Date.now()<deadline,"time limit");
// From the standard three-column diagonal, take actual expansions and [0]
// cuts. A successful test produces a finite standardness witness.
function standard(target) {
  let m=[[0,0],[1,1],[2,2]];
  for(let t=0;t<400;t++) {
    const v=cmp(m,target);
    if(!v)return;
    assert(v>0);
    const smaller=m.slice(0,-1);
    m=cmp(smaller,target)>=0?smaller:expand(m,target.length-smaller.length).slice(0,target.length);
  }
  throw Error("standardness budget");
}
const alpha=parse("12444567656765"), B=[4,5,6,7,6,5,6,7,6];
const rep=(x,n)=>Array.from({length:n},()=>x).flat();
const H=[[0,0],[1,1]], V=[[2,0],[3,0],[4,0],[3,0]];
const native=H.concat([[1,0],[2,1]],V,V,[[2,0]]);
assert.deepEqual(T(alpha).M,native);
assert.deepEqual(rule.display.from_display("S3[3][2]"),top);
assert.deepEqual(T(top).M,H.concat([[2,0]]));
for(let j=0;j<=26;j++) {
  const a=rule.FS(alpha,j);
  assert.deepEqual(a,[1,2,4,4].concat(rep(B,j+1)));
  assert.deepEqual(T(a).M,expand(native,j));
  if(j>0){
    const ab=rule.FS(top,j+2);
    assert.deepEqual(T(ab).M,expand(T(top).M,j));
    assert.equal(ab.length,T(ab).M.length+4);
  }
}
for(const s of ["0","1","12","1212121212","124","12444","124445","124446","1244466",
                  "12444665","12444657","124446576","12444665768","12444567656765","12445"]){
  const a=parse(s);assert.deepEqual(parse(pair(T(a).M)),a);
}
function run(w,active,N,higher=false) {
  let count=0,limits=0,children=0,exact=0,prev=null;
  const hist={};
  let z=higher?upper:top;
  while(z.length){
    budget();assert(++count<170000);
    const U=T(z),M=U.M;
    if(prev)assert(cmp(M,prev)<0);
    prev=M;
    if(!higher) {
       assert(3*z.length<=7*M.length);
       assert(z.length<=M.length+4*z.filter(v=>v===1).length);
    }
    if(!active || count%59===1)standard(M);
    if(count%317===1)assert.deepEqual(inv(M),z);
    const f=speed(U),x=U.record.at(-1);
    if(f) {
      limits++;
      assert(f.from<=3 && f.c>=-2);
      hist[f.c]=(hist[f.c]||0)+1;
      if(BM.parents)BM.parents(M).forEach((r,j)=>{
        assert.equal((r[0]??-1)+1,U.p[j]);assert.equal((r[1]??-1)+1,U.q[j]);
      });
      let before=null,step=-1;
      for(let n=0;n<=N;n++){
        const y=rule.FS(z,n),t=T(y,2100).M,p=locationInBms(U,t);
        children++;
        if(before){
          assert.deepEqual(y.slice(0,before.length),before);
          if(step<0)step=y.length-before.length;
          assert.equal(y.length,before.length+step);
        }
        before=y;
        if(p.p>=0) {
          const a=expand(M,p.p);
          assert(cmp(a,t)<=0);assert.equal(cmp(a,t)===0,p.exact);
          assert(!cmp(a,Mfs(M,p.p)));
        }
        assert(cmp(t,expand(M,p.p+1))<0);
        if(n>=f.from) {
          if(!p.exact||p.p!==n+f.c)throw Error(JSON.stringify({z,M,n,f,p,t}));
          exact++;
        }
      }
    }
    z=active&&!(x.r&&(x.g||x.k))?z.slice(0,-1):rule.FS(z,w-z.length+1).slice(0,w);
  }
  console.log({width:w,higher,activeOnly:active,count,limits,children,exact,hist,NER:!!BM.parents});
}
run(12,false,5);
run(15,true,7);
assert.deepEqual(T(upper).M,H.concat(rep([[2,0]],3)));
for(let m=3;m<=32;m++){
  let a=rule.FS(rule.FS(parse("124456"),m),2);
  for(let k=0;k<m-2;k++)a=rule.FS(rule.FS(a,1),2);
  assert.equal(a.length,3*m+2);
  const U=T(a);
  assert.equal(U.M.length,2*m+3);
  standard(U.M);
  for(let n=1;n<=10;n++)
    assert.deepEqual(T(rule.FS(a,n),3000).M,expand(U.M,n===1?0:n+2*m-4));
}
run(14,true,7,true);
