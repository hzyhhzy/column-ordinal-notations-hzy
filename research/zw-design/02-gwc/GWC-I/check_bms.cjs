/* Node 20+. Local checks through U6.
 * node check_bms.cjs [path-to-ne-rewritten]
 * If the checkout is supplied, use its own BM.ts parent and expansion functions.
 */
"use strict";
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const text=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
const body=text("GWC-I-BMS.html").match(/<script id="engine">([\s\S]*?)<\/script>/)[1];
const {G,T,Mfs,top:upper,parse,locationInBms,speed,pair,lex,inv}=Function(body+
    "\nreturn {G,T:translate,Mfs:bmfs,top:TOP_PAIR,parse:parseView,locationInBms,speed,pair:pairsPlain,lex:lexA,inv:toGWC}")();
const rule=require("./GWC-I.ne-rewritten.js");
const top=upper;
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
const deadline=Date.now()+170000;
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

assert.deepEqual(top,parse("S3[3][8]"));
let b=[[0,0],[1,1],[2,2]];
for(const j of [1,1,5,1])b=expand(b,j);
assert.deepEqual(b,T(top).M);
assert.deepEqual(T(parse('S3[3][8][2]')).M,expand(b,1));
assert.deepEqual(T(parse("1244678")).M,b.slice(0,-3));
assert.deepEqual(T(parse("124467")).M,b.slice(0,-5));
assert.deepEqual(T(parse("124466")).M,[[0,0],[1,1],[1,1]]);
for(const s of ["0","1","12","1212121212","124","1244","12446","124466","124467","1244678",
                "124467778","12446778","12446789","S3[3][5][2][2][1]","S3[3][5][3][2][1][1][1]"]) {
 const a=parse(s),m=T(a).M;
 assert.deepEqual(parse(pair(m)),a);
 standard(m);
}
const peak=parse("1,2,4,4,6,7,8,8,8,9");
for(let n=0;n<=48;n++){
 const leg=rule.FS(peak,n);
 assert.deepEqual(T(leg,5000).M,expand(T(peak).M,n+2));
}
for(let j=1;j<=46;j++){
 const a=parse("S3[3][7]["+j+"]"+"[2][1][1][1]".repeat(j-1));
 const m=T(a,14000).M;
 for(const n of [0,1,2,3,7,18])if(j>1||n)assert.deepEqual(T(rule.FS(a,n),14000).M,expand(m,n-(j===1?1:0)));
}
for(let j=1;j<=40;j++){
 const a=parse("S3[3][5]["+(j+1)+"][2][1]"+"[1][1]".repeat(j-1));
 const m=T(a).M;
 for(const n of [0,1,2,3,9,42]) assert.deepEqual(T(rule.FS(a,n),2000).M,expand(m,n));
}
function run(w,active,N) {
  let count=0,limits=0,children=0,exact=0,prev=null;
  const hist={};
  let z=upper;
  while(z.length){
    budget();assert(++count<170000);
    const U=T(z),M=U.M;
    if(prev)assert(cmp(M,prev)<0);
    prev=M;
    assert(z.length<=9*M.length);
    if(!active || count%59===1)standard(M);
    if(count%317===1)assert.deepEqual(inv(M),z);
    const f=speed(U),x=U.record.at(-1);
    if(f) {
      limits++;
      assert(f.from<=2 && f.c>=-2 && f.c<=2);
      const key=(f.exact?'=':'>')+f.c;
      hist[key]=(hist[key]||0)+1;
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
          if(p.exact!==f.exact||p.p!==n+f.c)throw Error(JSON.stringify({z,M,n,f,p,t}));
          if(p.exact)exact++;
        }
      }
    }
    z=active && x.m<=0?z.slice(0,-1):rule.FS(z,w-z.length+1).slice(0,w);
  }
  console.log({width:w,activeOnly:active,count,limits,children,exact,hist,NER:!!BM.parents});
}
run(11,false,5);
run(14,true,6);
