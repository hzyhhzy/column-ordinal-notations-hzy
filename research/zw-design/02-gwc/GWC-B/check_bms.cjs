/* Node 20+. Local test of the theorem for GWC-B <= 12445677646.
 * node check_bms.cjs [path-to-ne-rewritten]
 * If the checkout is supplied, use its own BM.ts parent and expansion functions.
 */
"use strict";
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const text=name=>fs.readFileSync(path.join(__dirname,name),"utf8");
const body=text("GWC-B-BMS.html").match(/<script id="engine">([\s\S]*?)<\/script>/)[1];
const {G,T,Mfs,top,parse,locationInBms,speed,pair,lex,W}=Function(body+
    "\nreturn {G,T:translate,Mfs:bmfs,top:TOP_PAIR,parse:parseView,locationInBms,speed,pair:pairsPlain,lex:lexA,W}")();
const rule=require("./GWC-B.ne-rewritten.js");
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
const deadline=Date.now()+85000;
const budget=()=>assert(Date.now()<deadline,"time limit");
const first=parse("124456776455");
const H=[[0,0],[1,1]],V=[[2,0],[3,0],[4,0],[3,0]];
const repeat=(a,n)=>Array.from({length:n},()=>a).flat();
const K=(j,k=0)=>[[1,0],[2,1],...repeat(V,j),...repeat([[2,0]],k)];
assert.deepEqual(rule.display.from_display("S3[3][5][2][2][1][1][0][1]"),top);
assert.deepEqual(rule.FS(top,2),first);
assert.deepEqual(T(first).M,H.concat(K(2,1)));
const six=T(parse("1244555"));
assert.deepEqual(six.p,[0,1,1,3,3,3]);
assert.deepEqual(six.q,[0,1,0,3,0,0]);
for(let n=0;n<=16;n++){
  const z=rule.FS(first,n),m=T(z).M;
  assert.deepEqual(z,first.slice(0,-1).concat(repeat([4,6,6,5],n)));
  assert.deepEqual(m,H.concat(repeat(K(2),2*n),K(1,1)));
  assert.deepEqual(T(G.fs(parse("1244555"),n)).M,expand(six.M,n+1));
  if(n) {
    assert(cmp(expand(T(first).M,2*n-1),m)<0);
    assert.deepEqual(T(z.slice(0,-2)).M,expand(T(first).M,2*n-2));
    assert.deepEqual(T(z.slice(0,-1)).M,expand(T(first).M,2*n-1));
  }
  assert(cmp(m,expand(T(first).M,2*n))<0);
}
for(const s of ["0","1","12","124","1244555","124456","12445666","124455554445","124456776455","12445677646"]){
  const a=parse(s);assert.deepEqual(parse(pair(T(a).M)),a);
}
function checkProfile(u) {
  let L=[];
  for(const x of u.record){
    if(!x.h)L=[];
    if(x.plain)continue;
    const e=x.e;
    if(x.g) {
      let k=0;while(k<e.length && e.at(-1-k)===0)k++;
      const eta=e.slice(0,e.length-k);
      const sources=[...new Set(x.sources)].sort((a,b)=>a-b).map(j=>u.record[j-1]);
      const lo=sources.filter(t=>t.g===1).map(t=>t.e);
      const high=sources.filter(t=>t.g>=2);
      assert(high.length<=1);
      assert.equal(x.path,x.g===2?eta.at(-1)-1:x.g===1&&k===1&&eta.length?eta.at(-1):0);
      assert.equal(x.g>1,k===0);
      const ok=[];
      for(let i=1;i<eta.length;i++)ok.push(eta.slice(0,i).concat([0]));
      for(let i=1;i<k;i++)ok.push(eta.concat(Array(i).fill(0)));
      for(let i=0;i<lo.length;i++){
        if(i)assert(lex(lo[i-1],lo[i])<0);
        assert(ok.some(y=>lex(y,lo[i])===0));
      }
      assert.equal(ok.length>0,lo.length>0);
      if(lo.length)assert.equal(lex(ok.at(-1),lo.at(-1)),0);
      for(let j=0;j<eta.length;j++)for(let p=1;p<=eta[j];p=p===32?W:p+1){
        const cut=eta.slice(0,j).concat([p]),wall=eta.slice(0,j).concat([p===W?1:p-1]);
        for(const z of L)assert(lex(z,cut)>=0||lex(z,wall)<=0);
      }
    }
    while(L.length&&lex(L.at(-1),e)<0)L.pop();
    L.push(e);
  }
}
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
function run(w,active,N) {
  let count=0,limits=0,children=0,double=0,prev=null;
  let z=top;
  while(z.length){
    budget();assert(++count<120000);
    const U=T(z),M=U.M;
    if(prev)assert(cmp(M,prev)<0);
    prev=M;checkProfile(U);
    if(!active || count%161===1)standard(M);
    if(count%317===1)assert.deepEqual(parse(pair(M)),z);
    const f=speed(U),x=U.record.at(-1);
    if(f) {
      limits++;
      if(f.s===2){double++;assert(G.compare(z,first)>=0)}
      if(BM.parents)BM.parents(M).forEach((r,j)=>{
        assert.equal((r[0]??-1)+1,U.p[j]);assert.equal((r[1]??-1)+1,U.q[j]);
      });
      let D=null;
      for(let n=0;n<=N;n++){
        const y=rule.FS(z,n),t=T(y,1200).M,p=locationInBms(U,t);
        children++;
        if(p.p>=0) {
          const a=expand(M,p.p);
          assert(cmp(a,t)<=0);assert.equal(cmp(a,t)===0,p.exact);
          assert(!cmp(a,Mfs(M,p.p)));
        }
        assert(cmp(t,expand(M,p.p+1))<0);
        if(n)assert.equal(p.p,f.s*n+f.c);
        if(n>=2) {
          const m=expand(M,p.p);
          assert(!cmp(t.slice(0,m.length),m));
          if(D)assert(!cmp(D,t.slice(m.length)));
          else D=t.slice(m.length);
        }
      }
    }
    z=active&&!x.g?z.slice(0,-1):rule.FS(z,w-z.length+1).slice(0,w);
  }
  console.log({width:w,activeOnly:active,count,limits,children,double,NER:!!BM.parents});
}
run(12,false,6);
run(17,true,6);
