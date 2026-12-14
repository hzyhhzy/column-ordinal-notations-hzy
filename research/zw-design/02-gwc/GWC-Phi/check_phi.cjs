"use strict";
const fs=require("node:fs"),readline=require("node:readline"),assert=require("node:assert/strict");
const path=require("node:path");
const file=path.join(__dirname,"GWC-Phi.ne-rewritten.js");
const G=require(file),V=G.display_equiv,P=G.display.from_display;
// Access the private decoder without extending the public NER object.
const local={};
const src=fs.readFileSync(file,"utf8").replace("module.exports=notation;","module.exports=notation; module.decode=decode;");
new Function("module",src)(local);
const until=Date.now()+160000;
function graph(A){
  const known=new Map(),ids=new Map(),out=[];
  function visit(F){
    if(!F.length)return 0;
    if(!known.has(F)){
      const key=F.map(x=>[x.P,x.d,x.r,visit(x.a),x.v,x.w.map(e=>[e.t,e.s,e.f])]);
      const s=JSON.stringify(key);
      if(!ids.has(s)){out.push(key);ids.set(s,out.length);}
      known.set(F,ids.get(s));
    }
    return known.get(F);
  }
  visit(A);
  return out;
}
(async()=>{
  let count=0,lists=0,views=0,large=0;
  for await(const s of readline.createInterface({input:process.stdin,crlfDelay:Infinity})){
    if(count>=40000||Date.now()>until)throw Error("size/time limit");
    const [a,n,b,q,r]=JSON.parse(s);
    try{
      const A=P(a),B=G.FS(A,n);
      assert.equal(G.display.plain(B),b);
      assert(G.compare(B,A)<0);
      const C=G.FS(A,n+1);
      assert.deepEqual(B,C.slice(0,B.length));
      if(q!==null){
        assert.deepEqual(graph(local.decode(A)),q);
        assert.deepEqual(graph(local.decode(B)),r);
        assert.deepEqual(P(V.列表.plain(A)),A);
        assert.deepEqual(P(V.列表.plain(B)),B);
        lists+=2;
      }
      if(A.some(x=>typeof x==="string"))large++;
      if(count<240||count%32===0){
        assert.deepEqual(A,JSON.parse(JSON.stringify(A)));
        for(const v of Object.values(V)){
          const t=v.html(A);
          assert(t&&!/undefined|NaN|Infinity|[<>]null/.test(t));
          if(v.from_display)assert.deepEqual(A,v.from_display(v.plain(A)));
          const math=v.latex(A);
          assert(math&&!/undefined|NaN|Infinity/.test(math));
          views++;
        }
      }
      count++;
    }catch(e){console.error("case",count,a,"["+n+"]",b);throw e;}
  }
  console.log({count,lists,views,large});
  assert.equal(count,Number(process.argv[2]));
})().catch(e=>{console.error(e);process.exitCode=1;});
