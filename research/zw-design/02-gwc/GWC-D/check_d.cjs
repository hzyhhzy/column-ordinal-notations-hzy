"use strict";
const fs=require("node:fs"),readline=require("node:readline"),assert=require("node:assert/strict");
const G=require("./GWC-D.ne-rewritten.js"),V=G.display_equiv,P=G.display.from_display;
const until=Date.now()+160000;
(async()=>{
 const file=fs.createReadStream(process.argv[2],{encoding:"ascii"});
 let count=0,lists=0,views=0,large=0;
 for await(const s of readline.createInterface({input:file,crlfDelay:Infinity})){
   if(count>45000||Date.now()>until)throw Error("size/time limit");
   const [a,n,b,q,r]=JSON.parse(s),A=P(a);
   const B=G.FS(A,n);
   assert.equal(G.display.plain(B),b,a+"["+n+"]");
   assert(G.compare(B,A)<0);
   const C=G.FS(A,n+1);
   assert.deepEqual(B,C.slice(0,B.length));
   if(q!==null){
     assert.equal(V.列表.plain(A),q);
     assert.equal(V.列表.plain(B),r);
     assert.deepEqual(P(q),A);
     assert.deepEqual(P(r),B);
     lists+=2;
   }
   if(A.some(x=>typeof x==="string"))large++;
   if(count<320||count%35===0){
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
 }
 console.log({count,lists,views,large});
 assert.equal(count,35000);
})().catch(e=>{console.error(e);process.exitCode=1;});
