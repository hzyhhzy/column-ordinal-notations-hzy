'use strict';
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
const file=path.resolve(__dirname,'GWC-I.ne-rewritten.js'),W=require(file);
// Compare the full diagnostic record separately from the NER display cap.
const raw=fs.readFileSync(file,'utf8').replace('(() => {','return (() => {')
    .split('  const notation={')[0].replaceAll('length>150000','length>3500000');
const dump=Function(raw+'  return a => listText(decode(a,budget()));\n})();')();
const P=W.display.from_display, CD=W.display_equiv['点列'],LD=W.display_equiv['列表'];
const plain=A=>A.length?A.map(x=>x<0?'·'+(-x):String(x)).join(','):'0', flat=A=>A.map(Math.abs);
const start=Date.now();
const init=W.init();
for(let j=1;j<init.length;j++)assert(W.compare(init[j-1],init[j])>0);
for(const a of init)for(const v of [W.display,...Object.values(W.display_equiv)])assert.deepEqual(P(v.plain(a)),a);
let i=0,lists=0,max=0,lp=0,compact=0;
for(const line of fs.readFileSync(process.argv[2],'utf8').split('\n')){
 if(!line)continue;
 const [B,m,V,L]=JSON.parse(line); i++;
 const a=flat(B),b=flat(V);
 try{
    if(Date.now()-start>140000)throw Error('timeout');
    const t=performance.now();
    assert.deepEqual(W.FS(a,m),b);
    if(i%5===0)assert.deepEqual(P(CD.plain(b)),b);
    if(i%3===0)assert.deepEqual(P(CD.plain(a)),a);
    if(i%7===0)assert.deepEqual(P(plain(B)),a);
    if(L!==null){
       const view=LD.plain(a);
       if(L.length>150000){
          assert(view===W.display.plain(a));compact++;
          assert(dump(a)===L,'full diagnostic record differs');
       }else{
          assert(view===L,'displayed record differs');
       }
       assert.deepEqual(P(view),a);lists++;
    }
    if(i%21===0)for(const view of Object.values(W.display_equiv)){
       assert.deepEqual(P(view.plain(a)),a);
       assert(!/NaN|undefined|Infinity/.test(view.html(a)));lp++;
    }
    max=Math.max(max,performance.now()-t);
 }catch(e){console.log('case',i, B,m,V,L?.length);throw e}
}
console.log({i,lists,compact,lp,max,elapsed:Date.now()-start});
