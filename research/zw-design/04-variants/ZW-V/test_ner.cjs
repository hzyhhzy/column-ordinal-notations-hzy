"use strict";
const fs=require('node:fs'),vm=require("node:vm"),A=require('node:assert/strict');
const file=__dirname+'/ZW-V.ne-rewritten.js',R=require(file),D=R.display,P=D.from_display;
let table=[];vm.runInNewContext(fs.readFileSync(file,'utf8'),{register_notation:v=>table.push(v)});
A.equal(table.length,1);
const G=R.display_equiv.GWC.plain;
const init=R.init();
for(const [i,w] of init.entries()){
  A.deepEqual(P(G(w)),w);
  A.deepEqual(P(D.plain(w)),w);
  A.deepEqual(P(R.display_equiv['结构码'].plain(w)),w);
  A.equal(JSON.stringify(table[0].display.from_display(D.plain(w))),JSON.stringify(w));
  if(i)A(R.compare(init[i-1],w)>0,D.plain(w));
}
for(const bad of ['G(2)','G(1,3)','1+L','1+0','W(','G(1,2,3,0)','-1','2,1,7,6',
   'E(L+1)[1a]','E(0)[-3]','1,7,10','C(1,3,3,6)','C(1,2,4)','C(1,3,3,4,7,9)'])
  A.throws(()=>P(bad),bad);
A.deepEqual(P("E(L+1)[0]"),P("L"));
A.deepEqual(P("1,4,7,10"),P("E(E(0))"));
A.deepEqual(P("V(L,0)"),P("L"));
A.deepEqual(P("ε(Λ)"),P("L"));
A.deepEqual(P("C(1,3,3,4,3)"),P("E(L+W(1)+1)"));
A.deepEqual(P("C(1,3,3,5)"),P("E(L+E(0))"));
A.equal(G(P("E(L+1)[2]")),"C(1,3,2,4,3,5)");
A.deepEqual(P("TOP[6]"),P("L"));
A.equal(P("W(1)[2000]").length,2001);
A.throws(()=>P('TOP[9999999999]'));
const data=JSON.parse(fs.readFileSync(0,"utf8")||'[]');
let prev=null,matched=0;
for(const [s,w,b,lim,g,rel] of data){
  const v=P(s);
  A.deepEqual(v,w,s);A.equal(D.plain(w),s);
  A.deepEqual(P(w.join(',')||'0'),w);
  A.equal(R.is_limit(w),lim);
  A.equal(R.compare(prev,v),rel);
  A.equal(R.compare(w,w),0);
  for(let i=0;i<b.length;i++)A.deepEqual(R.FS(w,i),b[i],s+'['+i+']');
  if(g!==null){
    A.equal(G(v),'C('+(g.join(',')||'0')+')');
    A.deepEqual(P(G(v)),v);matched++;
  }else A.equal(G(v),s);
  prev=v;
}
console.log(JSON.stringify({records:data.length,matched}));
