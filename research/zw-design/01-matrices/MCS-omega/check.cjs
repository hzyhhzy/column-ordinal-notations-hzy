"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs"), vm=require("node:vm"), path=require("node:path");
let M;
vm.runInNewContext(fs.readFileSync(path.join(__dirname,"MCS-omega.ne-rewritten.js"),"utf8"),
    {register_notation: n=>{assert(!M); M=n;}},{timeout:800});
const D=M.display,C=M.display_equiv["计数序列"],G=M.display_equiv["矩阵"],V=M.display_equiv["竖排箭头"];
const terms=JSON.parse(fs.readFileSync(0,"utf8"));
const init=M.init();
for(let i=1;i<init.length;i++) assert(M.compare(init[i-1],init[i])>0);
for(let j=0;j<30;j++) {
  let a=M.FS(null,j);
  assert.equal(C.plain(a),j<2?String(j):"1,"+j);
  assert.equal(D.plain(a),D.plain(D.from_display("S"+j)));
}
assert.equal(C.plain(D.from_display("[][0][1^1]")),"1,2,4");
assert.equal(C.plain(D.from_display("S1202")),"1,1202");
for (const s of ["[0]","[][1]","[][0>1,0]","[][0^999999999]"])assert.throws(()=>D.from_display(s));
for (const s of ["2", "1,1,2", "1,2,999", "1,?", "1,0"]) assert.throws(()=>C.from_display(s));
// Independent reference. Both ends of every arrow and an actual first seam.
// For very large counts, cache by a prefix of the stack long enough to
// retain the first difference against every possible donor end.
const deadline = Date.now()+17000;
function rawCounts(a) {
  const memo=new Map();
  let fuel=4200000;
  function end(st,[h,f]) {
    const next=st.slice(), level=h<=f[0] ? h : 1000000+h-f[0];
    while(next.length && next[next.length-1]<level) next.pop();
    next.push(level);
    return next;
  }
  function above(s,t){
    for(let i=0; i<Math.min(s.length,t.length);i++) if(s[i]!==t[i])return s[i]>t[i];
    return s.length>t.length;
  }
  const seen = new Set();
  const ends=Array.from(a,w=>Array.from(w).reduce((s,t)=>{
    const b=end(s,t);
    seen.add(b.toString());
    return b;
  },[]));
  function erase(stack,[h,f]) {
    if(--fuel<0 || memo.size>260000 || Date.now()>deadline)throw Error("reference budget");
    if(!above(ends[f[f.length-2]],stack))return BigInt(h)+1n;
    let part=stack;
    if (memo.size>1500) {
      for (let i=1; i<stack.length; i++) {
        const sub=stack.slice(0,i);
        if (!seen.has(sub.toString())) {part=sub;break;}
      }
    }
    const key=part+"|"+h+"|"+f;
    if(memo.has(key))return memo.get(key);
    const c=f[0],p=f[f.length-2], x=f[f.length-1];
    const images = new Map();
    for(let k=0;k<f.length;k+=2)images.set(f[k],f[k+1]);
    const image=i=>i<c?i:i>=p?i+x-p:images.get(i);
    const repl=h ? [[h-1,f]] : [];
    const floor=h ? end(stack,repl[0]) : stack;
    let old=[];
    for(const t of a[p]){
      old=end(old,t);
      const g=t[1];
      if(g[g.length-2]>=c || !above(old,floor))continue;
      const moved=Array.from(g,image);
      if(moved.every(Number.isInteger))repl.push([t[0],moved]);
    }
    let r=1n;
    for(const t of repl){ r+=erase(stack,t);stack=end(stack,t); }
    memo.set(key,r);
    return r;
  }
  return Array.from(a,w=>{
    let stack=[],r=1n;
    for(const t of w){r+=erase(stack,t);stack=end(stack,t);}
    return r;
  }).join(",")||"0";
}
let prev, steps=0, counts=0, replay=0, reference=0;
for (const [s,d,children] of terms) {
  const a=D.from_display(s);
  assert.equal(D.plain(a),s);
  assert.equal(D.plain(V.from_display(V.plain(a))),s);
  assert.equal(D.plain(G.from_display(G.plain(a))),s);
  for(const t of [D.html(a),G.html(a),V.html(a),V.latex(a)])assert(!/NaN|undefined|Infinity/.test(t));
  if(prev!==undefined)assert(M.compare(prev,a)<0);
  prev=a;
  if(d!==null){assert.equal(C.plain(a),d);counts++;}
  const seq=C.plain(a);
  assert.equal(seq,rawCounts(a)); reference++;
  if(!seq.includes("?")){assert.equal(D.plain(C.from_display(seq)),s);replay++;}
  else if(process.env.COUNT_DEBUG) console.log("partial",seq,s.slice(0,550));
  for(const [i,x] of children.entries()){
    const b=M.FS(a,i);
    assert.equal(D.plain(b),x);
    if(a.length)assert(M.compare(b,a)<0);
    steps++;
  }
}
console.log({views:terms.length,steps,counts,replay,reference});
