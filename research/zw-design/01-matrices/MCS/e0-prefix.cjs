"use strict";
// Both original NER kernels, including the default (long) e0MN FS.
const suffix = (process.argv.includes("--fan") ? "-fan" : "") +
               (process.argv.includes("--grouped") ? "-grouped" : "");
const M = require("./MCS"+suffix+".ne-rewritten.js");
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
let E;
const code = fs.readFileSync(path.join(__dirname,
  "../../../../external/e0MN/e0MN-fast-counting.ne-rewritten.js"),"utf8");
new Function("register_notation",code)(x=>{E=x});
const omega=E.debug.parseOrd("ω");
const toY = [2,1,1,1,1,1,1,0,1,1,0,1,0,1,1,1,1,1,1,0,0];
const visit = (s,y,n) => s.FS(y,n);
const Y=toY.reduce((x,n)=>visit(E,x,n), E.FS("Limit",2));
const Z = m=> m===0 ? [[]] : m===1 ? E.FS("Limit",1) : E.FS(Y,m-2);
const P = m=> M.FS(null,m);
const plain = E.debug.exprToPlain;
const MAX_WIDTH=64, MAX_PATH=10000;
function decode(a) {
  const privateSet=new Set();
  return a.map((w,j)=>{
    const c=[];
    let end=-1, tail=false;
    for (const [h,f] of w) {
      if (f.length>2) {tail=true;continue}
      const [p,t]=f;
      assert(!tail && t===j && p<j && !privateSet.has(p));
      if (h===p+1) {
        assert.equal(end,-1);
        privateSet.add(j);
        c.push({a:p+1,x:j===p+1 ? omega : [{exp:[],coeff:p+2}]});
        end=Infinity;
      } else {
        assert(!privateSet.has(j) && h<=p);
        if (h>end) {
          assert(!c.length || p+1<c.at(-1).a);
          c.push({a:p+1,x:[{exp:[],coeff:h+1}]});
          end=h;
        }
      }
    }
    return c;
  });
}
function prepare(a){
  const w=a.at(-1);
  let max=-1, pos=-1;
  for (let i=0;i<w.length && w[i][1].length===2;i++) {
    if (w[i][0]>max) {max=w[i][0]; pos=i}
  }
  return pos<0 ? null : a.slice(0,-1).concat([w.slice(0,pos+1)]);
}
function simulate(a,n) {
  if (!n) return M.FS(a,0);
  const cut=prepare(a);
  if (!cut) return M.FS(a,0);
  const last=cut.length-1, span=last-cut[last].at(-1)[1][0];
  if (last+span*n>MAX_WIDTH) throw Error("size budget");
  return M.FS(cut,n);
}
function canonical(m,g) {
  let a=P(m), y=Z(m);
  if (g.length>MAX_WIDTH/2) throw Error("width budget");
  for(let i=0;i<MAX_PATH;i++) {
    if (E.compare(y,g)===0) return a;
    if (!y.length || E.compare(y,g)<0) throw Error("outside the source cone");
    let n=0, child=E.FS(y,0);
    while(E.compare(child,g)<0) {
      if (child.length>=g.length || !y.at(-1).length) throw Error("nonstandard input");
      child=E.FS(y,++n);
    }
    a=simulate(a,n);
    y=child;
  }
  throw Error("path budget");
}
function embed(g) {
  if (g.length>MAX_WIDTH/2) throw Error("width budget");
  for(let m=0;m<=g.length;m++)
    if (E.compare(Z(m),g)>=0) return canonical(m,g);
  throw Error("outside the open initial segment");
}
function check(){
  const deadline=Date.now()+15000;
  assert.equal(plain(Y),"()(1:ω)(1:2)(3:1)");
  assert.equal(E.debug.countText(Y),"1,3,3,4");
  const stats={states:0,edges:0,replays:0,privateOmega:0,privateFinite:0,shiftedFinite:0,donor:0};
  const seen=new Map();
  for(let m=0;m<=9;m++) {
    assert.deepEqual(decode(P(m)),Z(m));
    assert.equal(plain(Z(m)),"()"+(m ? "(1:ω)"+"(1:2)".repeat(m-1) : ""));
    assert.deepEqual(embed(Z(m)),P(m));
    const q=[Z(m)];
    const local=new Set();
    for(let i=0;i<q.length && local.size<370;i++) {
      assert(Date.now()<deadline);
      const g=q[i], k=plain(g);
      if(local.has(k)) continue;
      local.add(k);
      const a=canonical(m,g);
      assert.deepEqual(decode(a),g);
      stats.states++;
      if (!seen.has(k)) seen.set(k,[g,embed(g)]);
      if(!g.length) continue;
      const cut=prepare(a);
      if(cut) {
        const [h,[p,j]]=cut.at(-1).at(-1);
        if (h===p+1) stats[j===p+1?"privateOmega":"privateFinite"]++;
        if (g[p].some(t=>t.x[0].coeff>=h+1)) stats.donor++;
        if (g.slice(p+1,-1).some(c=>c.some(t=>t.x[0].coeff>p+1))) stats.shiftedFinite++;
      }
      let prev=[];
      for(let n=0;n<=3;n++){
        const b=E.FS(g,n), x=simulate(a,n);
        assert(E.debug.isLegalExpr(b));
        assert.deepEqual(decode(x),b);
        assert.equal(M.compare(x,a),-1);
        assert.deepEqual(x.slice(0,prev.length),prev);
        prev=x;
        stats.edges++;
        if(n===1) {
          let w=a;
          for(let t=0;t<=50;t++) {
            if (!cut || !M.compare(w,cut)) {
              assert.deepEqual(M.FS(w,cut?1:0),x);
              stats.replays++;break;
            }
            if (w.length>28 || Date.now()>=deadline) break;
            w=M.FS(w,1);
            while(w.length>a.length) w=M.FS(w,0);
          }
        }
        if (b.length<=14 && q.length<3500 && !local.has(plain(b))) q.push(b);
      }
    }
  }
  const list=[...seen.values()].sort(([x],[y])=>E.compare(x,y));
  for(let i=1;i<list.length;i++) assert.equal(M.compare(list[i-1][1],list[i][1]),-1);
  console.log("Source",plain(Y),"canonical images",list.length,stats);
}
if(require.main===module) check();
module.exports={Y,Z,P,embed,canonical,simulate,prepare,decode,E,M,toY};
