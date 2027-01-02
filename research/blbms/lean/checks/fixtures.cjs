'use strict';
// Send complete event sequences, including every goal, to the Lean checker.
// Run from research/blbms/lean. Both repository layouts are supported.
const fs=require('node:fs'), path=require('node:path');
const file=['../../../../refs/column','../../../../'].map(dir =>
  path.resolve(__dirname,dir,'external/BLBMS/BLBMS-v2.ne-rewritten.js')).find(f=>fs.existsSync(f));
if(!file) throw new Error('Missing BLBMS-v2.ne-rewritten.js');
const N=require(file);
const n=+(process.argv[2]||600), maximum=+(process.argv[3]||25);
const out=fs.openSync(process.argv[4]||'fixtures.txt','w');
function flatten(q) {
  const id=new Map(), row=[], last=[];
  function loop(m,d){
    for (const c of m){
      id.set(c,row.length);
      row.push([d,c]);
      for (const e of c){
        id.set(e,row.length);
        row.push([d+1,e]);
        loop(e.height,d+2);
      }
    }
  }
  loop(q,0);
  for(let b=q; b.length && b.at(-1).length;) {
    const e=b.at(-1).at(-1);
    last.push(e); b=e.height;
  }
  let {goals}=N.inspect(q);
  const val=normalized=>row.flatMap(([d,k])=>Array.isArray(k)?[d,0,0,0]:
    [d,k.value,k.starred&&(!normalized||!last.includes(k))?1:0,id.get(goals.get(k))]).join(',');
  const original=val(false);
  const high=last.map(e=>e.starred);
  last.forEach(e=>e.starred=false);
  goals=N.inspect(q).goals;
  const normal=val(true);
  last.forEach((e,i)=>e.starred=high[i]);
  return [original, normal, row.length];
}
let count=0;
const queue=[], seen=new Set();
function add(q,w,force=false){
  if(!q.length)return;
  const k=N.nativeDisplay(q);
  if(seen.has(k))return;
  const [_,b,l]=flatten(q);
  if(!force && l>maximum)return;
  seen.add(k);
  queue.push([q,w,b]);
}
for (const w of ['311010011111101011102102101','31101001111110100102010','2120221121']){
  let q=N.LIMIT,r='';
  for(const k of w){q=N.FS(q,+k); add(q,r+=k,true);}
}
for (let j=0;j<9;j++){
  const q=N.FS(N.LIMIT,j);
  add(q,String(j),true);
  fs.writeSync(out,['seed',j,flatten(q)[0]].join('|')+'\n');
}
for(let i=0;i<Math.min(queue.length,n);i++){
  const [q,w,a]=queue[i];
  for(let j=0;j<4;j++){
    const t=N.traceFS(q,j),x=t.expr;
    if(!Array.isArray(x))throw Error(Object.keys(t).join(','));
    const [b,c]=flatten(x);
    fs.writeSync(out,[w,j,a,b,c,t.insertions].join('|')+'\n');
    add(x,w+j);
    count++;
  }
}
fs.closeSync(out);
console.log('Checks: 9 seeds, '+count+' steps');
