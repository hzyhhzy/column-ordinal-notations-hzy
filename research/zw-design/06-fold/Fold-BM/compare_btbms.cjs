'use strict';
// node compare_btbms.cjs path/to/btbms-e0mn-comparison-20261022/native.cjs
// The loader checks the SHA-256 of its local BTBM.ts before evaluation.
const path=require('node:path'), assert=require('node:assert/strict');
if(!process.argv[2]) throw Error('请提供 AutoGuogao/output/btbms-e0mn-comparison-20261022/native.cjs 的路径');
const {load}=require(path.resolve(process.argv[2]));
const {B,btFS}=load();
let calls=0, tests=0;
const eq=(x,y)=>{assert.equal(B.compare(x,y),0);tests++};
const fs=(x,i)=>{calls++;return btFS(x,i,1200)};
const print=x=>B.display(x,'plain');
const parse=s=>B.from_display(s);
const e=(value,height=[])=>({value,height});
const L=parse('()(1^(2,1))(2)'), A=parse('()(1^(2,1))');
function K(g,t=1){
  const c=g.length;
  return [...g,[e(0),e(0)],[e(c,[[e(c+1),e(0)]])],
    ...Array.from({length:t-1},()=>[e(c)])];
}
const G=K(A,2), V=[...G,[e(4)]];
const shift=(w,n)=>w.map(x=>x.map(r=>e(r.value+n,shift(r.height,n))));
function Q(d,p,z){
  const c=d.length, h=shift(z,c+1).map(x=>x.length?x:[e(c)]);
  return [...d,[e(p,h)]];
}
const pathTo=(dest,full)=>{
  const digits=[];
  let x=L;
  if(full)console.log('L   '+print(x));
  for(let k=0; B.compare(x,dest)!==0; k++){
    assert(k<120 && B.compare(dest,x)<0);
    let n=0,y;
    do {assert(n<=12);y=fs(x,n++);} while(B.compare(y,dest)<0);
    digits.push(n-1); x=y;
    if(full)console.log(String(k+1).padStart(2)+'  ['+(n-1)+']  '+print(x));
  }
  eq(x,dest);
  return digits.join('');
};
console.log('BTBMS 默认基本列，列内为 index，(0) 表示空列。\n');
eq(fs(fs(parse('()(1^(2,1),1)'),2),0),L);
eq(fs(L,0),A);
const trace=pathTo(G,true);
assert.equal(trace,'110002111100000102010');
console.log('\nL → G   '+trace+'\nL → V   '+pathTo(V,false));
console.log('\nG 的直接基本项');
for(let n=0, t=K(A);n<=32;n++){
  eq(fs(G,n),t); eq(fs(V,n),K(A,n+2));
  if(n<=6)console.log('['+n+'] '+print(t));
  t=K(t);
}
const close=(b,d,p)=>{
  let z=[];
  for(let i=0;i<=10;i++){
    z=Q(d,p,z);eq(fs(b,i),z);
  }
};
close(A,[[]],0);
for(let j=1,g=A;j<=10;j++,g=K(g)){
  close(K(g),[...g,[e(0),e(0)]],g.length);
  for(let t=1;t<=9;t++){
    let w=g;
    for(let n=0;n<=10;n++){
      w=K(w,t);
      eq(fs(K(g,t+1),n),w);
    }
  }
}
console.log('\n原生取项 '+calls+' 次，核对 '+tests+' 个等式。仅检验有限语法。');
