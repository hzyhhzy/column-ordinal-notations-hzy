"use strict";
// Optional audit. supply path to the upstream archive's load-tbm.cjs as argv[2].
const assert=require("node:assert/strict");
const path=require("node:path");
const {B,hashes}=require(path.resolve(process.argv[2])).loadTBM();
const cmp=B.vertical_compare, eq=(x,y)=>cmp(x,y)===0, native=(a,n)=>B.TBM.FS(a,n);
let seed=40721;
function rnd(n){seed=Math.imul(seed,1664525)+1013904223|0;return Math.floor(((seed>>>0)/4294967296)*n);}
let met={total:0,vertical:0,copy:0,rows:0,wide:0,tall:0,highCopies:0,hook:0,deep:0,offset:0,skip:0};
function project(A){
  const ends=A.map(C=>B.column_verticals(C)),P=B.parents(A,ends);
  const ranges=[[],...ends.flat()].sort(cmp).filter((x,i,T)=>!i||!eq(x,T[i-1]));
  const caps=[];
  let prev=A.map((_,k)=>Array.from({length:k},(_,i)=>k-i-1));
  for(let r=0;r+1<ranges.length;r++){
    const lo=ranges[r],hi=ranges[r+1],now=[],d=[];
    for(let k=0;k<A.length;k++){
      const j=ends[k].findIndex(x=>cmp(x,lo)>0);
      const v=j<0?0:A[k][j][0];
      if(!v){now.push([]);d.push(0);continue;}
      const p=prev[k].find(x=>d[x]<v);
      assert.equal(p,P[k][j][0],"nearest");
      assert.equal(d[p]+1,v,"depth");
      const line=[p,...now[p]];
      for(const y of line){
        assert(prev[k].includes(y),"nest");
        for(const x of ends[y]){
          const l=j?ends[k][j-1]:[];
          assert(cmp(x,l)<=0||cmp(x,ends[k][j])>=0,"segment synchronization");
        }
      }
      now.push(line);d.push(v);
    }
    prev=now;met.rows++;
    caps.push({lo,hi,p:now.map(t=>t.length?t[0]:-1)});
  }
  return {ends,P,caps};
}
function audit(A,X,n){
  const Y=native(A,n),YY=B.expand(A,n);
  assert.equal(B.compare(Y,YY),0);
  assert(B.compare(Y,A)<0);
  const Z=project(Y);
  met.total++; met.wide=Math.max(met.wide,Y.length);met.tall=Math.max(met.tall,Z.caps.length);
  const N=A.length-1;
  if(!A[N].length){assert.equal(Y.length,N);return Y;}
  if(!B.is_one(A[N].at(-1)[1])){
    met.vertical++;
    assert.equal(Y.length,A.length);
    const H=Z.ends.at(-1).at(-1);
    assert(cmp(H,X.ends.at(-1).at(-1))<0);
    for(const z of Z.caps)if(cmp(z.lo,H)<0){
      const old=X.caps.find(t=>cmp(t.hi,z.lo)>0);
      assert.equal(z.p.at(-1),old.p.at(-1),"vertical projection");
    }
    return Y;
  }
  const b=X.P[N].at(-1)[0],m=N-b,t=X.ends[N].at(-2)||[];
  assert.equal(Y.length,N+n*m);met.copy++;
  if(m>1&&t.length&&n>1)met.offset++;
  if(n>0&&A.some(C=>C.some(x=>!B.is_one(x[1])))){
    met.highCopies++;
    if(t.length)met.hook++;
    if(t.some(x=>!B.is_one(x)))met.deep++;
  }
  const levels=[...X.caps.map(c=>c.lo),...Z.caps.map(c=>c.lo)];
  for(const q of levels){
    const u=X.caps.find(a=>cmp(a.hi,q)>0)?.p||Array(N+1).fill(-1);
    const v=Z.caps.find(a=>cmp(a.hi,q)>0)?.p||Array(Y.length).fill(-1);
    const pred=u.slice(0,N);
    for(let i=1;i<=n;i++){
      pred.push(cmp(q,t)<0?u[N]+(i-1)*m:u[b]);
      for(let k=b+1;k<N;k++)pred.push(u[k]>=b?u[k]+i*m:u[k]);
    }
    assert.deepEqual(v,pred,"copy projection");
  }
  return Y;
}
const reps=+(process.argv[3]||360);
for(let d=1;d<=6;d++){
  for(let i=0;i<reps;i++){
    let A=B.infinity_FS(d);
    for(let k=0;k<29&&A.length;k++){
      if(A.length>27||JSON.stringify(A).length>1900){met.skip++;break;}
      const X=project(A);
      const high=A.at(-1).length&&!B.is_one(A.at(-1).at(-1)[1]);
      const n=i<6&&k<d?i:high?(rnd(10)<5?0:rnd(4)):rnd(5);
      const Y=audit(A,X,n);
      if(i%12===0&&k%4===0)audit(A,X,2);
      A=Y;
    }
  }
}
// Force non-unit lower segments below the final unit and nontrivial horizontal copies.
for(const prefix of [[3,1,2,1],[3,1,3,1,1,0]]){
  for(let r=1;r<=4;r++)for(let f=1;f<=4;f++)for(let h=1;h<=3;h++){
    const start=[...prefix,r,...(prefix.length>4?[0]:[]),f,h].reduce((a,n)=>native(a,n),B.INFINITY());
    for(let i=0;i<18;i++){
      let A=start;
      for(let j=0;j<12&&A.length;j++){
        if(A.length>32||JSON.stringify(A).length>2400){met.skip++;break;}
        const X=project(A);
        const n=!j?i%4:rnd(4);
        A=audit(A,X,n);
      }
    }
  }
}
console.log(JSON.stringify({hashes,met}));
