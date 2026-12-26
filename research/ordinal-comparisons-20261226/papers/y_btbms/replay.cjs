'use strict';
// Native checks of the bottom translation and root-preserving replay.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y}=require('./bridge.cjs');
const {G,F}=require('./capsule.cjs');
const {shape}=require('./extended.cjs');
const {H,T,e,actual}=require('./frozen.cjs');
const eq=(a,b)=>same.deepStrictEqual(a,b);
const hits={};const add=(k,n=1)=>hits[k]=(hits[k]||0)+n;
const lead=(a,b)=>{let i=0;while(i<a.length&&i<b.length&&a[i]===b[i])i++;return i};
function cmp(a,b){
    const i=lead(a,b);
    if(i===a.length||i===b.length)return a.length-b.length;
    return a[i]>b[i]?1:-1;
}
function walk(a,b,label='paths'){
    let count=0,accelerated=false;
    assert(cmp(a,b)>=0);
    while(cmp(a,b)){
        const m=lead(a,b);
        if(m===b.length){count+=a.length-m;a=a.slice(0,m);continue}
        count+=a.length-m-1;
        a=a.slice(0,m+1);assert(a[m]>b[m]);
        if(a[m]-b[m]>5n){
            // expandValues_first_seam_succ followed by truncation, iterated.
            const w=F(a,1);assert(w.length>m&&w[m]===a[m]-1n);
            a[m]=b[m]+1n;accelerated=true;add('runs');
        }
        let n=1,t=F(a,n);assert(t.length>m&&t[m]===a[m]-1n);
        if(cmp(t,b)<0){
            n=Math.ceil((b.length-m)/(t.length-m));
            t=F(a,n);assert(cmp(t,b)>=0,'no native path');
        }
        a=t;count++;assert(count<100000);
    }
    eq(a,b);add(label);add('ySteps',count);add(accelerated?'accelerated':'nativeOnly');
}
function norm(y,x){
    return shape(y).slice(x).map((C,i)=>C.map(c=>c.map((p,r)=>
        !i&&!r?'bottom':p<x?'external'+p:p-x)));
}
function returning(a,x,batch){
    const cell=Y.build(a).root;
    eq(cell,{layer:0,row:1,column:x});
    const y=a.length-1,base=a.slice(0,-1),d=a[y]-1n-a[x];
    const f=w=>base.concat(w.slice(x).map(q=>q+d));
    const seen=new Set();
    let seed=918273645+13*x+y;
    const rand=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>6)%m};
    for(let n=0;n<=3;n++)eq(f(F(a,n)),F(a,n+1));
    for(let j=0;j<batch;j++){
        const s=rand(3),p=F(a,s),root=F(a,s+1);
        let q=p;
        for(let h=0;h<=10&&q.length>=x+4;h++){
            const id=q.join(',');
            if(!seen.has(id)){
                seen.add(id);
                const u=f(q);assert(cmp(q,u)<0);assert(cmp(u,a)<0);
                eq(norm(q,x),norm(u,y));add('graphs');
                const plus=q.concat(q[x]+1n);
                eq(shape(plus).at(-1),[[x],[]]);add('entry');
                if((h<4||rand(4)===0)&&q.length<60&&u.length<83){
                    walk(root,u);walk(u,q,'backward');walk(a,plus,'addOne');
                    walk(F(a,s+2),f(plus),'addOneReplay');
                }
            }
            const old=q;
            const c=Y.build(q).root;
            let n=q.length>49||!c||c.column===x&&c.layer===0&&c.row===0?0:rand(3);
            if(c&&c.column<x&&n){
                assert(c.row===1&&c.layer===0);add('oldCross');
                if(c.column>1)add('oldNonzero');
            }
            if(c&&c.column===x&&c.row===1&&n)add('sameCross');
            if(q.length===x+4)break;
            q=F(q,n);
            if(q.length>64)q=q.slice(0,48);
            assert(cmp(q,old)<0);
            assert(q.slice(x+1).every(z=>z>q[x]));
        }
    }
}
function testB(){
    for(let i=2;i<=5;i++){
        const b=G(H,i),x=2*(i-1);
        for(let k of [1,2,3]){
            const hot=G(G(b,k),0);
            const last=k===1?hot:G(G(b,k),1);
            for(let a of [hot,last]){
                for(let n of [0,1]){
                    const u=G(a,n),z=G(a,n+1);
                    const r=u.concat([[e(x)]]);
                    const ns=actual(z,r,'bAppend');
                    add('bAppends');add('bSteps',ns.length);
                }
            }
        }
    }
}
function run(batch=+process.env.BATCH||16){
    for(let i=2;i<=6;i++)for(let k=0;k<=2;k++){
        const a=F(F(T,i-1),k).slice(0,-2),x=5+4*(i-2);
        returning(a,x,batch);add('seeds');
    }
    testB();console.log(hits);
}
if(require.main===module)run();
module.exports={walk,cmp,norm,returning,run,testB,hits};
