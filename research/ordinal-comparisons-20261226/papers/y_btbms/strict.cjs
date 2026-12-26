'use strict';
// Standalone cross-check: native NER B steps and the SRPD Python source.
const {B,E,W,cmp,encode,read,route,walkTo,point}=require('./bridge.cjs');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const same=(a,b)=>assert.deepEqual(structuredClone(a),structuredClone(b));
const L=B.parse('(0)(1^(2,1))(2)');
const stats={states:0,cuts:0,inner:0,rewrites:0,steps:0,initial:0,maxCols:0};
const native=!!process.env.CHECK_NATIVE;
function rename(z,phi){
    return z.map(col=>col.map(({value,height})=>({value:phi(value),height:rename(height,phi)})));
}
function project(b,r){
    assert.equal(r[0],0);
    assert.equal(r.at(-1),b.length-1);
    for(let i=1;i<r.length;i++)assert(r[i-1]<r[i]);
    if(b.length>1)assert.equal(b[1][0].value,0);
    const order=new Map(r.map((a,i)=>[a,i]));
    return rename(r.map(k=>b[k]),p=>{assert(order.has(p));return order.get(p)});
}
function replace(b,r,col){
    const x=b.length-1;
    const t=[...b.slice(0,x),...rename([col],i=>r[i])];
    assert(B.compare(t,b)<0);
    if(native){
        stats.rewrites++;
        stats.steps+=walkTo(b,t,40000,8).length;
    }
    return t;
}
function seed(m){
    let b=B.expand(L,m-1),r=[0];
    assert(m>0);
    for(let i=1;i<=m;i++){
        const d=i===1?W:i-2, x=b.length-1;
        for(let j=r.at(-1)+1;j<=x;j++)same(b[j],[encode(j,r.at(-1),r.at(-1))]);
        const ready=replace(b,r.concat(x),[d,d,E].map(v=>encode(i,i-1,v)));
        b=B.expand(ready,1);r.push(x);
        same(b[x],[d,d].map(v=>encode(x,r[i-1],v===W?W:r[v])));
        stats.initial++;
    }
    assert.equal(b.length,m*(m+1)/2+1);
    return [b,r];
}
function verify(g,b,r){
    assert.equal(g.length,r.length-1);
    const A=read(project(b,r));
    g.forEach((col,i)=>col.forEach((p,k)=>{
        assert(k<p&&p<=i);
        assert(route(A,i+1,p,[k]));
    }));
    stats.states++;
    stats.maxCols=Math.max(stats.maxCols,b.length);
}
function pay(b,r,c,j,n){
    const x=r.length-1, beta=[j], d=j?j-1:W;
    assert(0<=j&&j<c&&c<x&&n>0);
    for(let pass=0;pass<x;pass++){
        const t=project(b,r), A=read(t);
        assert(route(A,x,c,beta));
        const i=A[x].findIndex(u=>cmp(u.v,beta)>=0);
        const {p:y,a}=A[x][i];
        assert(y>=c&&a>d&&route(A,y,c,beta));
        const col=t[x].slice(0,i).concat([d,d,E].map(v=>encode(x,y,v)));
        const pre=t.slice(0,x).concat([col]);
        read(pre);
        const q=y===c?n:1, h=B.expand(replace(b,r,col),q);
        const next=r.slice(0,x);
        for(let count=1;count<=q;count++)for(let k=y;k<x;k++)next.push(r[k]+count*(r[x]-r[y]));
        const trimmed=h.slice(0,next.at(-1)+1);
        same(project(trimmed,next),B.expand(pre,q));
        if(y===c){stats.cuts++;return [trimmed,next]}
        b=h.slice(0,r[x]+1);stats.inner++;
    }
    throw Error('donor did not decrease');
}
function step(g,b,r,n){
    const col=g.at(-1);
    if(!n||!col.length)return [b.slice(0,r.at(-2)+1),r.slice(0,-1)];
    return pay(b,r,col.at(-1),col.length-1,n);
}
function main(){
    same(walkTo(point('H1'),L),[2,0]);
    function visit([g,v],b,r){
        verify(g,b,r);
        v.forEach((sub,n)=>visit(sub,...step(g,b,r,n)));
    }
    JSON.parse(fs.readFileSync(require("node:path").join(__dirname,"strict-input.json"), "utf8")).forEach((tree,i)=>visit(tree,...seed(i+1)));
    console.log(stats);
}
if(require.main===module)main();
module.exports={L,project,seed,verify,step};
