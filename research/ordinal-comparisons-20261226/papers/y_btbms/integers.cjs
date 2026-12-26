'use strict';
// Integer sequence and its supremum for ordinary BTBMS. See integers.zh.md.
const assert=require("node:assert/strict");
const {Y,B,E,STAR,read,route,cut,point,walkTo}=require('./bridge.cjs');
const seed=B.parse('(0)(1^(2,2)(2))');
const term=m=>B.parse('(0)('+'1^(2,2),'.repeat(m)+'1^(2))');
const allStars=m=>B.parse('(0)('+Array(m).fill('1^(2,2)').join(',')+')');
const stat={roots:0,covers:0,steps:0,multi:0,levels:[],physical:0,letters:0,full:0};
const apply=(b,path)=>path.reduce((obj,k)=>B.expand(obj,k),b);
function price(m,i,L,t,row){
    const top=Array(i).fill(STAR);
    if(i===m)return top.concat(Array(row).fill(E));
    let p=t;
    while(L.parents[row][p]!==-1)p=L.parents[row][p];
    assert.equal(L.heights[p],row);
    return top.concat(p);
}
function inspect(s,b,m){
    assert.equal(s.length,b.length);
    const A=read(b),{layers,root}=Y.build(s);
    stat.covers++;
    assert(layers.length<=m+1);
    layers.forEach((L,i)=>{
        for(let y=1;y<b.length;y++)for(let r=0;r<L.heights[y];r++){
            const beta=price(m,i,L,y,r);
            for(let q=L.parents[r][y];q!==-1;q=L.parents[r][q])
                if(!route(A,y,q,beta))throw Error([s.join(','),B.show(b),y,q,beta].join(' / '));
        }
    });
    if(!root)return null;
    const {layer:i,row,column:c}=root;
    const beta=price(m,i,layers[i],s.length-1,row);
    if(i<m)assert(beta.at(-1)<=c);
    return {beta,c,i};
}
function directed(m,n,d,cap){
    const v=term(m),child=Y.expand([1n,BigInt(m+3)],n).result;
    assert.deepEqual(child,Array.from({length:n+1},(_,j)=>BigInt(m+2)**BigInt(j)));
    const start=n?B.expand(B.expand(v,n),n):[[]];
    const seen=new Set();
    function visit(s,b,left){
        const hit=inspect(s,b,m);
        if(!left||!s.length)return;
        const id=left+'|'+s.join(',')+'|'+B.show(b);
        if(seen.has(id))return;
        seen.add(id);
        for(let k=0;k<=(hit?cap:0);k++){
            if(hit&&s.length-1+k*(s.length-1-hit.c)>22)break;
            const t=Y.expand(s,k).result;
            let p=b.slice(0,-1);
            if(k&&hit) {
                p=cut(b,hit.c,hit.beta,k);
                stat.levels[hit.i]=(stat.levels[hit.i]||0)+1;
                stat.multi+=Number(k>1);
            }
            assert(B.compare(p,b)<0);
            stat.steps++;
            visit(t,p,left-1);
        }
    }
    visit(child,start,d);
    stat.roots++;
}
const caps=[];
function valid(b,m,k,base=0){
    let size=0;
    for(let j=0;j<b.length;j++){
        const t=base+j;
        let cnt=0,bare=0;
        caps[t]??=[[{value:t,height:[]},{value:t,height:[]}]];
        size++;
        for(const {value:v,height:h} of b[j]){
            stat.letters++;
            assert(0<=v&&v<t);
            if(h.length)assert(h[0].length>0&&h[0][0].value===t&&!h[0][0].height.length);
            const cmp=B.compare(h,caps[t]);
            assert(cmp<=0);
            if(cnt===m){assert(!h.length);bare++}
            if(!cmp)cnt++;
            assert(cnt<=m&&bare<=k);
            size+=1+valid(h,m,k,t+1);
        }
        stat.full+=Number(cnt===m);
    }
    return size;
}
function physical(m,count){
    let state=981221+m;
    const rng=()=>((state=(Math.imul(1664525,state)+1013904223)>>>0)/2**32);
    for(let k=0;k<=5;k++)for(let i=0;i<count;i++){
        let b=B.expand(term(m),k);
        for(let j=0;j<42&&b.length;j++){
            const size=valid(b,m,k);
            stat.physical++;
            const n=size>130?0:Math.floor(rng()**1.45*4);
            const c=B.expand(b,n);
            assert(B.compare(c,b)<0);
            b=c;
        }
    }
}
function main(max=5,depth=4,cap=3,count=22){
    const path=walkTo(point('F'),seed);
    assert.deepEqual(apply(point('F'),path),seed);
    console.log('F -> L',path.join(''));
    for(let m=1;m<=max;m++){
        const v=term(m),p=B.expand(seed,m);
        assert.deepEqual(B.expand(seed,m-1),allStars(m));
        assert.deepEqual(p,allStars(m+1));
        assert.deepEqual(apply(p,walkTo(p,v)),v);
        assert(B.compare(allStars(m),v)<0&&B.compare(v,p)<0);
        physical(m,count);
        for(let n=0;n<=cap;n++)directed(m,n,depth,cap);
    }
    console.log(stat);
}
module.exports={term,allStars,seed,price,inspect,valid};
if(require.main===module)main(...process.argv.slice(2).map(Number));
