'use strict';
const assert=require('node:assert/strict');
const {Y,B,ys,E,W,cmp,append,encode,read,route,cut,walkTo}=require('./bridge.cjs');
const H1='(0)(1^(2,1),1)';
const J=B.parse(H1+'(2^(3))');
function inspect(seq,sats){
    const {layers,root}=Y.build(seq);
    if(layers.length===0)return {root,req:[]};
    assert(layers.length<=2);
    const [D,M]=layers,h=D.heights,tip=x=>M&&x>=0&&M.heights[x]===1?M.parents[0][x]:-1;
    const owners=[],roots=[];
    for(let v=0;v<seq.length;v++){
        const O=[],R=[];
        for(let r=0;r<h[v];r++){
            let q=v;
            while(D.parents[r][q]!==-1)q=D.parents[r][q];
            assert.equal(h[q],r);
            R.push(q);
            let t=D.parents[0][v];
            while(t>q&&tip(t)!==q)t=D.parents[0][t];
            if(t>q)O.push(q);
        }
        roots.push(R);owners.push(O);
        if(tip(v)!==-1){
            const q=tip(v);
            assert.equal(tip(q),-1);assert.equal(h[v],h[q]+1);assert.equal(D.parents[h[q]][v],q);
            for(let i=q+1;i<v;i++){
                let t=i;
                while(t>q&&tip(t)!==q)t=D.parents[0][t];
                assert(t>q,'star band');
            }
        }
        for(let r=0;r<h[v];r++){
            const p=D.parents[r][v];
            if(tip(p)!==-1)assert(r<h[p]);
            assert(!sats.has(p));
            if(sats.has(p+1))assert.equal(v,p+1);
        }
        if(sats.has(v)){
            const t=v-1,q=tip(t);
            assert(q>=0&&q+1===t&&h[v]===h[t]&&tip(v)===-1);
            for(let r=0;r<h[v];r++)assert.equal(D.parents[r][v],t);
            assert.equal(owners[q].length,0,'clean root');
            for(let i=q+1;i<seq.length;i++)if(i!==t)assert(tip(i)!==q);
        }
    }
    function price(j,r){
        if(!sats.has(j)&&owners[j].some(a=>h[a]<=r))return [roots[j][r]];
        return Array(r+4).fill(E);
    }
    const req=[];
    for(let j=0;j<seq.length;j++){
        for(let r=0;r<h[j];r++){
            req.push({j,p:D.parents[r][j],price:price(j,r)});
            if(r)assert(cmp(price(j,r-1),price(j,r))<0);
        }
        if(tip(j)!==-1)req.push({j,p:tip(j),price:[tip(j),E]});
    }
    const x=seq.length-1;
    return {root,req,beta:root?(root.layer?[root.column,E]:price(x,root.row)):null};
}
function cover(seq,b,sats){
    const A=read(b);assert.equal(seq.length,b.length);
    const R=inspect(seq,sats);
    for(let {j,p,price} of R.req)if(!route(A,j,p,price))throw Error('lost '+seq.join(',')+' '+j+' '+p+' '+price+' '+B.show(b));
    return R;
}
function step(seq,b,sats,n){
    const {root,beta}=cover(seq,b,sats);
    const x=seq.length-1, S=new Set();
    for(const t of sats)if(t!==x){
        S.add(t);
        if(root&&t>=root.column)for(let k=1;k<=n;k++)S.add(t+k*(x-root.column));
    }
    const a=Y.expand(seq,n).result,c=n&&root?cut(b,root.column,beta,n):b.slice(0,-1);
    cover(a,c,S);
    return [a,c,S];
}
function start(m){
    const a=Y.expand(ys([1,3,4,3]),m).result;
    const u=B.parse(H1+'('+Array(m+4).fill(2).join(',')+')(3,3,3,1^(4,1),1)');
    if(process.env.CHECK_NATIVE) walkTo(J,u,20000,m+6);
    const b=B.expand(u,m);
    const S=new Set(Array.from({length:m+1},(_,i)=>3*i+2));
    cover(a,b,S);
    return [a,b,S];
}
function main(){
    let k=0,active=0,hi=0,max=0;
    const depth=+(process.env.DEPTH||6),n=+(process.env.COUNT||3),l=+(process.env.MAX_COLS||24);
    function dfs(q,d){
        const [a,b,S]=q;
        k++;
        if(!d||!a.length)return;
        for(let j=0;j<=n;j++){
            const {root}=Y.build(a);
            if(j&&root&&a.length-1+j*(a.length-1-root.column)>l)continue;
            active+=+(j>0&&root!=null);
            hi+=+(j>0&&root&&root.layer===1||false);
            max=Math.max(a.length,max);
            const t=step(a,b,S,j);
            dfs(t,d-1);
            if(!root)break;
        }
    }
    for(let m=0;m<=n;m++)dfs(start(m),depth);
    console.log({k,active,hi,max});
}
if(require.main===module)main();
module.exports={J,inspect,cover,step,start};
