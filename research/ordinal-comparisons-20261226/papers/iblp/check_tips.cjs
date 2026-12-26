'use strict';
// Compare a native Y step to a strictly descending chain of native BTBMS steps.
// All stored addresses are zero based. See tips.md.
const {B,Y,read,cut,route,walkTo,E,W,point}=require('../y_btbms/bridge.cjs');
const assert=require('node:assert/strict');
const T=B.parse('(0)(1^(2,1),1^(2),1)');
const seed=[1n,3n,8n,9n];
const stats={states:0,tips:0,tipPay:0,ordPay:0,lowPay:0,trims:0,checks:0,max:0};
const fee=(q,r)=>[q,...Array(r).fill(E)];

function check(s,b,marks){
    const A=read(b),{layers,root}=Y.build(s);
    assert(layers.length<=2);
    assert.equal(s.length,A.length);
    const [D,M]=layers,L=s.length;
    stats.states++;stats.max=Math.max(stats.max,L);
    if(!L)return {root};
    const h=D.heights,m=Array.from(s,(_,i)=>M?.parents[0]?.[i]??-1);
    const tip=t=>m[t]>=0&&m[m[t]]>=0;
    const a=[],q=[];
    function test(j,p,key){
        assert(route(A,j,p,key),'failed '+s.join(',')+' / '+B.show(b)+' @'+j+'→'+p+' '+key);
        stats.checks++;
    }
    for(let j=0;j<L;j++){
        q[j]=[];
        for(let r=0;r<h[j];r++){
            let i=D.parents[r][j];
            assert(i>=0&&i<j&&!tip(i),'D enters tip');
            if(tip(j))assert.equal(i,m[j]);
            while(h[i]>r)i=D.parents[r][i];
            assert.equal(h[i],r);
            q[j].push(i);
        }
        const g=[...q[j],j].reverse().find(x=>marks.has(x));
        assert(g!==undefined);
        a.push(g);
        if(M)assert(M.heights[j]<=1);
        if(m[j]>=0){
            const p=m[j];
            assert(!marks.has(j));
            assert.equal(q[j][h[p]],p);
            if(tip(j)){
                stats.tips++;
                assert(!tip(p));
                assert.equal(h[j],h[p]+1);
                assert.equal(g,m[p]);
                for(let k=p+1;k<j;k++)assert.equal(m[k],p);
            }else assert.equal(g,p);
            test(j,p,[g,W]);
        }
        for(let r=0;r<h[j];r++){
            const g=a[q[j][r]];
            test(j,D.parents[r][j],fee(g,r-h[g]));
        }
    }
    return {root,h,m,q,a,tip};
}
function act(s,b,marks,n,C=check(s,b,marks)){
    const {root,h,m,q,a,tip}=C, x=s.length-1;
    const y=Y.expand(s,n).result;
    if(!root||n===0){
        stats.trims++;
        return [y,b.slice(0,x),new Set([...marks].filter(u=>u<x))];
    }
    const {column:c,row:r,layer:l}=root, G=new Set();
    for(let u of marks)if(u<x){
        G.add(u);
        if(u>=c)for(let k=1;k<=n;k++)G.add(u+k*(x-c));
    }
    let beta;
    if(!l){
        stats.lowPay++;
        let g=a[q[x][r]];
        beta=fee(g,r-h[g]);
    }else if(tip(x)){
        stats.tipPay++;
        beta=fee(a[x],h[c]-h[a[x]]+n);
    }else{
        stats.ordPay++;
        beta=fee(c,h[x]-h[c]);
    }
    const d=cut(b,c,beta,n);
    assert(B.compare(d,b)<0);
    return [y,d,G];
}
function initial(n){
    const s=Y.expand(seed,n).result;
    assert.deepEqual(s,[1n,3n,...Array(n+1).fill(8n)]);
    const b=B.FS(T,n+2);
    return [s,b,new Set([0])];
}
function run(){
    const U=point('U');
    const path=walkTo(U,T);
    assert.deepEqual(path.reduce((u,n)=>B.FS(u,n),U),T);
    console.log('U -> '+B.show(T),path);
    assert.equal(Y.checkStandard(seed).status,'standard');
    const seen=new Set(),depth=+(process.env.DEPTH||6),count=+(process.env.COUNT||3);
    const cap=+(process.env.MAX_COLS||24);
    function visit(s,b,G,left){
        const h=s.join()+'/'+B.show(b)+'/'+[...G].join()+'/'+left;
        if(seen.has(h))return;
        seen.add(h);
        const info=check(s,b,G);
        if(left===0||!s.length)return;
        for(let n=0;n<=(info.root?count:0);n++){
            if(info.root&&s.length-1+n*(s.length-1-info.root.column)>cap)break;
            visit(...act(s,b,G,n,info),left-1);
        }
    }
    for(let n=0;n<=count;n++)visit(...initial(n),depth);
    console.log(stats);
}
if(require.main===module)run();
module.exports={act,check,initial,stats,seed,T};
