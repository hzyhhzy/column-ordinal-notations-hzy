'use strict';
// Local Y comparison for the zero-row entrances into second tips. See arms.md.
// Node 24, use CHECK_NATIVE=1 to replay the preparatory descents too.
const {B,Y,E,W,cmp,read,route,walkTo,point,encode}=require('../y_btbms/bridge.cjs');
const assert = require('node:assert/strict');
const T=B.parse('(0)(1^(2,1),1^(2,1),1)');
const seed=[1n,3n,8n,9n,2n,5n,13n,21n];
const stats={visits:0,checks:0,ord:0,tip:0,low:0,inner:0,native:0,steps:0,maxOwner:0,maxLen:0,maxTipGap:0,maxK:0,lowIntoTip:0,shortcuts:0};
// Any nonempty descending boundary ending with E and beginning at d(g).
function cut(B0,c,beta,n){
    const x=B0.length-1;
    assert(beta.at(-1)===E && beta[0]>=0 && n>0 && c<x);
    const delta=beta.slice(0,-1);
    for(let pass=0;pass<=x;pass++){
        const A=read(B0),z=A[x];
        assert(route(A,x,c,beta));
        const i=z.findIndex(t=>cmp(t.v,beta)>=0), {p:y,a}=z[i];
        const r=i?z[i-1].v:[];
        assert(cmp(r,delta)<=0);
        let j=0;while(j<r.length && r[j]===delta[j])j++;
        const suffix=delta.slice(j);
        assert(suffix.every(v=>v<a));
        const col=B0[x].slice(0,i).concat(suffix.concat(E).map(v=>encode(x,y,v)));
        const ready=B0.slice(0,x).concat([col]);
        assert.deepEqual(read(ready)[x].at(-1).v,beta);
        assert(B.compare(ready,B0)<=0);
        if(process.env.CHECK_NATIVE){
            const path=walkTo(B0,ready);
            assert.equal(B.compare(path.reduce((u,k)=>B.FS(u,k),B0),ready),0);
            stats.native++;stats.steps+=path.length;
        }
        const next=B.expand(ready,y===c?n:1);
        assert(B.compare(next,B0)<0);
        read(next);
        if(y===c)return next;
        stats.inner++;
        B0=next.slice(0,x+1);
    }
    throw Error('cut did not finish');
}
function local(s){
    const {layers:[D,M,...more],root}=Y.build(s);
    assert(!more.length && s[3]===9n);
    assert(s.length>=4);
    const h=[0,...D.heights.slice(4)], L=h.length;
    const addr=i=>{assert(i===0 || i>=4);return i===0?0:i-3};
    const d=[[]], m=[-1];
    for(let i=1;i<L;i++){
        d[i]=D.parents.slice(0,h[i]).map(a=>addr(a[i+3]));
        assert(M.heights[i+3]<=1);
        m[i]=M.heights[i+3] ? addr(M.parents[0][i+3]) : -1;
        if(d[i].includes(0)){assert.deepEqual(d[i],[0]);assert.equal(m[i],-1)}
        assert(m[i]!==0 && h[i]>=1);
    }
    const x=L-1;
    return {d,h,m,x,ctrl:!x || (h[x]===1&&d[x][0]===0)?null:
        {c:addr(root.column),l:root.layer,r:root.row}};
}
function fees({h,d,m,x,ctrl}){
    const tip=i=>m[i]>=0 && m[m[i]]>=0;
    const q=[],a=[],owners=[],key=[],base=[];
    const needed=[];
    for(let v=0;v<=x;v++){
        base[v]=new Set();
        for(let j=v;j>0;j=d[j][0])base[v].add(d[j][0]);
        q[v]=[];
        for(let r=0;r<h[v];r++){
            let i=d[v][r];assert(i>=0 && i<v);
            if(r>0)assert(!tip(i));
            while(h[i]>r)i=d[i][r];
            assert.equal(h[i],r);q[v].push(i);
        }
        q[v].push(v);
        a[v]=q[v].findLast(u=>m[u]<0);
        if(m[v]>=0){
            const p=m[v],g=tip(v)?m[p]:p;
            assert(!tip(p) && m[g]<0 && g>0 && h[g]>=1);
            assert.equal(a[v],g);assert.equal(q[v][h[p]],p);
            if(tip(v)){
                stats.maxTipGap=Math.max(stats.maxTipGap,v-p);
                assert.equal(h[v],h[p]+1);assert(d[v].every(u=>u===p));
                for(let i=p+1;i<v;i++)
                    assert(m[i]===p || [...base[i]].some(t=>m[t]===p));
            }
            needed.push([v,p,[g,g]]);
        }
        owners[v]=q[v].slice(0,-1).filter(u=>m[u]>=0&&!tip(u)&&[...base[v]].some(t=>m[t]===u));
        stats.maxOwner=Math.max(stats.maxOwner,owners[v].length);
        key[v]=[];
        for(let r=0;r<h[v];r++){
            const g=a[q[v][r]],o=owners[v].filter(p=>m[p]===g && h[p]<=r);
            const low=o.at(-1)??g;
            const u=[g,...Array(o.length).fill(W),...Array(1+r-h[low]).fill(E)];
            if(r)assert(cmp(key[v][r-1],u)<0);
            stats.maxK=Math.max(stats.maxK,o.length);
            key[v].push(u);needed.push([v,d[v][r],u]);
        }
    }
    let beta=null;
    if(ctrl){
        if(!ctrl.l)beta=key[x][ctrl.r];
        else {
            let g=a[x];
            beta=[g,...Array(1+owners[x].length).fill(W),E];
            for(let u of key[x])assert(cmp(u,beta)<0);
            assert(cmp(beta,[g,g])<0);
        }
    }
    return {needed,beta,tip,owners,key,a,q};
}
function cover(s,b){
    const loc=local(s),C=fees(loc),A=read(b);
    stats.visits++;stats.maxLen=Math.max(stats.maxLen,s.length);
    assert.equal(A.length,loc.h.length);
    for(let [v,p,u] of C.needed){
        assert(route(A,v,p,u),'coverage: '+s.join(',')+' @'+v+'->'+p+' '+u.join('.')+' '+B.show(b));
        stats.checks++;
    }
    return {...loc,...C};
}
function step(s,b,n,C){
    const {ctrl,beta,x,tip}=C;
    assert(x>0);
    if(!ctrl || n===0)return [s.slice(0,-1),b.slice(0,-1)];
    if(!ctrl.l){stats.low++;if(tip(ctrl.c))stats.lowIntoTip++}
    else if(tip(x))stats.tip++;
    else stats.ord++;
    return [Y.expand(s,n).result,cut(b,ctrl.c,beta,n)];
}
function run(){
    const U=point('U'),path=walkTo(U,T);
    assert.equal(B.compare(path.reduce((u,k)=>B.FS(u,k),U),T),0);
    console.log(B.show(T),path.join(''));
    assert.equal(Y.checkStandard(seed).status,'standard');
    const seen=new Set(), depth=+(process.env.DEPTH||5),limit=+(process.env.MAX_COLS||24),K=+(process.env.COUNT||3);
    function visit(s,b,d){
        const C=cover(s,b);
        if(!d||!C.x)return;
        const id=s.join(',')+'|'+B.show(b)+'|'+d;
        if(seen.has(id))return;seen.add(id);
        for(let n=0;n<=(C.ctrl?K:0);n++){
            if(n&&s.length-1+n*(C.x-C.ctrl.c)>limit)break;
            visit(...step(s,b,n,C),d-1);
        }
        // Pay row zero at an earlier tip even if the current last column
        // first needs several single decrements. Check the real prefix steps.
        if(d>=2 && C.ctrl && C.ctrl.c>0 && s.at(-1)<2000n){
            let v=C.d[C.x][0];
            while(v>0 && !C.tip(v))v=C.d[v][0];
            if(!v || C.ctrl.l===0&&C.ctrl.r===0&&v===C.ctrl.c)return;
            let target=s[v+3]+1n,t=s;
            while(t.at(-1)>target){
                const a=Y.expand(t,1).result.slice(0,t.length);
                assert.equal(a.length,t.length);
                assert.equal(a.at(-1)+1n,t.at(-1));
                t=a;
            }
            assert.equal(t.at(-1),target);
            const R=cover(t,b);
            assert.equal(R.ctrl.c,v);assert.equal(R.ctrl.r,0);assert.equal(R.ctrl.l,0);
            stats.shortcuts++;
            if(s.length-1+(C.x-v)<=limit) visit(...step(t,b,1,R),d-2);
        }
    }
    for(let i=0;i<=K;i++){
        const s=Y.expand(seed,i).result, b=B.expand(T,s.length-4);
        visit(s,b,depth);
    }
    console.log(stats);
}
module.exports={run,cut,cover,local,fees,step,T,seed,stats};
if(require.main===module)run();
