'use strict';
// This file runs upstream native engines, it does not compare infinite ranks.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {Y,B,ys,point,walkTo}=require('./bridge.cjs');
const {F,G,makeB,attach}=require('./capsule.cjs');
const {J,X,short,restore,shape,checkPrefix}=require('./extended.cjs');
const {y,b}=require('./marked.cjs');
const M=short(4,9,14,17);
const M18=short(4,9,14,18);
const mark='(4,3^(5,1))';
const P=b(mark);
const T=b(mark+'(5,3)');
const U18=b(mark+'(5,3,3)');
const terms=[
    [y([14]),b('(4,3^(5))')],[y([15]),b(mark+'(5)')],
    [y([16]),b(mark+'(5,1)')],[y([17]),b(mark+'(5,1)(6)')],[M,T],[M18,U18]
];
const e=value=>({value,height:[]});
const g=(site,r)=>({value:r,height:[[e(site),e(0)]]});
const stats={terminals:0,ordinary:0,lowers:0,raises:0,applied:0,trimmed:0,fronts:0,selected:0};
function terminal(a){
    const {layers:[D,U],root}=Y.build(a),x=a.length-1;
    return {D,U,root,x,bottom:D.parents[0][x]};
}
function trim(a,k) {
    assert(a.length>=k);stats.trimmed+=a.length-k;
    // This is [0] exactly a.length-k times.
    return a.slice(0,k);
}
// Move along the actual bottom path by taking [1] and stopping after the
// very first new column.  The ordinary case with b=0 moves one link, all
// other cases preserve the bottom direct link.
function align(a,p,cap=3000){
    const start=a.slice(0,-1);
    for(let j=0;j<cap;j++){
        const {D,root,x,bottom}=terminal(a);
        assert(bottom>=p);
        const bare=root.layer===0&&root.row===0;
        if(bare&&bottom===p){
            same.deepStrictEqual(a.slice(0,-1),start);
            stats.terminals++;
            return a;
        }
        if(bare)stats.ordinary++;
        else if(root.layer)stats.raises++;
        else stats.lowers++;
        const q=trim(F(a,1),a.length);
        assert.equal(terminal(q).bottom,bare?D.parents[0][bottom]:bottom);
        a=q;
    }
    throw Error('alignment budget');
}
function upperTips(D,U,r,s,t,z,adjacent){
    const h=D.heights[r];
    assert(h>=2);
    if(adjacent)assert.equal(t,s+1);
    assert.equal(z,t+1);
    assert.equal(U.heights[r],0);
    for(let k of [s,t]){
        assert.equal(U.heights[k],1);
        assert.equal(U.parents[0][k],r);
        assert.equal(D.heights[k],h+1);
        assert.equal(D.parents[0][k],k===s?r:s);
        for(let j=1;j<=h;j++)assert.equal(D.parents[j][k],r);
    }
    assert.equal(D.heights[z],2);assert.equal(U.heights[z],0);
    assert.equal(D.parents[0][z],t);
    let q=z;while(D.heights[q]>1)q=D.parents[1][q];assert.equal(q,1);
}
function project(a,picked,expected,lift){
    const {D,U}=terminal(a);
    const pattern=[[],[g(1,0)]];
    let prev=1,owner=1;
    for(let [r,s,t,z,w,v] of picked){
        assert.equal(D.heights[r],2);assert.equal(U.heights[r],0);
        assert.equal(D.parents[1][r],lift?owner:1);
        let k=D.parents[0][r];while(k>prev)k=D.parents[0][k];
        assert.equal(k,prev);
        upperTips(D,U,r,s,t,z,true);
        upperTips(D,U,r,s,w,v,false);
        const i=pattern.length;
        pattern.push([e(i===2?0:i-1),e(lift&&i>2?i-3:0)],[g(i+1,i)],[e(i+1),g(i+2,i)]);
        prev=w;owner=r;
        stats.selected+=6;
    }
    same.deepStrictEqual(pattern,expected);
}
// W=R s t z S x, x below z. Align x to z and make three copies of
// z S. Trim after the third z and align it to its bare parent t.
// One copy at t yields R s t z S z S  t' z' S' z" S".
// Keep the first s,t,z, the second t',z', and finally z" S".
function unfold(a,r,qty=1){
    const s=r+1,t=s+1,z=t+1;
    const {D,U}=terminal(a);
    upperTips(D,U,r,s,t,z,true);
    let v=align(a,z);
    const L=v.length-1-z;
    v=trim(F(v,2),z+2*L+1);
    v=align(v,t);
    const K=v.length-1-t;
    assert.equal(K,2*L+1);
    v=F(v,qty);
    const w=t+K*qty;
    const next=w+1+L;
    assert.equal(v.length,next+L);
    stats.fronts++;
    return [v,[r,s,t,z,w,w+1],next];
}
function ladder(m,lift=false){
    // There are at least m+1 spare columns on the right.
    let v=F(lift?M18:M,2*m+2);
    let p=5, chosen=[];
    const initial=v.length;
    for(let i=0;i<=m;i++){
        let [u,row,next]=unfold(v,p);
        chosen.push(row);p=next;v=u;
    }
    project(v,chosen,G(lift?U18:T,m),lift);
    if(process.env.VERBOSE)console.log({m,initial,final:v.length,chosen});
}
function releaseB(z,nmax){
    const x=z.length-1;
    const [bare,last]=z[x];
    assert.equal(last.value,2);
    let v=[];
    for(let i=0;i<=nmax;i++){
        v=z.slice(0,x).concat([[bare,{value:2,height:J(x,v)}]]);
        same.deepStrictEqual(v,G(z,i));stats.applied++;
    }
}
function releaseY(a,steps){
    const t=a.length-2;
    const delta=a[t]-1n;
    const prefix=a.slice(0,t);
    let E=[1n];
    for(let i=0;i<=steps;i++){
        E=prefix.concat(E.map(v=>v+delta));
        same.deepStrictEqual(F(a,i),E);stats.applied++;
    }
}
function checks(nmax){
    for(let [a,d] of terms){
        checkPrefix(a);
        const path=walkTo(point('H1'),d,4000,32);
        same.deepStrictEqual(path.reduce(G,point('H1')),d);
        console.log(restore(a).join(','),B.show(d),'H1'+path.map(n=>'['+n+']').join(''));
    }
    for(let m=0;m<=nmax;m++){
        const a=F(y([14]),m);
        const d=G(G(b('(4,3^(5))'),m+2),m);
        const {D,U}=terminal(a);
        assert.equal(a.length,5+4*(m+1));
        assert.equal(d.length,2+2*(m+1));
        for(let i=0;i<=m;i++){
            const r=5+4*i,s=r+1,t=r+2,z=r+3;
            upperTips(D,U,r,s,t,z,true);
            assert.equal(D.heights[r],i+2);
            assert.equal(D.parents[0][r],i?r-3:1);
            for(let j=1;j<i+2;j++)assert.equal(D.parents[j][r],i?r-4:1);
            const k=2+2*i;
            same.deepStrictEqual(d[k],i?[e(k-1),...Array(m+1).fill(e(k-2))]:[e(0),e(0)]);
            same.deepStrictEqual(d[k+1],[g(k+1,k)]);
        }
        const u=F(y([15]),m+1),c=G(b(mark+'(5)'),m);
        same.deepStrictEqual(u,y(Array.from({length:m+1},()=>[14,16]).flat()));
        same.deepStrictEqual(c,X.concat(Array.from({length:m+1},(_,i)=>[e(3),g(4+i,2)])));
        releaseB(c,3);releaseY(u,3);
        const z=F(y([17]),m+1),b0=G(b(mark+'(5,1)(6)'),m);
        same.deepStrictEqual(z,y(Array(m+1).fill(16)));
        same.deepStrictEqual(b0,P.concat(Array(m+1).fill([e(4),e(0)])));
        // A bare t after z^(m+1) is attainable in the first positive
        // child of the next z by erasing all but the first entry.
        const before=trim(F(z,1),z.length);
        assert.equal(terminal(before).bottom,7);
        const after=F(before,1);
        const t=7+z.length-1-7;
        assert.equal(after[t],14n);
        assert.equal(after[t+1],16n);
        same.deepStrictEqual(after.slice(t+1),Array(m+1).fill(16n));
        for(let i=0;i<=m;i++)assert.equal(shape(after)[t+i+1][0][0],t);
    }
}
if(require.main===module){
    checks(Number(process.env.COUNT||6));
    const m=Number(process.env.DEPTH||3);
    for(let i=0;i<=m;i++){ladder(i);ladder(i,true);}
    console.log(stats);
}
module.exports={M,M18,P,T,U18,align,unfold,project,ladder,checks,trim,terminal,stats};
