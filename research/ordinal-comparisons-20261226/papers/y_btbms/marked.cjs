'use strict';
// Node 24. Ranks are not extrapolated from any of these finite tests.
const assert=require('node:assert/strict');
const {Assert}=require('node:assert');
const same=new Assert({skipPrototype:true});
const {Y,B,ys,point,walkTo}=require('./bridge.cjs');
const {F,G,makeB,attach}=require('./capsule.cjs');
const {J,X,short,restore,shape,checkPrefix}=require('./extended.cjs');
const ybase=short(4,9,14,16);
const y=v=>ybase.concat(ys(v)), b=s=>makeB('(1,1)(3^(4,1))'+s);
const ends=[
    [[5],'(3)'], [[5,6],'(3)(5)'], [[5,7],'(3)(5,5)'],
    [[5,8],'(3)(5^(6))'], [[6],'(3,1)'], [[7],'(3,3)'], [[8],'(3,3,3)']
];
const extra=[[[9],'(3^(5))'],[[10],'(4)']];
const exposed=[[[11],'(4,1)'],[[12],'(4,3)'],[[13],'(4,3,3)']];
const depth=Number(process.env.DEPTH||6), count=Number(process.env.COUNT||2), limit=Number(process.env.MAX_COLS||31);
const stats={states:0,ordinary:0,lifts:0,anchor:0,releaseY:0,releaseB:0,incoming:0,high:0};
function endpoints(terms) {
    for(const [a,s] of terms){
        checkPrefix(y(a));
        const p=walkTo(point('H1'),b(s),3000,30);
        same.deepStrictEqual(p.reduce(G,point('H1')),b(s));
        if(process.env.VERBOSE)console.log(restore(y(a)).join(','),B.show(b(s)),'H1'+p.map(n=>'['+n+']').join(''));
    }
}
function starY(a,steps=4){
    const T=shape(a),x=a.length-1;
    const [p,q]=T[x][0];
    assert.equal(q,1);
    const old=a.slice(0,-1);
    let h=old;
    for(let i=0;i<=steps;i++){
        const child=F(a,i);
        same.deepStrictEqual(child,h);
        const delta=a[p]-1n;
        h=old.concat(h.slice(1).map(v=>v+delta));
    }
    stats.anchor++;
}
function starB(d,steps=4){
    const [first,last]=d.at(-1);
    assert.equal(last.value,0);
    const c=d.slice(0,-1);
    let u=c;
    for(let i=0;i<=steps;i++){
        same.deepStrictEqual(G(d,i),u);
        u=attach(c,u,first.value);
    }
}
function releaseY(a,steps=4) {
    const z=a.length-1, r=shape(a)[z-2][0][0];
    assert.equal(a[z-1],2n*a[z-2]-a[r]);
    const delta=a[z-1]-1n;
    let E=[1n];
    for(let i=0;i<=steps;i++) {
        E=a.slice(0,z-1).concat(E.map(v=>delta+v));
        same.deepStrictEqual(F(a,i),E);
        same.deepStrictEqual(F(restore(a),i),restore(E));
    }
    stats.releaseY++;
}
function releaseB(d,steps=4){
    let v=[];
    const x=d.length-1,r=d[x][0].value;
    for(let i=0;i<=steps;i++){
        v=d.slice(0,x).concat([[{value:r,height:J(x,v)}]]);
        same.deepStrictEqual(G(d,i),v);
    }
    stats.releaseB++;
}
function inspect(a,marks,wide){
    const {layers:[D,M],root}=Y.build(a),x=a.length-1;
    assert.equal(D.heights[1],1);
    assert.equal(D.parents[0][1],0);
    for(let [s,r] of marks){
        let t=s+1,z=s+2;
        const h=D.heights[r];
        if(wide)assert(h>=2);else assert.equal(h,2);
        stats.high=Math.max(stats.high,h);
        assert.equal(M.heights[r],0);
        let v=r;
        while(D.heights[v]>1)v=D.parents[1][v];
        assert.equal(v,1,a.join(',')+' ' +[s,r]);
        for(let u of [s,t]){
            assert.equal(M.heights[u],1);
            assert.equal(M.parents[0][u],r);
            assert.equal(D.heights[u],h+1);
            assert.equal(D.parents[0][u],u===s?r:s);
            for(let j=1;j<=h;j++)assert.equal(D.parents[j][u],r);
        }
        assert.equal(D.heights[z],2);assert.equal(M.heights[z],0);
        assert.equal(D.parents[0][z],t);assert.equal(D.parents[1][z],1);
        for(let u=z+1;u<=x;u++){
            if(!wide)assert.notEqual(M.parents[0][u],r);
            if(wide===2){
                let a=u,d=u;
                while(a>s)a=D.parents[0][a];
                while(d>r&&D.heights[d]>h)d=D.parents[h][d];
                if(a===s)assert.notEqual(d,r,a+': '+u+' '+[r,s]+' '+String(arguments[0]));
            }
            for(let j=0;j<D.heights[u];j++){
                const p=D.parents[j][u];
                assert(p<s||p>z||wide===2&&p===s&&j===0);
                if(p===r)stats.incoming++;
            }
        }
    }
    return root;
}
function historyY(a,d,marks,wide) {
    if(!marks.size||a.length>limit)return;
    stats.states++;
    const x=a.length-1,root=inspect(a,marks,wide);
    if(!d||!root)return;
    const r=root.column,L=x-r;
    if(marks.has(x-2)){
        releaseY(a);
        marks=new Map(marks);marks.delete(x-2);
    }else if(r===1){
        if(root.row===1)starY(a);
        return; // further blocks are deliberately folded, not scrambled into the first
    }
    if(!marks.size)return;
    for(let i=0;i<=count;i++){
        const u=F(a,i);if(u.length>limit)break;
        const m=new Map(marks);
        for(const [s,v] of marks)if(r>1&&s>=r)for(let k=1;k<=i;k++)m.set(s+k*L,v>=r?v+k*L:v);
        if(root.layer>0)stats.lifts++;else stats.ordinary++;
        historyY(u,d-1,m,wide);
    }
}
function monitor(wide){
    const terms=wide===2?exposed:wide?extra:ends;
    endpoints(terms);
    for(let [a,s] of terms){
        if(a[0]===13){
            for(let n=0;n<=3;n++)historyY(F(y(a),n),depth,new Map(Array.from({length:n+1},(_,i)=>[6+4*i,5+4*i])),wide);
        }else if(a[0]===10){
            for(let n=0;n<=3;n++)historyY(F(y(a),n),depth,new Map(Array.from({length:n+1},(_,i)=>[6+3*i,5])),wide);
        }else historyY(y(a),depth,new Map([[6,5]]),wide);
    }
    starB(b('(3,1)'));
    for(let d of [X,b('(3,1)'),b('(3,3)'),b('(3,3,3)'),...(wide?[b('(4)')]:[])]){
        for(let i=0;i<=6;i++){
            const t=d===X?X:G(d,i+1);
            if(t.at(-1)[0].height.at(0)?.at(1)?.value===0)releaseB(t);
        }
    }
    console.log(stats);
}
if(require.main===module)monitor(Number(process.env.WIDE||0));
module.exports={y,b,inspect,releaseY,releaseB,starY,starB,monitor};

function sharp(count=10) {
    for(let i=0;i<=count;i++){
        const a=shape(F(y([9]),i)).slice(5);
        const c=G(G(b('(3^(5))'),i+2),i);
        same.deepStrictEqual(c.length,2+2*(i+1));
        same.deepStrictEqual(a.length,4*(i+1));
        for(let j=0;j<=i;j++){
            const z=5+4*j, h=2+j;
            const [r,s,t,u]=a.slice(4*j,4*j+4);
            same.deepStrictEqual(r,[Array(h).fill(j?z-4:1),[]]);
            same.deepStrictEqual(s,[Array(h+1).fill(z),[z]]);
            same.deepStrictEqual(t,[[z+1,...Array(h).fill(z)],[z]]);
            same.deepStrictEqual(u,[[z+2,1],[]]);
            const k=2+2*j;
            same.deepStrictEqual(c[k].map(v=>v.value),Array(j?i+2:2).fill(k-2));
            same.deepStrictEqual(c[k+1],[{value:k,height:[[{value:k+1,height:[]},{value:0,height:[]}]]}]);
        }
        const f=F(y([10]),i),g=G(b('(4)'),i);
        same.deepStrictEqual(f,short(4,...Array.from({length:i+1},()=>[9,14,16]).flat()));
        same.deepStrictEqual(g,b(Array.from({length:i},(_,j)=>'(3^('+(5+j)+',1))').join('')));
    }
    console.log('9 and 10, changing heights and shared roots through',count);
}
if(require.main===module)sharp();
