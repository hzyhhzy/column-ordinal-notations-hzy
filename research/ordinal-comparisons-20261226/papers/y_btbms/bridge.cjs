'use strict';
// Run with Node.js 24.x.  Reads the two upstream checkers, writes no data.
// All point indices and Entry.value fields in memory are ZERO based.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Y = require('../../tmp/refs/1Y-Well-Ordering-Lean/y1/engine.js');
const B = require('../../tmp/refs/TBMS-1Y-Lean/tbms-y/lib/btbm-reference.cjs');
function importNER(){
    const text=f=>fs.readFileSync(path.join(__dirname,'../../tmp/refs/ne-rewritten/src',f),'utf8');
    const u=text('utils.ts'),s=text('notations/Y/Y.ts');
    const source=u.slice(u.indexOf('function deepcopy<'),u.indexOf('export function index_of_first<'))
        +s.slice(s.indexOf('type Expr ='),s.indexOf('const data:'))+'\nFS_Y;';
    return require('node:vm').runInNewContext(require('node:module').stripTypeScriptTypes(source));
}
const nerY=process.env.CHECK_NER?importNER():null;
const E = -2, W = -1, STAR = Infinity;  // empty, (owner), (owner,owner)
const rankCmp = (u,v) => u<v ? -1 : u>v ? 1 : 0;
function cmp(u,v) {
    for(let i=0;i<u.length && i<v.length;i++){
        const c=rankCmp(u[i],v[i]); if(c)return c;
    }
    return rankCmp(u.length,v.length);
}
function append(u,a) {
    let j=u.length; while(j && u[j-1]<a)j--;
    return u.slice(0,j).concat(a);
}
function entry(value,height=[]) {return {value,height}}
// The leaf test uses the standard J(owner, omega*m+k) between w and d_0.
// The packing base is larger than every finite coefficient in this test.
const BASE=2**20;
function smallJ(m,k) {
    assert(m>=0 && k>=0 && k<BASE && (m||k));
    return -1/(m*BASE+k);
}
function encode(owner,parent,a) {
    if(a===E)return entry(parent);
    if(W<a && a<0){
        const z=Math.round(-1/a),m=Math.floor(z/BASE),k=z%BASE;
        assert.equal(smallJ(m,k),a);
        const h=[];
        for(let i=0;i<m;i++)h.push([entry(owner)],[entry(owner+1+2*i)]);
        for(let i=0;i<k;i++)h.push([entry(owner)]);
        return entry(parent,h);
    }
    const inside=[entry(owner)];
    if(a!==W)inside.push(entry(a===STAR?owner:a));
    return entry(parent,[inside]);
}
function decode(j,{value:p,height:h}) {
    assert(0<=p && p<j);
    if(!h.length)return [p,E];
    if(h.length>=2){
        assert(h.every(c=>c.length===1 && !c[0].height.length));
        let m=0;
        while(2*m+1<h.length && h[2*m+1][0].value===j+1+2*m){
            assert.equal(h[2*m][0].value,j);m++;
        }
        for(let i=2*m;i<h.length;i++)assert.equal(h[i][0].value,j);
        return [p,smallJ(m,h.length-2*m)];
    }
    assert(h.length===1 && h[0].length>=1 && h[0].length<=2);
    assert(h[0][0].value===j && h[0].every(e=>e.height.length===0));
    if(h[0].length===1)return [p,W];
    const q=h[0][1].value;assert(0<=q && q<=j);
    return [p,q===j?STAR:q];
}
// Each entry stores its cumulative ordinal boundary.  Adjacency below
// is stronger than reachability at that same boundary (strict >).
function read(b) {
    const A=b.map((col,x)=>{
        let v=[];
        return col.map(t=>{const [p,a]=decode(x,t);v=append(v,a);return {p,a,v}});
    });
    for(let j=0;j<A.length;j++){
        if(!j){assert.equal(A[j].length,0);continue}
        assert(A[j].length && A[j][0].p===j-1);
        if(A[j][0].a===E){
            assert(A[j].length>=3);
            assert(A[j].slice(0,3).every(z=>z.a===E&&z.p===j-1));
        }
        for(let i=1;i<A[j].length;i++){
            const {p,v}=A[j][i-1],y=A[j][i].p;
            assert(route(A,p,y,v,true),'adjacency');
        }
    }
    return A;
}
function route(A,x,c,price,strict=false) {
    while(x>c) {
        const h=A[x].find(z=>cmp(z.v,price)>=(strict?1:0));
        if(!h)return false;
        x=h.p;
    }
    return x===c;
}
// Return a strictly smaller generated B term. A native step of multiplicity
// one and truncation may be repeated before the actual multiplicity n.
const stats = {covers:0,cuts:0,inner:0,trims:0,nativeRewrites:0,steps:0,maxCols:0,ner:0};
function cut(b,c,beta,n,trace=false) {
    const x=b.length-1;
    assert(0<=c && c<x && n>0);
    for(let pass=0;pass<=x;pass++) {
        const A=read(b), z=A[x];assert(route(A,x,c,beta));
        const i=z.findIndex(t=>cmp(t.v,beta)>=0);
        const {p:y,a}=z[i], r=i?z[i-1].v:[];
        assert(y>=c && route(A,y,c,beta));
        const w=beta[0], end=beta.at(-1);
        let suffix;
        if(end!==E){
            // A limit threshold may be preceded by several complete stars.
            const d=end===STAR?x-1:end-1;assert(a>d && d>=W);
            assert.equal(r.filter(v=>v===STAR).length,beta.length-1);
            suffix=[d,d];
        } else {
            // beta=[w]+r with r>=1. Write precisely beta-1.
            const delta=beta.slice(0,-1);
            assert(cmp(r,delta)<=0);
            if(w===STAR)assert.deepEqual(r,delta.slice(0,r.length));
            suffix=r[0]===w?delta.slice(r.length):delta;
            assert(suffix.every(v=>v<a));
        }
        const shell=b[x].slice(0,i).concat(suffix.concat(E).map(h=>encode(x,y,h)));
        const ready=b.slice(0,x).concat([shell]);
        read(ready);
        assert(B.compare(ready,b)<=0);
        if(trace)console.log('  ',B.show(b),'→',B.show(ready),'FS',y===c?n:1);
        if(process.env.CHECK_NATIVE) {
            const history=walkTo(b,ready);
            stats.nativeRewrites++;stats.steps+=history.length;
        }
        const next=B.expand(ready,y===c?n:1);
        assert(B.compare(next,b)<0);read(next);
        if(y===c){stats.cuts++;return next}
        stats.inner++;
        b=next.slice(0,x+1);
    }
    throw Error('non-decreasing donor address');
}
function ys(a) {return Array.from(a,BigInt)}
function requests(seq,mode='static') {
    const {layers,root}=Y.build(seq);
    assert(layers.length<=2);
    const [D,M]=layers,req=[];
    if(!D)return {req,root};
    const marked=typeof mode==='object';
    const color=[];
    if(marked)for(let j=0;j<seq.length;j++) {
        const h=D.heights[j];
        let root=-1;
        for(let r=h;r>=0;r--){
            let q=j;
            if(r<h)while(D.parents[r][q]!==-1)q=D.parents[r][q];
            if(mode.marks.has(q)){root=q;break}
        }
        assert(root>=0);
        color[j]=root;
    }
    if((mode==='H' || marked) && M)for(let j=0;j<seq.length;j++){
        if(M.heights[j]===0)continue;
        const p=M.parents[0][j];
        assert(M.heights[j]===1 && M.heights[p]===0);
        if(marked) {
            assert.equal(color[j],p);
            assert(D.heights[j]-D.heights[p]<=mode.K);
        } else assert(D.heights[j]===D.heights[p]+1);
        let q=j;
        while(D.parents[D.heights[p]][q]!==-1)q=D.parents[D.heights[p]][q];
        assert.equal(q,p);
    }
    function key(i,j,r) {
        if(marked && i===1)return [M.parents[0][j],...Array(mode.K).fill(E)];
        if(i===1)return mode==='H'?[M.parents[0][j],E]:[STAR,...Array(r).fill(E)];
        let q=j;
        while(D.parents[r][q]!==-1)q=D.parents[r][q];
        assert.equal(D.heights[q],r);
        if(marked)return [color[q],...Array(r-D.heights[color[q]]).fill(E)];
        return [q];
    }
    for(let i=0;i<layers.length;i++){
        const L=layers[i];
        for(let j=0;j<seq.length;j++)for(let r=0;r<L.heights[j];r++){
            const price=key(i,j,r);
            for(let p=L.parents[r][j];p!==-1;p=L.parents[r][p])req.push({i,j,p,r,price});
        }
    }
    const beta=root?key(root.layer,seq.length-1,root.row):null;
    return {req,root,beta};
}
function cover(seq,b,mode) {
    const A=read(b); assert.equal(seq.length,b.length);
    const R=requests(seq,mode);stats.covers++;stats.maxCols=Math.max(stats.maxCols,b.length);
    for(const {j,p,price} of R.req)if(!route(A,j,p,price))
        throw Error('uncovered '+seq.join(',')+' @'+j+'->'+p+' ['+price+'] '+B.show(b));
    return R;
}
function step(seq,b,mode,n,trace=false) {
    const {root,beta}=cover(seq,b,mode);
    const seq1=Y.expand(seq,n).result;
    if (nerY && seq1.length && seq.concat(seq1).every(t=>t<=BigInt(Number.MAX_SAFE_INTEGER))) {
        assert.equal(nerY(seq.map(Number),n).join(','),seq1.join(','),'NER '+seq.join(',')+' ['+n+']');
        stats.ner++;
    }
    if(!n || !root)stats.trims++;
    const b1=n&&root?cut(b,root.column,beta,n,trace):b.slice(0,-1);
    let newMode=mode;
    if(typeof mode==='object') {
        const x=seq.length-1, marks=new Set();
        for(const t of mode.marks){
            if(t>=x)continue;
            marks.add(t);
            if(root && t>=root.column)for(let k=1;k<=n;k++)marks.add(t+k*(x-root.column));
        }
        newMode={...mode,marks};
    }
    cover(seq1,b1,newMode);
    return [seq1,b1,newMode];
}
function walkTo(b,t,maxSteps=3000,maxN=40) {
    const script=[];
    while(b===Infinity || B.compare(b,t)!==0){
        assert(b===Infinity || B.compare(b,t)>0);
        assert(script.length<maxSteps,'script exceeded '+maxSteps);
        let i=0;
        for(;;i++){
            assert(i<=maxN,'index exceeded '+maxN);
            const child=B.expand(b,i);
            if(B.compare(child,t)>=0){b=child;script.push(i);break}
        }
    }
    return script;
}
const roots={
    F:'(0)(1^(2,2)(3))',
    V:'(0)(1^(2,2),1^(2))',
    V1:'(0)(1^(2,2),1)',
    U:'(0)(1^(2,2))',
    H2:'(0)(1^(2,1),1,1)',
    Hw:'(0)(1^(2,1),1^(2))',
    H1:'(0)(1^(2,1),1)',
    H0:'(0)(1^(2,1))',
    C:'(0)(1^(2,1),1)(2^(3,1),1)'
};
const point=k=>B.parse(roots[k]);
function witness(a,n){
    if(a==='14')return [Y.expand(ys(a),n).result,n?B.expand(B.expand(point('V'),n),n):[[]],'static'];
    if(a==='139')return [Y.expand(ys(a),n).result,B.expand(point('V1'),n+1),'static'];
    if(a==='137')return [Y.expand(ys(a),n).result,B.expand(point('H2'),2*n+1),'H'];
    if(a==='138')return [Y.expand(ys(a),n).result,B.expand(B.expand(point('Hw'),n+2),n+1),{K:n+1,marks:new Set([0])}];
    if(a==='135')return [ys(a),point('C'),'H'];
    if(a==='1343')return [ys(a),B.expand(point('H2'),3),'H'];
    throw Error('unsupported seed '+a);
}
function nativeCheck(){
    const ref=f=>fs.readFileSync(path.join(__dirname,'../../tmp/refs',f),'utf8').replaceAll('\r','');
    const snip=s=>s.slice(s.indexOf('export function is_infinity'),s.indexOf('type DisplayType'));
    const b=snip(ref('TBMS-1Y-Lean/tbms-y/reference/BTBM.ts'));
    assert(b.length>7000);
    assert.equal(b,snip(ref('ne-rewritten/src/notations/BM-like/BTBM.ts')));
    console.log('NER native FS source matched.');
    for(const [k,v] of Object.entries(roots)){
        const start=k==='F'?Infinity:point('F');
        const p=k==='F'?[3,2,1,1]:walkTo(start,point(k));
        const t=p.reduce((b,i)=>B.expand(b,i),start);
        assert.equal(B.compare(t,point(k)),0);
        console.log(k,v,(k==='F'?'Limit':'F')+p.map(j=>'['+j+']').join(''));
    }
    for(const seq of ['1343','135','136','137','138','139','14']){
        assert.equal(Y.checkStandard(ys(seq)).status,'standard');
    }
    for(const [x,y] of [['H0','H1'],['H1','C'],['C','H2'],['H2','Hw'],['Hw','U'],['U','V1'],['V1','V'],['V','F']])
        assert(B.compare(point(x),point(y))<0);
}
function tests(){
    nativeCheck();
    const maxLen=Number(process.env.MAX_COLS||22);
    const depth=Number(process.env.DEPTH||5);
    const count=Number(process.env.COUNT||3);
    for(const seed of ['14','139','138','137','135','1343']) {
        const seen=new Set();
        function visit(s,b,m,d) {
            const {root}=cover(s,b,m);
            if(d===0 || s.length===0)return;
            const id=s.join(',')+'|'+B.show(b)+'|'+d+'|'+(m.marks?[...m.marks].join(','):m);if(seen.has(id))return;seen.add(id);
            for(let i=0;i<=(root?count:0);i++) {
                if(root && s.length-1+i*(s.length-1-root.column)>maxLen)break;
                const [t,c,k]=step(s,b,m,i);
                visit(t,c,k,d-1);
            }
        }
        for(let n=0;n<=('14 139 138 137'.split(' ').includes(seed)?count:0);n++)
            visit(...witness(seed,n),depth);
        console.log('seed',seed,'distinct internal states',seen.size);
    }
    console.log(stats);
}
module.exports={Y,B,ys,E,W,STAR,cmp,append,encode,read,route,cut,requests,cover,step,walkTo,point,witness,tests,smallJ};
if(require.main===module)tests();
