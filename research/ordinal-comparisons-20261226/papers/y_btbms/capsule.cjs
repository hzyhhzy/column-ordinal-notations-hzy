'use strict';
// Node 24.  Endpoints, native one-step formulae, and checks on small trees.
// Uses the actual upstream 1-Y and BTBM engines loaded by bridge.cjs.
const assert = require('node:assert/strict');
// The upstream TypeScript engine builds objects in a distinct vm context.
const same = new (require('node:assert').Assert)({skipPrototype:true});
const {Y,B,ys,point,walkTo} = require('./bridge.cjs');
const a = [1,3,4,2,5,8,10];
const A = '(0)(1^(2,1))';
const makeY = (...xs)=>ys(a.concat(xs));
const makeB = s=>B.parse(A+s);
const F = (y,n)=>Y.expand(y,n).result;
const G = (b,n)=>B.expand(b,n);
const cases = [
    [makeY(),makeB('')],
    [makeY(2),makeB('(1)')],
    [makeY(3),makeB('(1)(3^(4,3))(3)')],
    [makeY(4),makeB('(1,1)')],
    [makeY(4,8),makeB('(1,1)(3,3,3)')],
    [makeY(4,9),makeB('(1,1)(3^(4))')]
];
const MAX=Number(process.env.COUNT||3), DEPTH=Number(process.env.DEPTH||7);
const MAX_COLS=Number(process.env.MAX_COLS||30);
const stats = {paired:0, yLocal:0, bLocal:0, guarded:0};
function dots(y,begin=3) {
    const {layers}=Y.build(y);
    assert(layers.length<=2);
    return y.map((_,j)=>[0,1].map(k=>{
        const L=layers[k]; if(!L)return [];
        return Array.from({length:L.heights[j]},(_,r)=>L.parents[r][j]);
    })).slice(begin);
}
function readY(y){
    const d=dots(y), out=[], ord=new Map();
    for(let i=0;i<d.length;){
        const q=i+3;
        ord.set(q,out.length);
        const [D,M]=d[i];assert.equal(M.length,0);
        const isBlock = i+3<d.length && d[i+1][1].length>0;
        if(isBlock) {
            assert.equal(D.length,1);
            same.deepStrictEqual(d.slice(i+1,i+4),[
                [[q,q],[q]], [[q+1,q],[q]], [[q+2,q],[]]
            ]);
        }
        const parents=D.map(p=>{if(p===0){assert(isBlock);return -1}
                                  assert(ord.has(p));return ord.get(p)});
        out.push({isBlock,parents}); i+=isBlock?4:1;
    }
    return out;
}
const e=value=>({value,height:[]});
function readB(b) {
    const out=[], ord=new Map();
    for(let i=0;i<b.length;){
        ord.set(i,out.length);assert(b[i].every(z=>z.height.length===0));
        const isBlock=i+1<b.length && b[i+1][0]?.height.length>0;
        if(isBlock) {
            assert(b[i].length<=1);
            same.deepStrictEqual(b[i+1],[{value:i,height:[[e(i+1),e(i)]]}]);
        }
        const parents=b[i].map(z=>{assert(ord.has(z.value));return ord.get(z.value)});
        if(!parents.length){assert(isBlock);parents.push(-1)}
        out.push({isBlock,parents});i+=isBlock?2:1;
    }
    return out;
}
const rootBlock = p=>({isBlock:true,parents:[p]});
const col = (p,h)=>({isBlock:false,parents:Array(h).fill(p)});
function paired(y,b,d,seen){
    if(y.length>MAX_COLS)return;
    const key=y.join(',')+'|'+B.show(b)+'|'+d;
    if(seen.has(key))return;seen.add(key);
    const YG=readY(y), BG=readB(b);
    same.deepStrictEqual(YG,BG);
    for(const v of BG)for(let r=0;r<v.parents.length;r++) {
        const p=v.parents[r];
        if(p>=0 && BG[p].isBlock)assert(r<=1);
    }
    stats.paired++;
    if(!d||!YG.length||YG.at(-1).isBlock)return;
    for(let n=0;n<=MAX;n++)paired(F(y,n),G(b,n),d-1,seen);
}
function checkEndpoints(){
    for(const [y,b] of cases){
        assert.equal(Y.checkStandard(y).status,'standard');
        assert.equal(Y.checkStandard(ys('1343')).status,'standard');
        const p=walkTo(point('H1'),b);
        same.deepStrictEqual(p.reduce(G,point('H1')),b);
        console.log(y.join(','),B.show(b),'H1'+p.map(k=>'['+k+']').join(''));
    }
    const seen=new Set();
    for(let n=0;n<=Math.max(MAX,8);n++){
        const [y2,b2]=cases[1].map((x,i)=>i?G(x,n):F(x,n));
        same.deepStrictEqual(y2,Array.from({length:n+1},()=>makeY()).flat());
        same.deepStrictEqual(readB(b2),Array.from({length:n+1},()=>rootBlock(-1)));
        const [y3,b3]=cases[2].map((x,i)=>i?G(x,n):F(x,n));
        same.deepStrictEqual(readY(y3),Array.from({length:n+1},()=>rootBlock(-1)));
        same.deepStrictEqual(readB(b3),[rootBlock(-1),...Array.from({length:n+1},()=>rootBlock(0))]);
        const [y4,b4]=cases[3].map((x,i)=>i?G(x,n):F(x,n));
        const chain=Array.from({length:n+1},(_,i)=>rootBlock(i-1));
        same.deepStrictEqual(readY(y4),chain);
        same.deepStrictEqual(readB(b4),chain);
        const [y9,b9]=cases[5].map((x,i)=>i?G(x,n):F(x,n));
        const head=[rootBlock(-1),col(0,2)];
        same.deepStrictEqual(readY(y9),head.concat(Array.from({length:n},(_,i)=>col(i+1,i+3))));
        same.deepStrictEqual(readB(b9),head.concat(col(1,n+1)));
        same.deepStrictEqual(readB(G(G(cases[5][1],n+2),n)),
            head.concat(Array.from({length:n},(_,i)=>col(i+1,n+2))));
    }
    for(const i of [3,4])paired(...cases[i],DEPTH,seen);
}
function checkYLocal(){
    const k=7, seen=new Set();
    // Two placements of the same pointed block after the prefix a.
    function visit(y,z,d){
        if(y.length>MAX_COLS)return;
        const key=y.join(',')+'|'+z.join(',')+'|'+d;
        if(seen.has(key))return;
        seen.add(key);stats.yLocal++;
        function local(t,p){
            return dots(t,k).map(([D,M])=>{
                if(D[0]===p){same.deepStrictEqual([D,M],[[p],[]]);return null}
                assert(D.length>0 && D.concat(M).every(r=>r>=k));
                return [D,M];
            });
        }
        const yl=local(y,0);
        same.deepStrictEqual(yl,local(z,3));
        if(!d||!yl.length)return;
        for(let i=0;i<=(yl.at(-1)?MAX:0);i++) visit(F(y,i),F(z,i),d-1);
    }
    visit(F(cases[2][0],1),F(cases[3][0],1),DEPTH);
}
function attach(Q,W,p=0){
    const shift = t=>t.map(c=>c.map(z=>({value:z.value+Q.length,height:shift(z.height)})));
    return Q.concat(shift(W).map(c=>c.length?c:[e(p)]));
}
function checkBLocal(){
    const Q=point('H0'), seen=new Set();
    function visit(w,d){
        const s=B.show(w),key=s+'|'+d;
        if(w.length>MAX_COLS||s.length>180||seen.has(key))return;
        seen.add(key);stats.bLocal++;
        if(!d||!w.length)return;
        for(let i=0;i<=(w.at(-1).length?MAX:0);i++){
            const w1=G(w,i);
            same.deepStrictEqual(G(attach(Q,w),i),attach(Q,w1));
            visit(w1,d-1);
        }
    }
    visit(point('H0'),DEPTH);
}
function guarded(b){
    return b.length>1 && !b[0].length && b.slice(1).every(c=>
        c.length>1 || c.length===1&&(c[0].value>0||c[0].height.length>0));
}
function checkGuard(){
    const seen=new Set();
    function visit(b,d){
        const s=B.show(b),key=s+'|'+d;
        if(!d||s.length>150||b.length>MAX_COLS||seen.has(key))return;
        seen.add(key);assert(guarded(b));stats.guarded++;
        if(B.show([b.at(-1)])==='(1,1)'){
            const q=b.slice(0,-1);
            same.deepStrictEqual(G(b,0),q);
            for(let n=0;n<MAX;n++)same.deepStrictEqual(G(b,n+1),attach(q,G(b,n)));
        } else for(let i=1;i<=MAX;i++){
            const child=G(b,i);assert(guarded(child));visit(child,d-1);
        }
    }
    for(const x of [0,3,4,5])visit(cases[x][1],DEPTH);
    for(const p of ['H1','H2','U','V','F'])visit(point(p),DEPTH);
}
if(require.main===module){
    checkEndpoints();checkYLocal();checkBLocal();checkGuard();console.log(stats);
}
module.exports={F,G,A,makeY,makeB,cases,attach,readY,readB,rootBlock,col};
