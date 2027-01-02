'use strict';
// Node 24, upstream Y and NER engine. No network and no generated files.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {Y,B,ys,point,walkTo}=require('./bridge.cjs');
const {A,F,G,makeY,makeB,attach}=require('./capsule.cjs');
const short = (...xs)=>ys([1,2,5,8,10,...xs]);
const long = (...xs)=>makeY(...xs);
const R=makeB('(1,1)');
const e=value=>({value,height:[]});
function J(i,u) {
    const Q=Array.from({length:i+1},()=>[]);
    return attach(Q,u,i).slice(i+1);
}
function Z(u){return R.concat([[{value:2,height:J(3,u)}]])}
function T(d){return short(4,9).concat(d.map(v=>13n+v))}
function restore(s){return [1n,3n,4n,...s.slice(1)]}
function shape(s){
    const {layers}=Y.build(s);
    return s.map((_,i)=>[0,1].map(k=>{
        const l=layers[k];
        return l?Array.from({length:l.heights[i]},(_,r)=>l.parents[r][i]):[];
    }));
}
function checkPrefix(t){
    const a=shape(t), b=shape(restore(t));
    same.deepStrictEqual(a.map((d,i)=>d.map(v=>v.map(j=>j===0?0:j+2))),[b[0],...b.slice(3)]);
    // Short prefixes are relative protected words, only restored Y is global.
    assert.equal(Y.checkStandard(restore(t)).status,'standard',restore(t).join(','));
}
const X=makeB('(1,1)(3^(4,1))');
const B17=makeB('(1,1)(3^(4,3))');
const B18=makeB('(1,1,1)');
const L=short();
const samples=[
 [T([1n]),Z([[],[]])], [T(L),Z(point('H0'))], [short(4,9,14,16),X]
];
function endpoints(){
    for(const [t,v] of samples){
        checkPrefix(t);
        const p=walkTo(point('H1'),v);
        same.deepStrictEqual(p.reduce(G,point('H1')),v);
        console.log(restore(t).join(','),B.show(v),'H1'+p.map(j=>'['+j+']').join(''));
    }
    checkPrefix(short(4,9,14,17));checkPrefix(short(4,9,14,17,9));
    checkPrefix(short(4,9,14,18));
}
function recurrence(count=10) {
    const z=short(4,9,14,16);let K=[1n], b=[], d=[1n];
    for(let i=0;i<=count;i++){
        const l=F(L,i);
        same.deepStrictEqual(l,[1n,2n,5n,...K.map(v=>7n+v)]);
        assert(l.length>K.length);same.deepStrictEqual(l.slice(0,K.length),K);
        K=l;
        const y=T(d), c=Z(b);
        same.deepStrictEqual(F(z,i),y);
        same.deepStrictEqual(F(restore(z),i),restore(y));
        same.deepStrictEqual(G(X,i),c);
        assert(c.slice(1).every(x=>x.length>1||x.length===1&&(x[0].value>0||x[0].height.length>0)));
        d=y;b=c;
    }
    console.log('Endpoint formulae verified through n =',count);
}
function nested(max=3,depth=5){
    let count=0;
    const seen=new Set();
    function go(t,d){
        const k=B.show(t)+'|'+d;
        if(seen.has(k)||k.length>130||!t.length||!d)return;
        seen.add(k);
        for(let n=0;n<=max;n++){
            const q=G(t,n);
            if(t.at(-1).length){
                same.deepStrictEqual(G(Z(t),n),Z(q));
            } else {
                const z=Z(t.slice(0,-1)), last=z.at(-1)[0];
                const expected=R.concat([Array(n+1).fill(last)]);
                same.deepStrictEqual(G(Z(t),n),expected);
            }
            count++;go(q,d-1);
        }
    }
    for(const t of [point('H0'),point('H1'),X,G(X,1),G(X,2),B17,B18])go(t,depth);
    console.log('Embedding and special cases',count);
}
if(require.main===module){endpoints();recurrence();nested()}
module.exports={X,B17,B18,R,J,Z,T,short,restore,shape,checkPrefix,recurrence};

function manyGroups(count=6,childCount=5){
    const Ylim=short(4,9,14,16,5), Blim=makeB('(1,1)(3^(4,1))(3)');
    checkPrefix(Ylim);
    const path=walkTo(point('H1'),Blim);
    same.deepStrictEqual(path.reduce(G,point('H1')),Blim);
    let y=L, b=point('H0');
    for(let i=1;i<=count;i++){
        const a=y.concat([4n,9n]), c=b.concat([[e(0),e(0)]]);
        y=a.concat([14n,16n]);
        b=c.concat([[{value:c.length-1,height:[[e(c.length),e(0)]]}]]);
        same.deepStrictEqual(F(Ylim,i-1),y);
        same.deepStrictEqual(F(restore(Ylim),i-1),restore(y));
        same.deepStrictEqual(G(Blim,i-1),b);
        let d=[1n], u=[];
        for(let n=0;n<=childCount;n++){
            d=a.concat(d.map(v=>13n+v));
            u=c.concat([[{value:c.length-1,height:J(c.length,u)}]]);
            same.deepStrictEqual(F(y,n),d);
            same.deepStrictEqual(F(restore(y),n),restore(d));
            same.deepStrictEqual(G(b,n),u);
        }
    }
    console.log(restore(Ylim).join(','),B.show(Blim),'H1'+path.map(j=>'['+j+']').join(''));
    console.log('Sealed groups through',count,'and n =',childCount);
}
if(require.main===module)manyGroups();
