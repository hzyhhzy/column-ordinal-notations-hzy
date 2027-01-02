'use strict';
// Node 24, uses only the two upstream expansion engines.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {Y,B,point,walkTo}=require('./bridge.cjs');
const {F,G,attach}=require('./capsule.cjs');
const {R,X,B17,shape,restore,short,checkPrefix}=require('./extended.cjs');
const {y}=require('./marked.cjs');
const e=value=>({value,height:[]});
function H(x,k,V){
    const u=Array.from({length:x+k+1},()=>[]);
    return Array.from({length:k},()=>[e(x),e(0)]).concat(attach(u,V,x).slice(u.length));
}
function heightRead(x,h){
    let k=0;
    while(k<h.length&&h[k].length===2&&h[k][0].value===x&&h[k][1].value===0
            &&h[k].every(a=>!a.height.length))k++;
    const move=t=>t.map(c=>c.map(a=>{
        assert(a.value>=x+k+1);
        return {value:a.value-x-k-1,height:move(a.height)};
    }));
    const V=h.slice(k).map(c=>{
        if(c.length===1&&c[0].value===x&&!c[0].height.length)return [];
        return move([c])[0];
    });
    same.deepStrictEqual(h,H(x,k,V));
    return [k,V];
}
const ht=(i,p,k,V)=>({value:p,height:H(i,k,V)});
const bg=k=>R.concat([[ht(3,2,k,[])]]);
const yg=k=>short(4,9,14,...Array(k).fill(16));
const Bfirst=G(B17,1),Yfirst=y([17]);
const stats={endpoints:0,compare:0,heightIn:0,heightOut:0,testsB:0,ordinary:0,testsY:0,yLimit:0,ySucc:0,yRelease:0,yRise:0};
const COUNT=Number(process.env.COUNT||3), DEPTH=Number(process.env.DEPTH||6), MAX=Number(process.env.MAX_COLS||40);
function checkEndpoints(max=9) {
    const path=walkTo(point('H1'),Bfirst);
    same.deepStrictEqual(path.reduce(G,point('H1')),Bfirst);
    console.log(B.show(Bfirst),'H1'+path.map(i=>'['+i+']').join(''));
    checkPrefix(Yfirst);
    same.deepStrictEqual(bg(1),X);
    for(let k=1;k<=max;k++){
        same.deepStrictEqual(bg(k),G(Bfirst,k-1));
        same.deepStrictEqual(yg(k),F(Yfirst,k-1));
        same.deepStrictEqual(restore(yg(k)),F(restore(Yfirst),k-1));
        checkPrefix(yg(k));stats.endpoints++;
    }
}
function compareHeights(){
    const seed=[[],[[]],[[],[]],B.parse('(0)(1)'),B.parse('(0)(1)(2)'),point('H0'),X,Bfirst,B17,point('H1')];
    for(let i=0;i<seed.length;i++)for(let j=0;j<seed.length;j++)for(let k=0;k<=4;k++)for(let l=0;l<=4;l++){
        const x=3+i,y=3+j;
        const a=B.height_compare(B.to_height(H(x,k,seed[i]),x),B.to_height(H(y,l,seed[j]),y));
        assert.equal(Math.sign(a),Math.sign(k-l||B.compare(seed[i],seed[j])));
        stats.compare++;
    }
}
function checkHeights(a,k,V,n){
    const x=a.length-1,p=a[x],last=p.at(-1),prefix=a.slice(0,-1);
    const put=z=>prefix.concat([p.slice(0,-1).concat(z)]);
    if(V.length){
        for(let i=0;i<=n;i++){
            const d=V.at(-1).length?[ht(x,last.value,k,G(V,i))]
                :Array(i+Number(p.length===1)).fill(ht(x,last.value,k,V.slice(0,-1)));
            same.deepStrictEqual(G(a,i),put(d));stats.heightIn++;
        }
    }else if(k){
        let v=[];
        for(let i=0;i<=n;i++){
            v=put([ht(x,last.value,k-1,v)]);
            same.deepStrictEqual(G(a,i),v);stats.heightOut++;
        }
    }
}
function size(a){
    return a.length+a.reduce((n,c)=>n+c.reduce((t,z)=>t+1+size(z.height),0),0);
}
function scanB(a,d,seen){
    if(!d||a.length<=3||size(a)>Math.max(55,MAX*3))return;
    const key=B.show(a)+'|'+d;if(seen.has(key))return;seen.add(key);
    const x=a.length-1,s=a[x].at(-1),[k,V]=heightRead(x,s.height);
    stats.testsB++;
    for(let i=2;i<=x;i++)for(let z of a[i])heightRead(i,z.height);
    if(!k&&!V.length){
        if(!s.value)return; // outer q-copy is sealed
        stats.ordinary++;
    }else checkHeights(a,k,V,COUNT);
    for(let n=0;n<=COUNT;n++){
        const c=G(a,n);
        if(c.length<=MAX)scanB(c,d-1,seen);
    }
}
// Global index 5 = R, 6 = s, first t is at index 7.
// Each descriptor is (number of z, length of W).  While the last s
// label is still present, compare the list rule to every native step.
function label(a,D,d,seen) {
    if(a.length>MAX||!d||!D.length)return;
    const key=String(a)+'|'+JSON.stringify(D)+'|'+d;
    if(seen.has(key))return;seen.add(key);
    const A=shape(a);
    let p=7,t,w;
    for(let [k,m] of D){
        t=p;
        same.deepStrictEqual(A[t],[[6,5,5],[5]]);
        for(let i=1;i<=k;i++)same.deepStrictEqual(A[t+i],[[t,1],[]]);
        w=t+k+1;
        for(let i=w;i<w+m;i++){
            const [b,c]=A[i];
            if(b[0]===t)same.deepStrictEqual(A[i],[[t],[]]);
            else assert(b.concat(c).every(u=>u>=w));
        }
        p=w+m;
    }
    assert.equal(p,a.length);
    stats.testsY++;
    const x=a.length-1,[k,m]=D.at(-1);
    const {root}=Y.build(a);
    if(!m&&!k){
        assert.equal(root.layer,1);assert.equal(root.column,5);
        stats.yRise++;return;
    }
    let old=a.slice(0,-1),q=old;
    for(let n=0;n<=COUNT;n++){
        const v=F(a,n);
        let E=D.slice(0,-1);
        if(!m){
            assert.equal(root.row,1);assert.equal(root.column,1);
            same.deepStrictEqual(v,q);
            E.push([k-1,q.length-old.length]);
            q=old.concat(q.slice(1).map(x=>x+a[t]-1n));
            stats.yRelease++;
        }else if(A[x][0][0]===t){
            assert.equal(root.row,0);assert.equal(root.column,t);
            const copy=old.slice(t);
            same.deepStrictEqual(v,old.concat(...Array(n).fill(copy)));
            E.push(...Array(n+1).fill([k,m-1]));stats.ySucc++;
        }else {
            assert(root.column>=w);
            same.deepStrictEqual(v.slice(0,w),a.slice(0,w));
            const local=[1n,...a.slice(w).map(x=>x-a[t]+1n)];
            const W=F(local,n);
            same.deepStrictEqual(v.slice(w),W.slice(1).map(x=>x+a[t]-1n));
            E.push([k,v.length-w]);stats.yLimit++;
        }
        label(v,E,d-1,seen);
    }
}
function run(){
    checkEndpoints();compareHeights();
    const sb=new Set(),sy=new Set();
    for(let k=1;k<=5;k++){
        const a=bg(k);scanB(a,DEPTH,sb);label(yg(k),[[k,0]],DEPTH,sy);
        const exposed=F(yg(k),1).slice(0,yg(k).length);
        label(exposed,[[k-1,1]],DEPTH,sy);
        for(let m=1;m<=3;m++){
            const t=G(a,1);
            const target=R.concat([Array(m+1).fill(ht(3,2,k-1,[]))]);
            const route=walkTo(t,target,8000,20);
            same.deepStrictEqual(route.reduce(G,t),target);
            scanB(target,DEPTH,sb);
        }
    }
    console.log(stats);
}
if(require.main===module)run();
module.exports={H,heightRead,ht,bg,yg,Bfirst,Yfirst,checkHeights,scanB,label,stats};
