'use strict';
// Node 24. The symbolic forest order is compared with native to_height;
// this is not a calculation of infinite ranks.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {Y,B,point,walkTo}=require('./bridge.cjs');
const {F,G,attach,makeB}=require('./capsule.cjs');
const {R,short,restore,shape,checkPrefix}=require('./extended.cjs');
const {y}=require('./marked.cjs');
const {Bfirst,Yfirst,yg,bg}=require('./fixed.cjs');
const bpar=makeB('(1,1)(3^(4,1)(5,5))');
const ypar=y([19]);
const ec=value=>({value,height:[]});
const depth=Number(process.env.DEPTH||5),count=Number(process.env.COUNT||2),nmax=Number(process.env.MAX_COLS||42);
const stats={bState:0,bSpecial:0,bInside:0,bOuter:0,bBare:0,bCopies:0,yState:0,yTop:0,yRelease:0,yLocal:0,yBare:0,prices:0};
const reach=new Set();
function relativeBlock(v,start,p){
    const a=Array.from({length:start},()=>[]);
    return attach(a,v,p).slice(start);
}
function revBlock(w,start,p){
    const map=t=>t.map(c=>c.map(z=>{
        assert(z.value>=start);return {value:z.value-start,height:map(z.height)};
    }));
    const v=w.map(c=>c.length===1&&c[0].value===p&&!c[0].height.length?[]:map([c])[0]);
    same.deepStrictEqual(relativeBlock(v,start,p),w);return v;
}
const paired=(c,p)=>c&&c.length===2&&c[0].value===p&&c[1].value===0&&!c[0].height.length&&!c[1].height.length;
function priceCmp(a,b){
    for(let i=0;i<Math.min(a.sub.length,b.sub.length);i++){
        const v=priceCmp(a.sub[i],b.sub[i]);if(v)return v;
    }
    return a.sub.length-b.sub.length||B.compare(a.V,b.V);
}
function encodeB(x,F){
    const out=[];
    function emit(p,H){
        for(const t of H.sub){
            const k=x+1+out.length;
            out.push([ec(p),ec(0)]);emit(k,t);
        }
        out.push(...relativeBlock(H.V,x+1+out.length,p));
    }
    emit(x,F);return out;
}
function readB(x,v){
    let i=0,last;
    function read(p){
        const sub=[];
        while(i<v.length&&paired(v[i],p)){
            const k=x+i+1;
            last={type:'pair',p,start:k};
            i++;sub.push(read(k));
            if(sub.length>1)assert(priceCmp(sub.at(-2),sub.at(-1))>=0);
        }
        let j=i;
        while(v[i]?.[0].value>=p)i++;
        const start=x+j+1,V=revBlock(v.slice(j,i),start,p);
        if(V.length)last={type:'block',p,V,start};
        return {sub,V};
    }
    const F=read(x);assert.equal(i,v.length);
    same.deepStrictEqual(v,encodeB(x,F));
    return {F,last};
}
function size(a){return a.length+a.reduce((s,c)=>s+c.reduce((u,e)=>u+size(e.height),0),0)}
const samples=[];
function bStep(a,d){
    if(a.length<=3||!d||size(a)>nmax*3)return;
    const key=B.show(a)+'|'+d;
    if(reach.has(key))return;
    reach.add(key);
    stats.bState++;
    let last;
    for(let j=2;j<a.length;j++)for(let t of a[j]){
        const h=readB(j,t.height);
        last=h.last;
        if(samples.length<4000&&t.height.length)samples.push([j,t.height,h.F]);
    }
    const col=a.at(-1),r=col.at(-1),H=r.height,x=a.length-1;
    const put=hh=>a.slice(0,x).concat([col.slice(0,-1).concat([{value:r.value,height:hh}])]);
    if(!last&&!r.value)return;
    let bprev=[];
    for(let n=0;n<=count;n++){
        const v=G(a,n);
        if(!last){stats.bBare++}
        else {
            const {type,p,V,start}=last;
            const lead=H.slice(0,start-x-1);
            if(type==='pair'){
                same.deepStrictEqual(v,put(lead.concat(relativeBlock(bprev,start,p))));
                bprev=v;stats.bOuter++;
            }else if(V.at(-1).length){
                same.deepStrictEqual(v,put(lead.concat(relativeBlock(G(V,n),start,p))));
                stats.bInside++;
            }else if(p===x){
                const z={value:r.value,height:H.slice(0,-1)};
                const c=col.slice(0,-1).concat(Array(n+Number(col.length===1)).fill(z));
                same.deepStrictEqual(v,a.slice(0,x).concat([c]));stats.bSpecial++;
            }else{
                const begin=p-x-1;
                const sub=H.slice(begin,-1);
                const shift=(v,d)=>v.map(c=>c.map(t=>({value:t.value>=p?t.value+d:t.value,height:shift(t.height,d)})));
                const out=H.slice(0,begin);
                for(let k=0;k<=n;k++)out.push(...shift(sub,k*sub.length));
                same.deepStrictEqual(v,put(out));stats.bCopies++;
            }
        }
        if(v.length<=nmax)bStep(v,d-1);
    }
    if(last?.type==='pair'){
        // Erase down to the first entry in the copied block (an actual
        // finite path), in order to force a successor, not just limits.
        const [u,p]=[H.slice(0,-1),last.p];
        const t=put(u.concat([[ec(p)]]));
        same.deepStrictEqual(walkTo(G(a,1),t,3000,8).reduce(G,G(a,1)),t);
        bStep(t,d-1);
    }
}
function cmp(){
    const r=samples.length;
    for(let i=0;i<r;i++)for(let k=0;k<6;k++){
        const [x,a,h]=samples[i],[z,b,g]=samples[(i*193+k*31+7)%r];
        const p=B.height_compare(B.to_height(a,x),B.to_height(b,z));
        assert.equal(Math.sign(p),Math.sign(priceCmp(h,g)));stats.prices++;
    }
}
function readY(a) {
    const A=shape(a);
    let i=7,last;
    function read(p){
        while(A[i]&&A[i][0].length===2&&A[i][0][0]===p&&A[i][0][1]===1&&!A[i][1].length){
            const j=i++;last={type:'pair',p,j};
            read(j);
        }
        const start=i;
        while(A[i]&&A[i][0][0]>=p){
            const [b,c]=A[i];
            if(b[0]===p)same.deepStrictEqual(A[i],[[p],[]]);
            else assert(b.concat(c).every(u=>u>=start));
            i++;
        }
        if(i!==start)last={type:'block',p,start};
    }
    while(i<a.length){
        same.deepStrictEqual(A[i],[[6,5,5],[5]]);
        last={type:'tip'};read(i++);
    }
    return {A,last};
}
const yreach=new Set();
function yStep(a,d){
    if(a.length>nmax||!d)return;
    const key=String(a)+'|'+d;if(yreach.has(key))return;yreach.add(key);
    stats.yState++;
    const {A,last}=readY(a);
    if(!last||last.type==='tip'){
        assert.equal(Y.build(a).root.layer,1);stats.yTop++;return;
    }
    const {type,p,start}=last;
    const x=a.length-1;
    let t=a.slice(0,-1);
    for(let n=0;n<=count;n++){
        const v=F(a,n);
        if(type==='pair'){
            same.deepStrictEqual(v,t);
            t=a.slice(0,-1).concat(t.slice(1).map(u=>u+a[p]-1n));
            stats.yRelease++;
        }else if(A[x][0][0]===p){
            same.deepStrictEqual(v,a.slice(0,p).concat(...Array(n+1).fill(a.slice(p,x))));
            stats.yBare++;
        }else{
            const h=[1n,...a.slice(start).map(x=>x-a[p]+1n)];
            const w=F(h,n);
            same.deepStrictEqual(v,a.slice(0,start).concat(w.slice(1).map(x=>x+a[p]-1n)));
            stats.yLocal++;
        }
        yStep(v,d-1);
    }
    if(type==='pair')yStep(F(a,1).slice(0,a.length),d-1);
}
function run(){
    for(const [B0,Y0] of [[Bfirst,Yfirst],[bpar,ypar]]){
        checkPrefix(Y0);
        const path=walkTo(point('H1'),B0);
        same.deepStrictEqual(path.reduce(G,point('H1')),B0);
        console.log(B.show(B0),'H1'+path.map(n=>'['+n+']').join(''));
        for(let m=0;m<=10;m++){
            const a=F(Y0,m),b=G(B0,m);
            checkPrefix(a);same.deepStrictEqual(F(restore(Y0),m),restore(a));
            if(B0===Bfirst){
                same.deepStrictEqual(a,yg(m+1));same.deepStrictEqual(b,bg(m+1));
            }else{
                same.deepStrictEqual(a,short(4,9,14,...Array.from({length:m+1},(_,j)=>16+2*j)));
                const h=Array.from({length:m+1},(_,j)=>[ec(j+3),ec(0)]);
                same.deepStrictEqual(b,R.concat([[{value:2,height:h}]]));
            }
            if(m<=4){bStep(b,depth);yStep(a,depth);}
        }
    }
    cmp();console.log(stats);
}
if(require.main===module)run();
module.exports={relativeBlock,revBlock,readB,encodeB,readY,priceCmp,bpar,ypar,stats,bStep,yStep};
