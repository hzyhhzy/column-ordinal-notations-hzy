'use strict';
// Node 24. Verify finite diagrams, including the auxiliary order witnesses.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y,point,walkTo}=require('./bridge.cjs');
const {F,G,makeB,attach}=require('./capsule.cjs');
const {R,shape,short,restore,checkPrefix}=require('./extended.cjs');
const {relativeBlock,revBlock}=require('./forest.cjs');
const depth=Number(process.env.DEPTH||5),count=Number(process.env.COUNT||2),cap=Number(process.env.MAX_COLS||50);
const stats={bState:0,bQ:0,bOther:0,bClip:0,auxPaths:0,auxSteps:0,markers:0,prices:0};
const eb=value=>({value,height:[]});
const pubP=point('H2'), prefix=pubP.concat([[eb(1),eb(1)]]);
const Aux=B.parse(B.show(prefix)+'(3,1)(4^(5))');
const zlim=makeB('(1,1)(3^(4,1)(5^(6)))');
const zthree=makeB('(1,1)(3^(4,1)(5,5,5))');
const ylim=short(4,9,14,16,21), ythree=short(4,9,14,16,20);
const baseline=point('F');
const alter=(h,d)=>h.map(c=>c.map(t=>({value:t.value===0?0:t.value+d,height:alter(t.height,d)})));
const price=(x,h)=>prefix.concat(alter(h,2-x));
function route(a,b,verbose=false){
    const ns=walkTo(a,b,3500,60);
    same.deepStrictEqual(ns.reduce(G,a),b);
    if(verbose)console.log(B.show(b),'from',B.show(a),ns.map(n=>'['+n+']').join(''));
    stats.auxPaths++;stats.auxSteps+=ns.length;return ns;
}
function orderWitnesses(){
    for(let b of [zthree,zlim])route(point('H1'),b,true);
    route(baseline,Aux,true);
    checkPrefix(ythree);checkPrefix(ylim);
    for(let m=0;m<15;m++){
        const a=G(zlim,m),b=G(Aux,m);
        same.deepStrictEqual(price(3,a[3][0].height),b);
        const q=F(ylim,m+1);
        checkPrefix(q);
        same.deepStrictEqual(F(restore(ylim),m+1),restore(q));
        const d=shape(q);
        for(let j=0;j<=m+1;j++){
            same.deepStrictEqual(d[8+j],[j?Array(j+2).fill(j+7):[7,1],[]]);
        }
        const y=F(ythree,m),z=G(zthree,m);
        same.deepStrictEqual(shape(y).slice(8),[[[7,1],[]],...Array.from({length:m},(_,i)=>[[8+i,8+i],[]])]);
        same.deepStrictEqual(price(3,z[3][0].height),G(G(Aux,2),m));
        same.deepStrictEqual(F(restore(ythree),m),restore(y));
    }
}
function decode(x,h){
    let i=0,last;
    const active=new Set([x]);
    while(i<h.length){
        const c=h[i],p=c[0].value,j=x+1+i;
        assert(active.has(p));
        if(c.length===1&&!c[0].height.length){
            const start=i;
            while(i<h.length&&h[i][0].value>=p)i++;
            const v=revBlock(h.slice(start,i),j,p);
            last={kind:'J',p,v,j,start};
            stats.markers++;
        }else{
            assert(c.length>=2&&c.every(t=>!t.height.length));
            for(let k=1;k<c.length;k++){
                if(c[k].value===0)assert(k===1&&c.length===2);
                else assert(active.has(c[k].value)&&c[k].value>x);
            }
            last={kind:c.at(-1).value===0?'q':'other',p,j,start:i};
            active.add(j);i++;
        }
    }
    return last;
}
const examples=[],breach=new Set();
function size(h){return h.length+h.reduce((s,c)=>s+c.reduce((t,e)=>t+1+size(e.height),0),0)}
function bstate(a,d){
    if(a.length<=3||!d||size(a)>cap*4)return;
    const key=B.show(a)+'|'+d;if(breach.has(key))return;
    breach.add(key);stats.bState++;
    const x=a.length-1,c=a.at(-1),H=c.at(-1).height;
    let last;
    for(let i=2;i<a.length;i++)for(let t of a[i]){
        last=decode(i,t.height);
        if(examples.length<4000&&t.height.length)examples.push([i,t.height]);
    }
    const pf=price(x,H);
    if(!last)return;
    const {p,start,j,kind,v}=last;
    const put=h=>a.slice(0,x).concat([c.slice(0,-1).concat([{value:c.at(-1).value,height:h}])]);
    let prev=[];
    for(let n=0;n<=count;n++){
        const u=G(a,n),pv=G(pf,n);
        if(kind==='q'){
            const expected=put(H.slice(0,start).concat(relativeBlock(prev,j,p)));
            same.deepStrictEqual(u,expected);
            const aux=price(x,u.at(-1).at(-1).height);
            if(!n)same.deepStrictEqual(aux,pv);
            else if(stats.auxPaths<70&&size(pf)<45)route(G(pf,1),aux);
            prev=u;stats.bQ++;
        }else if(kind==='J'&&!v.at(-1).length&&p===x){
            const h=H.slice(0,-1),t={value:c.at(-1).value,height:h};
            same.deepStrictEqual(u,a.slice(0,-1).concat([c.slice(0,-1).concat(Array(n+Number(c.length===1)).fill(t))]));
            same.deepStrictEqual(price(x,h),G(pf,0));
            stats.bClip++;
        }else{
            same.deepStrictEqual(price(x,u.at(-1).at(-1).height),pv);
            stats.bOther++;
        }
        bstate(u,d-1);
    }
    if(kind==='q'){
        const w=put(H.slice(0,start).concat([[eb(p)]]));
        if(stats.auxPaths<120)route(G(a,1),w);
        bstate(w,d-1);
    }
}
function prices(){
    for(let i=0;i<examples.length;i++)for(let k=0;k<=5;k++){
        const [x,a]=examples[i],[y,b]=examples[(i*187+k*13+1)%examples.length];
        const A=B.height_compare(B.to_height(a,x),B.to_height(b,y)),D=B.compare(price(x,a),price(y,b));
        assert.equal(Math.sign(A),Math.sign(D));
        stats.prices++;
    }
}
function main(){
    orderWitnesses();
    for(let m=1;m<=6;m++){bstate(G(zlim,m),depth);bstate(G(zthree,m),depth);}
    prices();
    console.log(stats);
}
if(require.main===module)main();
module.exports={route,prefix,Aux,zlim,zthree,ylim,ythree,price,decode,bstate,alter,stats};
