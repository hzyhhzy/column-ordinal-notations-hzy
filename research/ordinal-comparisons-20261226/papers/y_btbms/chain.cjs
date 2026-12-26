'use strict';
// Native checks for the uniform depth argument in chain.zh.md.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y,point,walkTo}=require('./bridge.cjs');
const {F,G,makeB}=require('./capsule.cjs');
const {R,B17,short,restore,shape,checkPrefix}=require('./extended.cjs');
const {relativeBlock,revBlock}=require('./forest.cjs');
const {price,prefix,alter}=require('./pricing.cjs');
const maxDepth=Number(process.env.DEPTH||5),count=Number(process.env.COUNT||2);
const maxSize=Number(process.env.MAX_SIZE||95);
const H=B.parse(B.show(prefix)+'(3,1)(4^(5,4))');
const Y17=short(4,9,14,17);
const eb=value=>({value,height:[]});
const stats={paths:0,pathSteps:0,ends:0,levels:0,aux:0,bStates:0,markers:0,
             normal:0,outer:0,bQ:0,auxQ:0,byDepth:{},prices:0,forced:0,roll:0};
function route(a,b,verbose=false){
    const ns=walkTo(a,b,3000,80);
    same.deepStrictEqual(ns.reduce(G,a),b);
    if(verbose)console.log(B.show(a),'to',B.show(b),ns.map(i=>'['+i+']').join(''));
    stats.paths++;stats.pathSteps+=ns.length;return ns;
}
function chain(v,k){
    if(!k)return [];
    return [[eb(v),eb(0)],[{value:v+1,height:chain(v+2,k-1)}]];
}
function endpoints(max=15){
    route(point('H1'),B17,true);route(point('F'),H,true);
    checkPrefix(Y17);
    for(let n=0;n<=max;n++){
        const b=G(B17,n),y=F(Y17,n),d=shape(y);
        checkPrefix(y);
        same.deepStrictEqual(F(restore(Y17),n),restore(y));
        same.deepStrictEqual(b,R.concat([[{value:2,height:chain(3,n)}]]));
        assert.equal(d.length,3*n+8);
        for(let r=0;r<=n;r++){
            const j=5+3*r,k=n-r;
            same.deepStrictEqual(d.slice(j,j+3),[[[r?j-1:1,1],[]],[[j,j,j],[j]],[[j+1,j,j],[j]]]);
            const f=chain(3+2*r,k),c=price(3+2*r,f);
            const target=k?G(H,k-1):prefix;
            same.deepStrictEqual(c,target);
            stats.levels++;
        }
        // The last t always raises the last regular owner.
        assert.deepStrictEqual({...Y.build(y).root},{layer:1,row:0,column:5+3*n});
        for(let m=1;m<=count+1;m++){
            const v=shape(F(y,m));
            const p=5+3*n;
            for(let j=0;j<=m;j++){
                const k=p+2*j;
                if(j>0)same.deepStrictEqual(v[k],[[k-1,...Array(1+j).fill(k-2)],[]]);
                same.deepStrictEqual(v[k+1],[Array(3+j).fill(k),[k]]);
                stats.roll++;
            }
        }
        stats.ends++;
    }
}
const samples=[];
function decode(host,W,level=1){
    const avail=new Set([host]);
    let last;
    for(let i=0;i<W.length;){
        const p=W[i][0].value,h=host+1+i,col=W[i];
        assert(avail.has(p),'missing parent '+p+' in '+B.show(W));
        if(col.length===1&&col[0].height.length===0){
            let j=i+1;
            while(j<W.length&&W[j][0].value>=p)j++;
            const v=revBlock(W.slice(i,j),h,p);
            last={kind:'J',p,v,level,h};i=j;
            stats.markers++;continue;
        }
        const q=col.at(-1).value===0;
        if(q)same.deepStrictEqual(col,[eb(p),eb(0)]);
        for(let k=1;k<col.length;k++){
            const z=col[k];
            if(!z.value)assert(q&&k===1);
            else assert(avail.has(z.value)&&z.value>host);
        }
        last={kind:q?'q':'other',p,h,level};
        for(let e of col)if(e.height.length){
            const code=decode(h,e.height,level+1);
            if(e===col.at(-1))last=code;
        }
        avail.add(h);i++;
    }
    if(W.length&&samples.length<6000)samples.push([host,W]);
    return last;
}
function release(W,level,start,p,body){
    if(level===0)return W.slice(0,-1).concat(relativeBlock(body,start,p));
    const c=W.at(-1),e=c.at(-1),u=release(e.height,level-1,start,p,body);
    return W.slice(0,-1).concat([c.slice(0,-1).concat([{value:e.value,height:u}])]);
}
function size(w){return w.reduce((s,c)=>s+1+c.reduce((t,e)=>t+1+size(e.height),0),0)}
const seen=new Set();
const seeds=[[[]],[[],[]],B.parse('(0)(1)'),B.parse('(0)(1,1)'),point('H0')];
function runB(a,d){
    if(!d||a.length<4||size(a)>maxSize)return;
    const key=B.show(a)+'|'+d;if(seen.has(key))return;
    seen.add(key);stats.bStates++;
    let last;
    for(let i=2;i<a.length;i++)for(let e of a[i]){
        last=decode(i,e.height);
        stats.aux++;
    }
    if(!last)return;
    const {level,p,h,kind}=last;
    const x=a.length-1,c=a.at(-1),w=c.at(-1).height;
    const pf=price(x,w);
    if(kind==='q')assert.equal(pf.at(-1).at(-1).value===0||level>1,true);
    let prev=[];
    for(let n=0;n<=count;n++){
        const u=G(a,n);
        if(kind==='q'){
            same.deepStrictEqual(u,release(a,level,h,p,prev));
            const aux=price(x,u.at(-1).at(-1).height);
            if(n===0)same.deepStrictEqual(aux,G(pf,0));
            else if(stats.auxQ<65&&size(u)<150){
                route(G(pf,1),aux);stats.auxQ++;
            }
            prev=u;
            stats.bQ++;
            stats.byDepth[level]=(stats.byDepth[level]||0)+1;
        }else if(level===1&&kind==='J'&&!last.v.at(-1).length&&p===x){
            const t={value:c.at(-1).value,height:w.slice(0,-1)};
            same.deepStrictEqual(u,a.slice(0,-1).concat([c.slice(0,-1).concat(Array(n+Number(c.length===1)).fill(t))]));
            same.deepStrictEqual(G(pf,0),price(x,t.height));stats.outer++;
        }else{
            same.deepStrictEqual(G(pf,n),price(x,u.at(-1).at(-1).height));stats.normal++;
        }
        runB(u,d-1);
    }
    if(kind==='q'&&stats.forced<100){
        for(const v of seeds){
            if(stats.forced>=100)break;
            const child=release(a,level,h,p,v);
            route(G(a,1),child);stats.forced++;
            runB(child,d-1);
        }
    }
}
function cmp(){
    const r=samples.length;
    for(let i=0;i<r;i++)for(let j=0;j<5;j++){
        const [x,a]=samples[i],[y,b]=samples[(i*157+j*191+1)%r];
        const A=Math.sign(B.height_compare(B.to_height(a,x),B.to_height(b,y)));
        assert.equal(A,Math.sign(B.compare(price(x,a),price(y,b))));
        stats.prices++;
    }
}
function main(){
    endpoints();
    for(let n=1;n<=8;n++)runB(G(B17,n),maxDepth);
    cmp();console.log(stats);
}
if(require.main===module)main();
module.exports={H,Y17,chain,endpoints,decode,release,size,stats,runB};
