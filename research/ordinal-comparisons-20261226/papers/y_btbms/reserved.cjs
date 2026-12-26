'use strict';
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y,point,walkTo}=require('./bridge.cjs');
const {F,G,makeB}=require('./capsule.cjs');
const {B17,short,shape,restore,checkPrefix}=require('./extended.cjs');
const {revBlock}=require('./forest.cjs');
const {price,prefix}=require('./pricing.cjs');
const {H,chain,release,size}=require('./chain.cjs');
const Q=B.parse(B.show(B17)+'(3,3)(5^(6,3))'),YQ=short(4,9,14,17,7,13,19,22);
const C=B.parse(B.show(H)+'(4,4)(6^(7,4))');
const e=value=>({value,height:[]});
const maxDepth=Number(process.env.DEPTH||6),maxN=Number(process.env.COUNT||2);
const maxSize=Number(process.env.MAX_SIZE||130);
const stats={words:0,tags:0,open:0,ordinary:0,top:0,q:0,forced:0,prices:0,
             endpoints:0,aux:0,groups:0,activations:0,paths:0,steps:0};
function route(a,b,echo=false){
    const ns=walkTo(a,b,4000,90);
    same.deepStrictEqual(ns.reduce(G,a),b);
    if(echo)console.log(B.show(a),'to',B.show(b),ns.map(i=>'['+i+']').join(''));
    stats.paths++;stats.steps+=ns.length;return ns;
}
function label(v,k){
    if(!k)return [];
    return [[e(v),e(0)],[{value:v+1,height:[[e(v+2),e(v+1)]]}],[e(v+1),e(v+1)],
            [{value:v+3,height:label(v+4,k-1)}]];
}
function endpoints(max=12){
    route(point('H1'),Q,true);route(point('F'),C,true);
    checkPrefix(YQ);
    for(let n=0;n<=max;n++){
        const b=G(Q,n),y=F(YQ,n),d=shape(y);
        checkPrefix(y);assert.equal(y.length,12+7*n);
        same.deepStrictEqual(F(restore(YQ),n),restore(y));
        same.deepStrictEqual(b,Q.slice(0,5).concat([[{value:4,height:label(5,n)}]]));
        if(n)same.deepStrictEqual(price(5,label(5,n)),G(C,n-1));
        stats.endpoints++;
        for(let i=0;i<=n;i++){
            const j=5+7*i;
            const expect=[[[i?j-1:1,1],[]],[[j,j,j],[j]],[[j+1,j,j],[j]],[[j+2,j],[]],
                          [[j,j],[]],[[j+4,j+4,j+4],[j+4]],[[j+5,j+4,j+4],[j+4]]];
            same.deepStrictEqual(d.slice(j,j+7),expect);stats.groups++;
            const pr=y.slice(0,j+4);
            for(let k=0;k<=4;k++){
                const u=shape(F(pr,k));
                assert.equal(u.length,j+3*(k+1));
                for(let t=0;t<=k;t++){
                    const z=j+3*t;
                    same.deepStrictEqual(u.slice(z,z+3),[[[z===5?1:z-1,1],[]],[[z,z,z],[z]],[[z+1,z,z],[z]]]);
                }
                stats.activations++;
            }
        }
    }
}
function marked(c,h){
    return c.length===1&&c[0].value===h-1&&c[0].height.length===1&&
           c[0].height[0].length===2&&c[0].height[0][0].value===h&&c[0].height[0][1].value===h-1&&
           c[0].height[0].every(t=>!t.height.length);
}
const samples=[];
function read(v,w,level=1,outer=false){
    const active=new Set(outer?[0]:[v]),frozen=new Set();
    let last;
    for(let i=0;i<w.length;){
        const c=w[i],h=v+i+1,p=c[0].value;
        if(marked(c,h)){
            assert(i>0);const r=w[i-1];
            same.deepStrictEqual(r,[e(r[0].value),e(0)]);
            frozen.add(h-1);last={kind:'tag',h,level,p};
            stats.tags++;i++;continue;
        }
        assert(active.has(p));
        if(c.length===1&&!c[0].height.length){
            if(outer&&p===0){assert.equal(i,w.length-1);return;}
            let j=i+1;
            while(j<w.length&&w[j][0].value>=p)j++;
            const V=revBlock(w.slice(i,j),h,p);
            last={kind:'J',v,p,h,level,V};i=j;continue;
        }
        if(!outer&&p===v)assert(!c[0].height.length);
        let row=0;
        for(let t of c){
            const z=t.value;
            assert(outer?active.has(z):(z===0||active.has(z)));
            if(frozen.has(z))assert(row<=1&&!t.height.length);
            if(!outer&&z===v)assert(row===0&&!t.height.length);
            if(z===0){
                if(!outer)assert.equal(row,1);
                same.deepStrictEqual(c,[e(p),e(0)]);
            }
            row+=t.height.length?3:1;
        }
        last={kind:c.at(-1).value===0?'q':'other',p,h,level};
        for(const t of c)if(t.height.length){
            const u=read(h,t.height,level+1);
            if(t===c.at(-1))last=u;
        }
        active.add(h);i++;
    }
    if(!outer&&w.length&&samples.length<6000)samples.push([v,w]);
    return last;
}
const seen=new Set(),seeds=[[[]],[[],[]],B.parse('(0)(1)'),point('H0')];
function changeTag(W,l,h,k){
    const c=W.at(-1),t=c.at(-1);
    const a=l===0?chain(h,k):changeTag(t.height,l-1,h,k);
    return W.slice(0,-1).concat([c.slice(0,-1).concat([{value:t.value,height:a}])]);
}
function visit(a,d){
    if(!d||a.length<3||size(a)>maxSize)return;
    const key=B.show(a)+'|'+d;
    if(seen.has(key))return;
    seen.add(key);stats.words++;
    const t=read(1,a.slice(2),0,true);
    if(!t||(t.level===0&&t.kind==='q'))return;
    const x=a.length-1,c=a.at(-1),z=c.at(-1),w=z.height;
    let prev=[];
    for(let n=0;n<=maxN;n++){
        const u=G(a,n);
        if(t.kind==='tag'){
            same.deepStrictEqual(u,changeTag(a,t.level,t.h,n));stats.open++;
        }
        if(t.level===0){
            stats.top++;
        }else if(t.kind==='q'){
            same.deepStrictEqual(u,release(a,t.level,t.h,t.p,prev));
            prev=u;stats.q++;
        }else if(t.level===1&&t.kind==='J'&&t.p===x&&!t.V.at(-1).length){
            const a0={value:z.value,height:w.slice(0,-1)};
            same.deepStrictEqual(u,a.slice(0,-1).concat([c.slice(0,-1).concat(Array(n+Number(c.length===1)).fill(a0))]));
            stats.ordinary++;
        }else{
            same.deepStrictEqual(price(x,u.at(-1).at(-1).height),G(price(x,w),n));stats.aux++;
        }
        visit(u,d-1);
    }
    if(t.kind==='q')for(let v of seeds){
        if(stats.forced>=120)break;
        const b=release(a,t.level,t.h,t.p,v);
        route(G(a,1),b);stats.forced++;
        visit(b,d-1);
    }
}
function main(){
    endpoints();
    for(let i=0;i<=7;i++)visit(G(Q,i),maxDepth);
    const r=samples.length;
    for(let i=0;i<r;i++)for(let j=0;j<4;j++){
        const [v,a]=samples[i],[w,b]=samples[(i*251+j*73+5)%r];
        assert.equal(Math.sign(B.height_compare(B.to_height(a,v),B.to_height(b,w))),
                     Math.sign(B.compare(price(v,a),price(w,b))));
        stats.prices++;
    }
    console.log(stats);
}
if(require.main===module)main();
module.exports={Q,YQ,C,label,stats,read,visit,changeTag};
