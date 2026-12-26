'use strict';
// A native lower projection for the private ordinary columns of pricing.zh.md.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y}=require('./bridge.cjs');
const {F,G}=require('./capsule.cjs');
const {shape}=require('./extended.cjs');
const {prefix,Aux,ylim,ythree}=require('./pricing.cjs');
const D=Number(process.env.DEPTH||4), K=Number(process.env.COUNT||2), cap=Number(process.env.MAX_COLS||60);
const stats={words:0,checks:0,crossed:0,q:0,extra:0,copy:0,tips:0,bare:0,align:0,paid:0};
const cache=new Set();
function check(b,a,f){
    const d=shape(a);assert.equal(f.length,b.length);assert.equal(f.at(-1),a.length-1);
    for(let i=2;i<b.length;i++){
        const x=f[i],body=b[i];
        assert(x>f[i-1]);assert(body.length&&body.every(t=>!t.height.length));
        if(body[0].value===1){
            same.deepStrictEqual(body,prefix[2]);
            same.deepStrictEqual(d[x],[[6,5,5],[5]]);continue;
        }
        assert.equal(d[x][1].length,0);
        for(let j=0;j<body.length;j++){
            let p=x;
            do{
                p=d[p][0][j];
                assert(p>=f[body[j].value]);
                if(p!==f[body[j].value])stats.crossed++;
            }while(p!==f[body[j].value]);
            stats.checks++;
        }
    }
    return d;
}
function lastRoot(a,n=2){
    const r=Y.build(a).root,x=a.length-1;
    assert.equal(r.layer,0);
    const j=x+(n-1)*(x-r.column);
    const v=F(a,n).slice(0,j+1);
    same.deepStrictEqual(v.slice(0,j),F(a,n-1));stats.paid++;
    return v;
}
function bareTo(a,p){
    for(let i=0;i<1000;i++){
        const d=shape(a).at(-1);
        if(d[0].length===1&&!d[1].length&&d[0][0]===p)return a;
        a=F(a,1).slice(0,a.length);stats.align++;
    }
    assert.fail('long alignment');
}
function visit(b,a,f,d){
    const da=check(b,a,f);
    if(!d||a.length>cap)return;
    const key=B.show(b)+'|'+a+'|'+f+'|'+d;
    if(cache.has(key))return;
    cache.add(key);stats.words++;
    const x=a.length-1,u=b.length-1,h=b[u].length;
    if(b[u][0].value===1){stats.tips++;return}
    const c=b[u][h-1].value,r=Y.build(a).root;
    if(h===1&&(da[x][0].length>1||da[x][0][0]!==f[c])){
        const v=bareTo(lastRoot(a),f[c]);
        check(b,v,f.slice(0,-1).concat(v.length-1));stats.bare++;
        return visit(b,v,f.slice(0,-1).concat(v.length-1),d);
    }
    if(h<da[x][0].length||f[c]!==r.column){
        assert(r.column>1);
        const v=lastRoot(a);
        stats.extra++;
        return visit(b,v,f.slice(0,-1).concat(v.length-1),d-1);
    }
    if(c===0){
        assert.equal(h,2);
        for(let n=1;n<=K;n++){
            const w=F(a,n-1),v=F(a,n);
            same.deepStrictEqual(v,a.slice(0,-1).concat(w.slice(1).map(z=>z+a[da[x][0][0]]-1n)));
        }
        // A real decrease selecting just the first bare external entry.
        const v=F(a,1).slice(0,a.length),w=b.slice(0,u).concat([[b[u][0]]]);
        same.deepStrictEqual(G(b,1).slice(0,u+1),w);
        stats.q++;return visit(w,v,f,d-1);
    }
    for(let k=0;k<=K;k++){
        const N=1+k%2,af=f.slice(0,c),m=x-r.column;
        for(let j=0;j<=k;j++)for(let i=c;i<u;i++)af.push(f[i]+(N+j)*m);
        const bb=G(b,k),aa=F(a,N+k).slice(0,af.at(-1)+1);
        const paid=F(a,N+k-1);
        same.deepStrictEqual(aa.slice(0,paid.length),paid);
        stats.paid++;stats.copy++;
        visit(bb,aa,af,d-1);
    }
}
function main(){
    for(let m=1;m<=9;m++){
        const a=F(ylim,m),b=G(Aux,m-1);
        visit(b,a,[1,6,7,7+m,8+m],D);
        const z=F(ythree,m),p=G(G(Aux,2),m);
        visit(p,z,[1,6,7,...Array.from({length:m+1},(_,j)=>8+j)],D);
    }
    console.log(stats);
}
if(require.main===module)main();
module.exports={check,visit,bareTo,lastRoot,stats};
