'use strict';
// Y(M,8) -> BTBMS. All B words in shadows are kept in main B coordinates.
// Only the calls to the first empty root are shortened to a single entrance.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B}=require('./bridge.cjs');
const {F,G}=require('./capsule.cjs');
const {shape}=require('./extended.cjs');
const {H,T,e,dual,tag,gs,bt,actual,hits}=require('./frozen.cjs');
const eq=(a,b)=>same.deepStrictEqual(a,b);
const hit=(k,n=1)=>hits[k]=(hits[k]||0)+n;
const sample=Number(process.env.SAMPLE||8);
const hcmp=(a,b)=>B.height_compare(a,b);
const abs=(h,x)=>B.from_height(h,x);
const rel=(h,x)=>B.to_height(h,x);
const un=(g,x,p)=>x>0&&g[x][1].length&&g[x][0][0]===g[x][1][0]&&(!p||p===g[x][1][0]);
const ti=(g,x)=>g[x][1][0];
const vt=(g,x)=>ti(g,x)!==undefined&&!un(g,x);
function reaches(g,x,v,r=0){
    while(x>v&&g[x][0].length>r)x=g[x][0][r];
    return x===v;
}
function end(g,u){
    let z=u+1;
    while(z<g.length&&reaches(g,z,u)){
        let k=z;while(g[k][0][0]>u)k=g[k][0][0];
        if(!vt(g,k))break;
        z++;
    }
    return z;
}
function cmp(a,b){
    for(let i=0;i<Math.min(a.length,b.length);i++){
        const d=hcmp(a[i],b[i]);if(d)return d;
    }
    return a.length-b.length;
}
function push(a,b){
    let i=a.length;while(i&&hcmp(a[i-1],b)<0)i--;return a.slice(0,i).concat([b]);
}
function heads(a,x){
    let d=[];
    return a[x].map(t=>({p:t.value,d:d=push(d,rel(t.height,x))}));
}
function path(a,j,p,d){
    while(j>p){
        const t=heads(a,j).find(v=>cmp(v.d,d)>=0);
        if(!t)return false;
        assert(t.p<j);j=t.p;
    }
    return j===p;
}
function exposure(a,c,d){
    const x=a.length-1,target=d.concat([[]]);
    assert(path(a,x,c,target),'no exposure path');
    for(let r=x;r>0;r--){
        const choices=heads(a,x),k=choices.findIndex(v=>cmp(v.d,target)>=0);
        assert(k>=0);
        const p=choices[k].p,pre=k?choices[k-1].d:[];
        let i=0;while(i<pre.length&&i<d.length&&!hcmp(pre[i],d[i]))i++;
        const rest=d.slice(i);eq(rest.reduce(push,pre),d);
        const h=rel(a[x][k].height,x);
        for(let g of rest)assert(hcmp(g,h)<0);
        const shell=a[x].slice(0,k).concat(rest.map(g=>e(p,abs(g,x))),[e(p)]);
        const z=a.slice(0,-1).concat([shell]);
        assert(B.compare(a,z)>=0);assert.equal(z[x][0].value,a[x][0].value);
        hit('expose');
        if(p===c)return z;
        assert(p>c);a=G(z,1).slice(0,x+1);hit('via');
    }
    throw Error('exposure stalled');
}
function move(w,c,n){
    if(!n)return w;
    return w.map(C=>C.map(t=>e(t.value<c?t.value:t.value+n,move(t.height,c,n))));
}
// r is the Y root of a reserved cluster or the index of an opened stratum.
// k>0 is its assigned seed index, z is the Y address of the active outer root.
function index(s){
    const g=s.g=shape(s.y),i=s.i=Array(g.length+1).fill(-20);
    i[1]=0;let x=2;
    for(let j=5;j<g.length;j++){
        i[j]=x++;
        if(s.l[j]?.tag){x++;j+=3}
    }
    i[g.length]=x;assert.equal(x,s.b.length);
    return s;
}
function begin(n){
    const y=F(T,n-1),b=G(H,n),l=Array(y.length).fill(null);
    for(let j=5;j<y.length;j+=4)l[j]={tag:true};
    return check(index({y,b,l,A:new Map()}));
}
function demand(s,j,r){
    const {i,g,A}=s,t=ti(g,j)??j;let d=[],h=0;
    const owners=[];
    for(let u=g[t][0][0];u>=5;u=g[u][0][0]){
        const c=ti(g,u);
        if(un(g,u)&&reaches(g,t,c,g[c][0].length))owners.unshift(u);
    }
    for(const u of owners){
        const z=g[ti(g,u)][0].length;if(z>r)break;
        assert(z>h);h=z;
        const letter=A.get(u);assert(letter);
        if(letter.length){
            hit('charged');
            if(letter.some((c,j)=>c.length===1&&c[0].height[0]?.[1]?.value===i[u]+j))hit('chargedWithTag');
        }
        d=push(d,rel(letter.length?letter:[[e(i[u])]],i[u]));
    }
    return d.concat(Array(1+r-h).fill([]));
}
function seed(s,j,k){
    const h=s.i[j];return rel(gs(h,s.i[s.l[j].z],s.l[j].k+k),h);
}
function layer(s,u){
    return u===null?s.b:s.b.slice(0,s.i[u]+1).concat(s.A.get(u));
}
function canon(s,u,w){
    const names=[1];
    for(let a=s.l[u].z;a>1;a=s.g[a][0][1])names.splice(1,0,a);
    const labels=new Map(names.map((r,k)=>[s.i[r],2*k]));
    const b=bt(names.length-1),d=b.length-1-s.i[u];
    function rec(x){
        return x.map(c=>c.map(t=>{
            let p=t.value>=s.i[u]?t.value+d:labels.get(t.value);
            assert(p!==undefined,'external address missing '+t.value);return e(p,rec(t.height))
        }));
    }
    return b.concat(rec(w));
}
function inspect(s,u){
    const {g,i,b,l}=s,v=u===null?g.length:end(g,u),a=layer(s,u);
    assert.equal(a.length,i[v]);
    if(u!==null)assert(hcmp(rel(s.A.get(u),i[u]),seed(s,u,0))<=0);
    for(let j=u===null?5:u+1;j<v;j++){
        const [P,U]=g[j],x=i[j],c=a[x];
        if(l[j]?.tag){
            const q=P[1];
            eq(c,dual(i[P[0]],i[q]));eq(a[x+1],tag(x));
            eq(g.slice(j+1,j+4),[[[j,j,j],[j]],[[j+1,j,j],[j]],[[j+2,j],[]]]);
            if(u!==null){
                let t=j+4;while(t<v&&reaches(g,t,j))t++;
                eq(a.slice(x,i[t]),b.slice(x,i[t]));hit('sameProjection');
            }
            j+=3;continue;
        }
        if(u!==null&&P[0]===u){
            assert(vt(g,j));eq(c,dual(i[u],i[l[u].z]));continue;
        }
        if(P.length===1){eq(c,[e(i[P[0]])]);continue}
        assert.equal(c[0].value,i[P[0]]);
        const q=heads(a,x);
        for(let m=1;m<q.length;m++)assert(path(a,q[m-1].p,q[m].p,q[m-1].d.concat([[]])));
        const K=[seed(s,j,0)];
        for(let r=0;r<P.length;r++){
            const d=demand(s,j,r);
            assert(cmp(d,K)<0);
            assert(path(a,x,i[P[r]],d),'path '+[u,j,r,P[r]]+' '+B.show(a).slice(0,300));hit('rows');
        }
        if(U.length)assert(path(a,x,i[U[0]],[seed(s,j,1)]));
    }
    hit(u===null?'main':'shadows');
}
function check(s){
    inspect(s,null);
    const last=new Map();
    for(let j=5;j<s.y.length;j++){
        if(s.l[j]?.tag){j+=3;continue}
        if(!un(s.g,j))continue;
        inspect(s,j);
        const c=ti(s.g,j),h=rel(s.A.get(j),s.i[j]);
        if(last.has(c)){assert(hcmp(last.get(c),h)>=0);hit('siblings')}
        last.set(c,h);
    }
    return s;
}

function maybe(a,b,name){
    if((hits[name]||0)<sample&&a.length<24&&B.show(a).length+B.show(b).length<1250)actual(a,b,name);
}
function open(s,m){
    const q=s.y.length-4,{i,g,l,A}=s,x=i[q],z=g[q][0][1],y=F(s.y,m);
    assert(l[q].tag);
    const v=x+1,k=3*m+2;
    const L=l.slice(0,q),B2=A.size?new Map(A):new Map();
    const b=s.b.slice(0,v);
    for(let j=0;j<=m;j++){
        const a=q+3*j,u=v+3*j,ki=k-3*j;
        L.push({k:ki,z},{k:ki,z},{k:ki,z});
        const h=[dual(u,i[z])];
        for(let w=u+2;w<=v+3*m+1;w++)h.push([e(w-1,gs(w,i[z],ki-2))]);
        B2.set(a+1,h);
    }
    for(let w=v;w<=v+3*m+1;w++)b.push([e(w-1,gs(w,i[z],k+1))]);
    for(let [u,h] of A)if(end(g,u)===g.length){
        B2.set(u,h.slice(0,-1).concat(b.slice(v)));hit('openInside');
    }
    assert.equal(L.length,y.length);
    maybe(G(s.b,k+2),b,'openPath');
    hit('open');
    return {y,b,l:L,A:B2};
}
function next(s,n){
    const {i,g,l,A}=s,x=g.length-1;
    if(x<5)return null;
    if(l[x-3]?.tag)return open(s,n);
    const [P,M]=g[x],c=M[0]??P.at(-1);
    if(c===1&&P.length===1&&n)return null;
    const closed=c===1&&P.length===2&&n,returned=n&&P.length===2&&l[c]?.tag;
    let y=F(s.y,n),L=l.slice(0,x);
    if(closed){
        y=y.slice(0,x+1);L.push(null);hit('closed');
    }else if(n){
        for(let j=1;j<=n;j++){
            for(let w=c;w<x;w++){
                const a=l[w];
                L.push(a?.k&&a.z>=c?{...a,z:a.z+j*(x-c)}:a);
            }
        }
        hit(M.length?'high':P.length===1?'bottom':returned?'return':'ordinary');
    }
    function advance(u,main){
        const a=layer(s,u);
        if(!n||u!==null&&P[0]===u)return a.slice(0,-1);
        if(P.length===1)return G(a,n);
        const d=M.length?[seed(s,x,0)]:demand(s,x,P.length-1).slice(0,-1);
        const z=exposure(a,i[c],d);
        if(u===null&&B.compare(a,z))maybe(a,z,returned?'forceExternal':'force');
        if(closed)return z.slice(0,-1).concat([[e(i[P[0]])]]);
        if(returned&&u!==null&&c<u){
            hit('returnOutside');
            eq(z.at(-1),dual(i[P[0]],i[c]));
            return z.slice(0,-1).concat(main.slice(i[x]));
        }
        if(returned&&u!==null)hit('returnInside');
        return G(z,n);
    }
    const b=advance(null),t=index({y,l:L,b,A:new Map()}),cache=new Map();
    const mEnd=t.g.length;
    for(let w=5;w<mEnd;w++){
        if(L[w]?.tag){w+=3;continue}
        if(!un(t.g,w))continue;
        const u=w<x?w:c+(w-x)%(x-c);
        if(!cache.has(u)){
            const old=A.get(u);
            const a=end(g,u)===g.length?advance(u,b).slice(i[u]+1):old;
            if(B.compare(old,a)>0&&returned&&c<u)maybe(canon(s,u,old),canon(s,u,a),'auxReturnPath');
            assert(B.compare(old,a)>=0);
            if(vt(g,x)&&P[0]===u){assert(B.compare(old,a)>0);hit('strict')}
            cache.set(u,a);
        }
        const len=t.i[end(t.g,w)]-t.i[w]-1;
        const a=cache.get(u).slice(0,len);
        if(a.length!==len)throw Error('shadow length '+[w,u,len,a.length]);
        t.A.set(w,move(a,i[c],t.i[w]-i[u]));
    }
    return t;
}
function step(s,n){
    const r=next(s,n);
    if(!r)return null;
    assert(B.compare(r.b,s.b)<0);return check(index(r));
}
function simulate(s,a){
    for(let n of a){
        if(!s||s.y.length<=5)return null;
        try{s=step(s,+n)}catch(err){
            console.error('last input',s.y.join(','),'step',n,B.show(s.b).slice(0,380));throw err;
        }
    }
    return s;
}
// Retain the first V with a whole tagged return, duplicate V, open the
// last one, and write the remaining H(U) into a physical control shell.
function witness(j){
    let s=begin(j);
    const add=path=>{s=simulate(s,path)};
    add('1001001');
    for(let i=0;i<2;i++){
        add('000');
        while(s.g.at(-1)[0][1]>1){
            const len=s.y.length;add('1');add('0'.repeat(s.y.length-len));
        }
        add('11');
    }
    add('00001000000');
    const t=step(s,1),r=t.b[s.b.length-1];
    const v=s.b.length-1,q=2*j-2;
    eq(r,[e(q+3,[dual(v,q),dual(v+1,q-2),tag(v+2)])]);
    const ns=actual(s.b,t.b,'tagPayment');
    if(j<=4)assert.equal(ns.length,[322,496,682][j-2]);
    return t;
}
function run(batch=Number(process.env.BATCH||300)){
    const pool=[];
    for(let n=1;n<=5;n++)for(let j=0;j<=3;j++){
        const s=simulate(begin(n),[j]);pool.push(s);
        for(let k=1;k<=2;k++){
            const t=simulate(s,[0,0,k]);
            if(t)pool.push(t);
        }
    }
    for(let j=2;j<=5;j++)pool.push(witness(j));
    let r=0x150814;
    const rand=m=>{r=(Math.imul(r,1664525)+1013904223)>>>0;return (r>>>8)%m};
    for(let j=0;j<batch;j++){
        let s=pool[rand(pool.length)];
        for(let d=0;d<32&&s&&s.y.length>5;d++){
            const n=s.y.length>38||rand(10)<4?0:1+rand(2);
            s=simulate(s,[n]);if(s&&s.y.length>76)break;
        }
    }
    console.log(hits);
}
if(require.main===module)run();
module.exports={begin,step,simulate,witness,run,check,canon,hits};
