'use strict';
// Native tests for the two-row returns of Y(M,8). Indices stored from zero.
const assert=require('node:assert/strict');
const same=new (require('node:assert').Assert)({skipPrototype:true});
const {B,Y,point,walkTo}=require('./bridge.cjs');
const {F,G,makeB}=require('./capsule.cjs');
const {short,shape,restore,checkPrefix}=require('./extended.cjs');
const {revBlock,relativeBlock}=require('./forest.cjs');
const {size}=require('./chain.cjs');
const H=makeB('(1,1,1)'),T=short(4,9,14,17,8);
const e=(value,height=[])=>({value,height}), dual=(p,q)=>[e(p),e(q)];
const tag=(i,extra=false)=>[e(i,[dual(i+1,i)])].concat(extra?[e(i)]:[]);
const isTag=(s,i)=>s&&s.length===1&&s[0].value===i&&s[0].height.length===1&&
  s[0].height[0].length===2&&s[0].height[0].every((a,j)=>a.value===i+1-j&&!a.height.length);
const isDual=c=>c.length===2&&!c[0].height.length&&!c[1].height.length;
const eq=(a,b)=>same.deepStrictEqual(a,b);
const hits={};const hit=(k,n=1)=>hits[k]=(hits[k]||0)+n;
const auxSeed='0210021110011032111010010001001110101002121101000100100001110100100002';
function bp(j){
    const a=point('H2').slice();
    for(let i=2;i<=2*j;i+=2)a.push(dual(i-1,i-2),tag(i,true));
    return a;
}
function bt(j){
    const a=bp(j),x=a.length;
    return a.concat([dual(x-1,x-2),tag(x),dual(x,x)]);
}
function tailSeed(j){const v=bt(j).length-1;return bt(j).concat([dual(v,2*j),tag(v+1)])}
function gs(v,q,k){return k?[dual(v,q),[e(v+1,gs(v+2,q,k-1))]]:[]}
function frozen(v,n){
    const w=[];for(let i=0;i<n;i++)w.push(dual(v+2*i-2,v+2*i-2),tag(v+2*i));
    return w;
}
function actual(a,b,label='replay'){
    const ns=walkTo(a,b,5000,72);
    eq(ns.reduce(G,a),b);hit(label);hit('steps',ns.length);return ns;
}
function initial(max=12){
    eq(Y.build(T).root,{layer:0,row:2,column:5});
    eq(shape(T).at(-1),[[5,5,5],[]]);
    eq([2,0,1,1,0,0,0,2].reduce(G,point('H1')),H);
    checkPrefix(T);
    const a=Array.from(auxSeed,Number).reduce(G,point('F'));
    eq(a,bp(1).concat([[e(3),e(2),e(2)]]));
    for(let i=0;i<=max;i++){
        eq(G(a,i),bp(i+1));
        const t=bt(i),v=t.length-1;
        actual(bp(i+1),tailSeed(i),'background');
        eq(G(H,i),H.slice(0,2).concat(frozen(2,i)));
        const t0=F(T,i),D=shape(t0);
        checkPrefix(t0);eq(F(restore(T),i),restore(t0));
        assert.equal(t0.length,5+4*(i+1));
        for(let j=0;j<=i;j++){
            const g=5+4*j,q=g-4;
            eq(D.slice(g,g+4),[[[q,q],[]],[[g,g,g],[g]],[[g+1,g,g],[g]],[[g+2,g],[]]]);
            hit('groups');
        }
        for(let n=1;n<=6;n++){
            eq(G(tailSeed(i),n-1),t.concat(gs(v,2*i,n)));
            const b=G(H,i+1),s=2*i+3,r=G(b,n);
            eq(r,b.slice(0,-1).concat([[e(s-1,gs(s,2*i,n))]]));
            const u=shape(F(t0,n));
            for(let j=0;j<=n;j++){
                const z=5+4*i+3*j,q=4*i+1;
                eq(u.slice(z,z+3),[[[j?z-1:q,q],[]],[[z,z,z],[z]],[[z+1,z,z],[z]]]);
                hit('opened');
            }
            actual(G(bp(i+1),2),t.slice(0,-1).concat(frozen(v,n)),'rebuild');
        }
    }
}
function testPair(older,x,w,v,anc,scope){
    const y=x-v-1;
    let end=y+2;
    while(end<w.length&&w[end][0].value>=x)end++;
    const inner=w.slice(y+1,end),u=anc.get(older);
    let z=w.slice(0,end),s=scope;
    while(s!==u.scope){z=s.lift(z);s=s.outer}
    const full=z.slice(u.i+1);
    if(B.height_compare(B.to_height(inner,x),B.to_height(full,older))>=0){
        throw Error('bad order at '+[older,x]+' '+B.show(inner)+' >= '+B.show(full));
    }
    hit('order');if(scope!==u.scope)hit('nestedOrder');
}
function readB(a){
    let last;
    function parse(v,w,anc0,scope){
        const outer=!scope.outer;
        const nodes=new Map([[outer?0:v,{anc:anc0,frozen:outer,r:0}]]);
        for(let i=0;i<w.length;){
            const c=w[i],p=c[0].value,x=v+i+1;
            assert(nodes.has(p),'missing bottom parent '+p+' at '+x);
            const src=nodes.get(p),anc=new Map(src.anc);
            if(c.length===1&&!c[0].height.length){
                if(outer&&!p){revBlock(w.slice(i),x,p);last={kind:'end'};return}
                let j=i+1;while(j<w.length&&w[j][0].value>=p)j++;
                const block=revBlock(w.slice(i,j),x,p);
                last={kind:'J',block,p,x,scope};hit('J');i=j;continue;
            }
            if(isTag(w[i+1],x)){
                assert(isDual(c));const q=c[1].value;
                assert(anc.has(q),'unknown frozen parent '+q);
                for(let [k,r] of anc)if(k&&r.q===q)testPair(k,x,w,v,anc,scope);
                const h={scope,i,x,q};anc.set(x,h);
                nodes.set(x,{anc,frozen:true,r:x});
                hit('frozen');if(!outer)hit('inside');
                last={kind:'tag',h,x,p,q,scope};i+=2;continue;
            }
            let row=0;
            if(anc.has(p))assert(isDual(c)&&anc.has(c[1].value)&&c[1].value<=p);
            for(let j=0;j<c.length;j++){
                const b=c[j],z=b.value;
                if(!outer&&z===v)assert(!row&&!b.height.length);
                if(anc.has(z)){
                    assert(isDual(c)&&row<2);
                }else assert(nodes.has(z)&&!nodes.get(z).frozen,'unknown row parent '+z+' at '+x);
                last={kind:row===1&&anc.has(z)?'out':'other',p,q:z,x,scope,anc};
                if(b.height.length){
                    const next=i, lift=body=>w.slice(0,next).concat([c.slice(0,j).concat([e(z,body)])]);
                    parse(x,b.height,anc,{outer:scope,lift,v:x,w:b.height,level:scope.level+1});
                }
                row+=b.height.length?3:1;
            }
            nodes.set(x,{anc,frozen:false,r:null});i++;
        }
    }
    const w=a.slice(2);parse(1,w,new Map([[0,{x:0}]]),{v:1,w,level:0});return last;
}
function change(a,s,w){
    while(s.outer){w=s.lift(w);s=s.outer}
    return a.slice(0,2).concat(w);
}
function addReturn(a,t,prev){
    const {scope:s,x,p,q,anc}=t;
    let w=s.w.slice(0,-1);
    if(prev&&q===0)w=w.concat(relativeBlock(prev,x,p));
    else if(prev){
        const h=anc.get(q);
        const move=b=>b.map(c=>c.map(z=>e(z.value>=q?z.value+x-q:z.value,move(z.height))));
        let arr=prev;
        for(let j=0;j<h.scope.level;j++)arr=arr.at(-1).at(-1).height;
        if(h.scope.level===0)arr=arr.slice(2);
        w=w.concat([dual(p,h.q)],move(arr.slice(h.i+1)));
    }
    return change(a,s,w);
}
const seen=new Set();
function survey(a,d,path,cap,count){
    if(a.length<=2||size(a)>cap||!d)return;
    const id=B.show(a)+'/'+d;if(seen.has(id))return;seen.add(id);
    const t=readB(a);hit('words');
    if(!t||t.kind==='end')return;
    const s=t.scope;
    let prev;
    for(let n=0;n<=count;n++){
        const u=G(a,n);
        if(t.kind==='tag'){
            const k=s.w.slice(0,-1).concat([[e(t.x,gs(t.x+1,t.q,n))]]);
            eq(u,change(a,s,k));hit('activate');
        }else if(t.kind==='out'){
            eq(u,addReturn(a,t,prev));prev=u;
            if(t.q){
                hit('external');
                if(t.anc.get(t.q).scope!==s)hit('across');
                if(t.anc.get(t.q).scope.level)hit('interiorRoot');
            }else hit('base');
        }
        survey(u,d-1,path+n,cap,count);
    }
}
function main(depth=Number(process.env.DEPTH||8),cap=Number(process.env.MAX_SIZE||104),count=Number(process.env.COUNT||2)){
    initial();
    for(let j=1;j<=4;j++)survey(G(H,j),depth,String(j),cap,count);
    console.log(hits);
}
if(require.main===module)main();
module.exports={H,T,e,dual,tag,bp,bt,tailSeed,gs,frozen,actual,readB,change,addReturn,initial,survey,main,hits};
