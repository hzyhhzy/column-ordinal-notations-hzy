'use strict';
// Two types of tips. Test Z,22 and finite closed tails of Z,23.
// The script exercises literal J(u,omega*m+k), not formal coefficients only.
const assert=require('node:assert/strict');
const {B,Y,cmp,append,read,route,walkTo,point,E,smallJ}=require('../y_btbms/bridge.cjs');
const {cut,T,stats:raw}=require('./check_arms.cjs');
const Z=[1n,3n,8n,9n,2n,5n,13n,21n];
const L=+(process.env.MAX_COLS||18),K=+(process.env.COUNT||3),depth=+(process.env.DEPTH||6);
const stats={covered:0,edges:0,low:0,mark:0,payT:0,payU:0,seal:0,dropSeal:0,
    maxStack:0,inserted:0,duplicates:0,coexist:0,shapes:0,maxLeaves:0};
const finite=k=>smallJ(0,k);
// Every genuine Y column is retained, except a tested region of one entry at a leaf.
function local(s){
    const {layers:[D,M,...extra],root}=Y.build(s);
    assert(!extra.length);assert.deepEqual(s.slice(0,4),Z.slice(0,4));
    const d=[[]],m=[-1],a=[0],addr=[0],orig=[0];
    let endSeal=false;
    for(let j=4;j<s.length;j++){
        const row=D.parents.slice(0,D.heights[j]).map(col=>addr[col[j]]);
        assert(row.length && row.every(i=>i>=0));
        const p=row[0];assert(M.heights[j]<=1);
        const mp=M.heights[j]?addr[M.parents[0][j]]:-1;
        endSeal=false;
        if(row.length===1 && mp<0 && p>0 && m[p]>0 && m[d[p][0]]===m[p]){
            assert.equal(p,d.length-1);assert.equal(a[p],0);
            a[p]=1;endSeal=true;continue;
        }
        addr[j]=d.length;orig.push(j);
        d.push(row);m.push(mp);a.push(0);
    }
    const h=d.map(z=>z.length),x=h.length-1;
    const ctrl=!x||d[x][0]===0?null:
        {c:addr[root.column],r:root.row,l:root.layer};
    return {x,h,d,m,a,orig,endSeal,ctrl};
}
function cover(s,b){
    const G=local(s),{x,h,d,m,a,endSeal,ctrl}=G;
    const A=read(b);
    stats.covered++;
    assert.equal(x+1,b.length);
    const roots=[],mark=[],bottom=[],O=[],ord=[],key=[],last=[];
    const tip=i=>m[i]>=0&&m[m[i]]>=0,leaf=i=>tip(i)&&tip(d[i][0]);
    const cost=(g,v)=>[g,g,finite(a[v]+1),E];
    function need(v,p,u){
        stats.edges++;
        assert(route(A,v,p,u),'coverage '+s.join(',')+' '+v+'->'+p+' ['+u+'] on '+B.show(b));
    }
    for(let v=0;v<=x;v++){
        const Q=[],path=[];
        for(let z=v;z>0;){z=d[z][0];path.push(z)}
        bottom[v]=path;
        for(let r=0;r<h[v];r++){
            let p=d[v][r];assert(p<v);
            if(r)assert(!tip(p));else assert(!leaf(p));
            while(h[p]>r)p=d[p][r];
            assert.equal(h[p],r);Q.push(p);
        }
        roots[v]=Q.concat(v);mark[v]=roots[v].findLast(z=>m[z]<0);
        if(m[v]>=0){
            let p=m[v],g=tip(v)?m[p]:p;
            assert.equal(m[g],-1); assert(g>0);
            assert.equal(mark[v],g);assert.equal(Q[h[p]],p);
            if(tip(v)){
                assert.equal(h[v],h[p]+1);
                assert(d[v].slice(1).every(j=>j===p));
                if(leaf(v)){
                    let t=d[v][0];
                    assert.equal(m[t],p); assert(!leaf(t));
                    assert.equal(d[t][0],p);
                    for(let j=t+1;j<=v;j++)assert.equal(d[j][0],t);
                    need(v,v-1,cost(g,v));
                }else{
                    assert.equal(d[v][0],p);
                    for(let i=p+1;i<v;i++)assert(m[i]===p||bottom[i].some(j=>m[j]===p));
                    let n=0,k=0;
                    for(let j=v+1;j<=x && leaf(j) && d[j][0]===v;j++){
                        if(a[j]){n++;k=0}else k++;
                    }
                    stats.maxLeaves=Math.max(stats.maxLeaves,n+k);
                    ord[v]=smallJ(n,k+1);
                    if(last[p]){
                        assert(ord[v]<=ord[last[p]]);
                        if(ord[last[p]]>ord[v])stats.coexist++;
                    }
                    last[p]=v;
                }
            }
            need(v,p,[g,g]);
        }
        O[v]=Q.flatMap(p=>{
            if(m[p]<0 || tip(p))return [];
            const t=path.find(u=>m[u]===p && !leaf(u));
            return t===undefined?[]:[[p,t]];
        });
        stats.maxStack=Math.max(stats.maxStack,O[v].length);
        key[v]=[];
        for(let r=0;r<h[v];r++){
            const g=mark[Q[r]];
            let u=[g],base=h[g];
            for(const [p,t] of O[v])if(m[p]===g && h[p]<=r){
                base=h[p];u=append(u,ord[t]);
            }
            u.push(...Array(1+r-base).fill(E));
            if(r)assert(cmp(key[v].at(-1),u)<0);
            key[v].push(u);need(v,d[v][r],u);
        }
    }
    let beta=null,c;
    if(endSeal){
        assert(leaf(x)&&a[x]===1&&ctrl.c===x&&ctrl.r===0&&!ctrl.l);
        c=x-1;beta=cost(mark[x],x);
    }else if(ctrl){
        c=ctrl.c;
        beta=ctrl.l?[mark[x],smallJ(2,1),E]:key[x][ctrl.r];
        if(ctrl.l){
            assert(cmp(beta,[mark[x],mark[x]])<0);
            for(let u of key[x])assert(cmp(u,beta)<0);
        }
    }
    return {...G,beta,c,tip,leaf,O,ord};
}

function step(s,b,n,C) {
    const {ctrl,x,c,beta,leaf,tip,endSeal,O}=C;
    if(!ctrl)return [s.slice(0,-1),b.slice(0,-1)];
    if(!n&&!endSeal)return [s.slice(0,-1),b.slice(0,-1)];
    if(endSeal){
        assert.equal(x-c,1);
        n?stats.seal++:stats.dropSeal++;
    }else if(!ctrl.l){
        stats.low++;
        if(tip(c))stats.duplicates++;
    }else if(leaf(x)){
        stats.payU++;stats.inserted+=n;
        assert.equal(O[x].at(-1)[0],c);
    }else if(tip(x))stats.payT++;
    else stats.mark++;
    // A seal yields n+1 copies of the leaf, each with its shortened tail.
    return [Y.expand(s,n).result,cut(b,c,beta,n+(endSeal?1:0))];
}
function shape(n){
    const s=Y.expand(Z.concat(23n),n).result;
    const {layers:[D,M]}=Y.build(s);
    assert.equal(s.length,4+4*(n+1));
    for(let i=0;i<=n;i++){
        const g=4+4*i;
        const rows=[[i?g-1:0],[g,g],[g+1,g+1,g+1],[g+2,g+1,g+1]];
        for(let k=0;k<4;k++){
            const v=g+k;
            assert.deepEqual(D.parents.slice(0,D.heights[v]).map(a=>a[v]),rows[k]);
            assert.equal(M.heights[v],k?1:0);
            if(k)assert.equal(M.parents[0][v],k===1?g:g+1);
        }
    }
    stats.shapes++;
}
function run(){
    for(const v of [21n,22n,23n])assert.equal(Y.checkStandard(Z.concat(v)).status,'standard');
    for(let n=0;n<=7;n++)shape(n);
    const path=walkTo(point('U'),T);
    assert.equal(B.compare(path.reduce((u,k)=>B.FS(u,k),point('U')),T),0);
    const seen=new Set();
    function visit(s,b,d) {
        const C=cover(s,b);
        if(!C.x||!d)return;
        const id=s.join(',')+'@'+B.show(b)+'#'+d;
        if(seen.has(id))return;seen.add(id);
        for(let n=0;n<=(C.ctrl?K:0);n++){
            if(n && s.length-1+n*(C.x+(C.endSeal?1:0)-C.ctrl.c)>L)break;
            visit(...step(s,b,n,C),d-1);
        }
        if(d>=2 && C.ctrl&&!C.endSeal && s.at(-1)<1000n){
            let v=C.d[C.x][0];
            while(v>0&&!C.tip(v))v=C.d[v][0];
            if(!v||!C.ctrl.r&&!C.ctrl.l&&v===C.ctrl.c)return;
            let val=s[C.orig[v]]+1n,t=s;
            while(t.at(-1)>val){
                let q=Y.expand(t,1).result.slice(0,t.length);
                assert.equal(q.at(-1),t.at(-1)-1n);t=q;
            }
            const P=cover(t,b);
            assert(P.c===v&&P.ctrl.r===0&&!P.ctrl.l&&!P.endSeal);
            if(t.length-1+P.x-v<=L)visit(...step(t,b,1,P),d-2);
        }
    }
    for(let n=0;n<=K;n++){
        const s=Y.expand(Z.concat(22n),n).result;
        visit(s,B.FS(T,s.length-4),depth);
    }
    // The one-point closed tail is an actual truncated child of Z,23.
    const s=Y.expand(Z.concat(23n),1).result.slice(0,9);
    assert.equal(s[8],22n);
    visit(s,B.FS(T,4),depth);
    console.log({path:path.join(''),...stats,native:raw.native,steps:raw.steps});
}
module.exports={run,local,cover,step};
if(require.main===module)run();
