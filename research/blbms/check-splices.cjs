// Finite audit of the two splices. This script checks literal marked diagrams.
// Usage: node check-splices.cjs [max events including column ends] [max source matrices]
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const file = ['../../refs/column/external/BLBMS/BLBMS-v2.ne-rewritten.js',
              '../../external/BLBMS/BLBMS-v2.ne-rewritten.js']
   .map(p => path.resolve(__dirname,p)).find(p=>fs.existsSync(p));
if(!file) throw Error('BLBMS-v2.ne-rewritten.js not found');
const N = require(file);
const last = a => a[a.length - 1];
const limit = +(process.argv[2] || 36);
const count = +(process.argv[3] || 50000);
const stats = {maxEvents:limit, graphs:0, preChecks:0, columnEnd:0, ancestorRoot:0,
               otherRoot:0, pairedRoot:0, newStars:0, postChecks:0, composedPost:0,
               nonemptyPost:0, alteredBody:0, postInserted:0, special:0};
const examples = {};
const diagram = q => N.nativeDisplay(q);
const seenPost = new Set();
let current;
function note(name, data) {
    if (!(name in examples)) examples[name] = {path:current, ...data};
}

// All references point to actual heads or to arrays (a column end).
function order(q) {
    const events=[], info=new Map();
    function visit(L, visible) {
        const stack=visible.slice();
        for (const C of L) {
            const t={C, L, base:stack.length, k:events.length};
            info.set(C,t);
            events.push(C);
            stack.push(C);
            for (const e of C) {
                const x={C,R:stack[e.value],k:events.length};
                assert(x.R && x.R!==C);
                info.set(e,x);
                events.push(e);
                visit(e.height,stack);
                x.end=events.length;
            }
            t.end=events.length;
            events.push(null);
        }
    }
    visit(q,[]);
    return {events,info};
}
function decode(q) {
    const {goals}=N.inspect(q);
    return {q,G:new Map(goals),...order(q)};
}
function check(d) {
    const {goals}=N.inspect(d.q);
    for(const [e,g] of goals) assert(d.G.get(e)===g,'stale or misdirected target');
}
function route(d,e,C,onlyStars) {
    let a=e;
    while (!Array.isArray(a)) {
        if(d.info.get(a).C===C)return a;
        if(onlyStars && !a.starred)return null;
        a=d.G.get(a);
    }
    return a===C?a:null;
}
// Copy an arbitrary finite list of heads or columns with simultaneous reindexing.
function copier(s,d,base,delta,bridge=new Map()) {
    const todo=[];
    function col(C) {
        const r=[];
        bridge.set(C,r);
        for(const x of C)r.push(head(x));
        return r;
    }
    function head(e) {
        const z={value:e.value+(e.value>=base?delta:0),starred:e.starred,height:[]};
        bridge.set(e,z);
        todo.push([e,z]);
        z.height=e.height.map(col);
        return z;
    }
    function finish() {
        for (const [x,z] of todo) {
            const g=s.G.get(x);
            d.G.set(z,bridge.get(g)||g);
        }
        Object.assign(d,order(d.q));
    }
    return {head,col,finish};
}
// Rebuild the very first missing partner, then rescan from the beginning.
// This version computes matches by following fixed references directly.
function complete(d) {
    let additions=0;
    scan: while(true) {
        assert(additions<5000 && d.events.length<50000, 'test case too large');
        for (const e of d.events) {
            if (!e || Array.isArray(e)) continue;
            const {R,C}=d.info.get(e);
            const B=new Map([[R,C]]);
            let i=0;
            for(const f of C) {
                if(f===e)break;
                const target=route(d,f,R,true);
                if(target===null)continue;
                assert(target===R[i],'bad matching prefix');
                B.set(R[i++],f);
            }
            if(d.G.get(e)===(R[i]||R))continue;
            const donor=R[i];
            assert(donor && d.info.get(donor).end<=d.info.get(C).k);
            const z={value:e.value,starred:true,height:[]};
            B.set(donor,z);
            const rep=copier(d,d,e.value,d.info.get(C).base-e.value,B);
            z.height=donor.height.map(rep.col);
            C.splice(C.indexOf(e),0,z);
            d.G.set(z,donor);
            rep.finish();
            additions++;
            continue scan;
        }
        check(d);
        return additions;
    }
}
function barePrefix(q,n,keep) {
    const a=structuredClone(q);
    const {events}=order(a);
    const mark=events[n];
    function trim(h) {
        for (const C of h) {
            for(const x of C) {
                if(x===mark || trim(x.height)){
                    h.length=h.indexOf(C)+1;
                    C.length=C.indexOf(x)+1;
                    return true;
                }
            }
        }
        return false;
    }
    assert(trim(a));
    if(!keep)mark.height=[];
    mark.starred=false;
    return decode(a);
}
// §8.1. Flip the terminal star. Rebuild its *entire* height from the
// first nonstar donor, even if the assigned heights have unequal sizes.
function post(q,k) {
    const target=barePrefix(q,k,true);
    const key=diagram(target.q);
    if(seenPost.has(key))return;
    seenPost.add(key);
    const p=barePrefix(q,k,false);
    const z=p.events[k], T=p.info.get(z).C;
    let h=p.G.get(z), distance=1;
    while (h.starred){h=p.G.get(h);distance++;}
    const R=p.info.get(h).C, r=p.info.get(R).base;
    const B=new Map([[R,T],[h,z]]);
    let c=0;
    for(const f of T.slice(0,-1)){
        const g=route(p,f,R,true);
        if(g===null)continue;
        assert(g===R[c++]);
        B.set(g,f);
    }
    assert(R[c]===h);
    const rep=copier(p,p,r,p.info.get(T).base-r,B);
    z.height=h.height.map(rep.col);
    rep.finish();
    const add=complete(p);
    const actual=target.info.get(target.events[k]).end-k;
    const donor=p.info.get(h).end-p.info.get(h).k;
    if(actual!==donor){
        stats.alteredBody++;
        note('height', {target:key, donor, actual, distance, add});
    }
    assert.deepStrictEqual(p.q,target.q);
    stats.postChecks++;
    if(distance>1){stats.composedPost++;note('composed',{target:key,distance});}
    if(z.height.length)stats.nonemptyPost++;
    stats.postInserted+=add;
}
function terminal(q) {
    const Ls=[q];
    while(last(last(Ls))?.length && last(last(last(Ls))).height.length)
        Ls.push(last(last(last(Ls))).height);
    return {T:last(last(Ls)),Ls};
}
function normalize(q) {
    const a=structuredClone(q);
    let L=a;
    while(L.length && last(L).length){
        const e=last(last(L));e.starred=false;L=e.height;
    }
    return a;
}
// §8.1. Keep the original cropped source fixed, use W_j as a prefix,
// and adjoin just one original suffix. The reference builds all copies
// in reverse order before its first completion.
function pre(q) {
    const a=normalize(q);
    const {T,Ls}=terminal(a);
    if(!T)return;
    if(!T.length) {
        if(Ls.length>1)stats.special++;
        return;
    }
    const src=decode(a), v=last(T), g=src.G.get(v), R=src.info.get(v).R;
    const r=src.info.get(R).base, k=src.info.get(R).k;
    const idx=g===R?R.length:R.indexOf(g);
    const rootList=src.info.get(R).L;
    const later=rootList.slice(rootList.indexOf(R)+1);
    if(g===R)stats.columnEnd++;
    if(later.length)stats.otherRoot++;else stats.ancestorRoot++;
    if(idx>0)stats.pairedRoot++;
    T.pop();
    Object.assign(src, order(a));
    const w=decode(structuredClone(a));
    for(let j=0;j<=3;j++){
        const {T:U}=terminalAtAux(w.q,j,r,src.info.get(T).base);
        const ul=w.info.get(U);
        assert(last(ul.L)===U);
        ul.L.pop();
        const answer=N.FS(q,j);
        assert.deepStrictEqual(w.q,answer,'capping auxiliary column at '+j);
        ul.L.push(U);stats.preChecks++;
        if(j===3)break;
        const R0=w.events[k];
        const B=new Map([[R,U]]);
        for (let i=0;i<k;i++)if(src.events[i])B.set(src.events[i],w.events[i]);
        let i=0;
        for(const e of U){
            const c=route(w,e,R0,true);
            if(c!==null){
                assert(c===R0[i] && i<idx,'unmatched column crossing');
                B.set(R[i++],e);
            }
        }
        assert.equal(i,idx);
        const rep=copier(src,w,r,ul.base-r,B);
        U.push(...R.slice(idx).map(rep.head));
        ul.L.push(...later.map(rep.col));
        rep.finish();
        const add=complete(w);
        stats.newStars+=add;
        if(add && idx)note('insert',{j,add,original:diagram(q),augmented:diagram(w.q)});
    }
}
function terminalAtAux(q,j,r,t) {
    const n=t+j*(t-r);
    let base=0,L=q;
    while(base+L.length<=n){base+=L.length;L=last(last(L)).height;}
    return {T:L[n-base]};
}
function test(q,word) {
    current=word;
    const d=decode(q);
    stats.graphs++;
    pre(q);
    function visible(L){
        for(const C of L)for(const e of C){
            if(e.starred)post(q,d.info.get(e).k);
            else visible(e.height);
        }
    }
    visible(q);
}
const queue=[], visited=new Set();
function enqueue(q,word,sticky=false) {
    if(!q.length)return;
    const key=diagram(q);
    if(visited.has(key))return;
    const size=order(q).events.length;
    if(size>limit && !sticky)return;
    visited.add(key);
    queue.push([q,word]);
}
for(const word of ['31101001111110100102010','2120221121']){
    let q=N.LIMIT,p='';
    for (const c of word){p+=c;q=N.FS(q,+c);enqueue(q,p,true);}
}
for(let i=0;i<=6;i++)enqueue(N.FS(N.LIMIT,i),String(i));
for (let i=0;i<queue.length && i<count;i++){
    const [q,word]=queue[i];
    try{
        test(q,word);
        for(let j=0;j<=3;j++)enqueue(N.FS(q,j),word+j);
    }catch(err){
        console.error('Failure on path',word,diagram(q));
        throw err;
    }
}
// Second worked example of the original paper. A local diagram, not
// asserted reachable. The restored copy has two extra stars in its body.
const local=N.parse('()(1,1^(2*,2)(3),1)(2,2*,2*^(3*,3*,3)(4*,4),2)');
const localK=order(local).info.get(local[2][2]).k;
const generatedCounts={...stats};
current='constructed';
seenPost.clear();
post(local,localK);
assert.equal(stats.postInserted-generatedCounts.postInserted,2);
assert.equal(stats.alteredBody-generatedCounts.alteredBody,1);
console.log(JSON.stringify({generated:generatedCounts,local:{inserted:2},examples},null,2));
