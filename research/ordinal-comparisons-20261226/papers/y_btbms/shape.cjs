'use strict';
// Finite tests for the physical invariant of V[m]. Silent on success
// except for counts.  The proof for arbitrary terms is in reverse.zh.md.
const assert=require('node:assert/strict');
const {B,point}=require('./bridge.cjs');
const owners=Array.from({length:10000},(_,i)=>[[{value:i,height:[]},{value:i,height:[]}]]);
function shape(b,m,base=0){
    let size=0,stars=0,maxTail=0;
    for(let j=0;j<b.length;j++){
        const c=b[j],owner=base+j;
        assert(owner<owners.length);
        size++;
        let star=-1;
        for(let k=0;k<c.length;k++){
            const {value:p,height:h}=c[k];
            assert(p>=0&&p<owner);
            if(h.length)assert(h[0].length>0&&h[0][0].value===owner&&h[0][0].height.length===0);
            const a=B.compare(h,owners[owner]);
            assert(a<=0,'height above star');
            if(star>=0)assert.equal(h.length,0,'nonempty height after star');
            if(a===0){star=k;stars++;maxTail=Math.max(maxTail,c.length-k-1)}
            const s=shape(h,m,owner+1);
            size+=1+s.size;stars+=s.stars;maxTail=Math.max(s.maxTail,maxTail);
        }
    }
    assert(maxTail<=m,'bare tail exceeds bound');
    return {size,stars,maxTail};
}
function main(){
    let rng=0x3fc1df,checks=0,high=0,max=0,star=0,tail=0;
    const rand=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/2**32};
    const V=point('V');
    for(let m=0;m<=6;m++){
        const start=B.expand(V,m);
        for(let run=0;run<60;run++){
            let b=start;
            for(let i=0;i<50 && b.length;i++){
                const s=shape(b,m);
                checks++;
                if(s.stars)high++;
                max=Math.max(s.size,max);
                star=Math.max(s.stars,star);tail=Math.max(s.maxTail,tail);
                const n=s.size>130?0:Math.floor(rand()**1.45*4);
                const child=B.expand(b,n);
                assert(B.compare(child,b)<0);
                b=child;
            }
        }
    }
    console.log({checks,high,max,star,tail});
}
module.exports={shape};
if(require.main===module)main();
