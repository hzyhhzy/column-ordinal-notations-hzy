'use strict';
// Check complete marks, their siblings, and the first two entries of a
// non-complete price. Addresses refer to one branch of the nested stack.
const {B}=require('./bridge.cjs');
const assert=require('node:assert/strict');
const L=B.parse('(0)(1^(2,1))(2)');
const bare=(x,p)=>x&&x.value===p&&x.height.length===0;
const sat=(h,p,j)=>h.length===1&&h[0].length===2&&bare(h[0][0],j)&&bare(h[0][1],p);
const stats={states:0,positive:0,crossings:0,opened:0,complete:0,strict:0,references:0,maxSiblings:0,maxDepth:0,bridges:0};
function inspect(W,m,extra=true){
    let stack=[],size=0;
    function visit(term,b,d,exceptions=-1){
        stats.maxDepth=Math.max(d,stats.maxDepth);
        let run=0;
        for(let i=0;i<term.length;i++){
            const C=term[i],j=b+i;
            size++;
            const p=C[0]?.value;
            if(d>0){
                assert(p>=b-1,'column crossing its own host by its first head');
                if(p===b-1)assert(!C[0].height.length);
            }
            const mark=C.length===1&&sat(C[0].height,p,j);
            if(mark){
                stats.complete++;
                ++run;
                assert(p>=b&&p<j,'parent is in this word');
                assert(j-p===run,'sibling interval is consecutive');
                assert(run<=m,'sibling capacity');
                stats.maxSiblings=Math.max(stats.maxSiblings,run);
            }else run=0;
            const info={mark,strong:new Set};
            stack[j]=info;
            for(let k=0;k<C.length;k++){
                const {value:q,height:h}=C[k];
                size++;
                assert(0<=q&&q<j);
                assert(!stack[q].mark||q===exceptions,'a later word reads a complete mark');
                if(d>0&&q===b-1)assert(k===0&&!h.length,'host at high cost');
                if(extra&&(k||h.length)){
                    if(info.strong.size)assert(info.strong.has(q),'second forest is not a chain');
                    info.strong.add(q);
                    for(const a of stack[q].strong)info.strong.add(a);
                }
                if(!h.length)continue;
                assert(bare(h[0][0],j),'start');
                if(!mark&&h[0].length>=2){
                    assert(h[0][1].value<C.at(-1).value,'price reached the last parent');
                    if(C.at(-1).value<q)stats.bridges++;
                    stats.strict++;
                }
                if(extra&&!mark){
                    // Additional probe, not required by the sibling lemma.
                    const probe=u=>{
                        for(let row of u)for(let a of row){
                            if(a.value<j){
                                stats.references++;
                                assert(a.value<=(h[0][1]?.value??-1),'a later address precedes the first exit in the ancestor chain');
                                assert(stack[q].strong.has(a.value),'strong path to outer address');
                            }
                            if(a.height.length)probe(a.height);
                        }
                    };
                    probe(h);
                }
                visit(h,j+1,d+1,mark?j:-1);
            }
        }
    }
    visit(W,0,0);
    stats.states++;
    return size;
}
function act(W,k){
    const d=B.tail_layer(W);
    if(k>0&&d>=0&&!B.is_special(W,d)){
        stats.positive++;
        const [l,r]=B.root_layer(W,B.root(W,d));
        if(l<d){
            stats.crossings++;
            const T=B.skip_layers(W,d-1),a=T.at(-1).at(-1);
            if(sat(a.height,a.value,B.tail(W,d)-1))stats.opened++;
        }
    }
    const u=B.expand(W,k);
    assert(B.compare(u,W)<0);
    return u;
}
function main(){
    let seed=7300518;
    const rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/2**32};
    const extra=!process.env.NO_EXTRA;
    const reps=Number(process.env.REPS||160);
    for(let m=1;m<=7;m++){
        const a=B.expand(L,m-1);
        for(let r=0;r<reps;r++){
            let W=a;
            for(let d=0;d<100&&W.length;d++){
                let c=inspect(W,m,extra);
                if(c>550)break;
                const k=c>170?0:Math.floor(rand()**1.43*(d<5?4:3));
                W=act(W,k);
            }
        }
    }
    const path='31310112000101021200102220211001010112212';
    let W=L;
    for(const ch of path){
        W=act(W,+ch);
        inspect(W,4,extra);
    }
    console.log(JSON.stringify(stats));
}
module.exports={inspect,act,sat,stats};
if(require.main===module)main();
