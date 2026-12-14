/* GWC-ΦR · Graded Wire Columns, shared forests · 2026-12-14
 * Standard words are JSON arrays of exact counts. Large digits are decimal
 * strings. Row calculations use BigInt, including the inverse at fixed width.
 */
(() => {
  "use strict";
  const TOP=null, title="Limit of GWC-ΦR",texTop="\\mathrm{Limit\\ of\\ GWC-}\\Phi R";
  const WIDTH=4096, MAX_D=Number.MAX_SAFE_INTEGER-2*WIDTH-8, TABLE=65000;
  const ZERO={d:0,r:0,P:[],a:[],v:[],w:[],weights:[1n]}, TWO={...ZERO,P:[0],weights:[2n,1n]};
  const empty=x=>!x.d&&!x.P.length;
  function limit(){ throw new RangeError("GWC-ΦR 网页计算上限，请减小指标或列数"); }
  function budget(){
    const until=Date.now()+1050;
    let cells=1350000,left=12500000,checks=0;
    return (steps=1,mem=0)=>{
      left-=steps;cells-=mem;
      if(left<0||cells<0||(++checks%512===0&&Date.now()>until))limit();
    };
  }
  function nat(n){
    if(!Number.isSafeInteger(n)||n<0)throw Error("需要自然数指标");
    return n;
  }
  function seed(n){
    if(nat(n)>MAX_D)limit();
    return !n?[]:n===1?[1]:[1,n];
  }
  const canon=b=>b<=9007199254740991n?Number(b):b.toString();
  const big=s=>{if(String(s).length>2600)limit();return BigInt(s);};
  function compare(a,b){
    if(a===b)return 0;
    if(a===TOP||b===TOP)return a===TOP?1:-1;
    for(let i=0;i<Math.min(a.length,b.length);i++){
      if(a[i]===b[i])continue;
      const x=big(a[i]),y=big(b[i]);
      if(x!==y)return x<y?-1:1;
    }
    return Math.sign(a.length-b.length);
  }
  const label=a=>a===TOP?title:a.length?a.join(","):"0";
  const tex=a=>a===TOP?texTop:label(a);

  const digit=x=>canon(x.weights[0]),word=A=>A.map(digit);
  const isU=x=>x.d&&!x.r;
  const masses=new WeakMap();
  function eta(F){
    if(!F.length)return 0n;
    const m=masses.get(F);
    if(m!==undefined)return m;
    let w=0n;
    for(const x of F)w+=1n+eta(x.a);
    masses.set(F,w);
    return w;
  }
  // Controls are immutable prefixes. Freeze only the slice, share its columns.
  function snapshot(A,tick) {
    tick(A.length,A.length+2);
    return A.slice();
  }
  function seedCol(B,d){
    const prev=B.at(-1),k=isU(prev)?prev.k+1:0;
    const o=k?prev.o:B.length-1;
    return {...ZERO,d,k,o,weights:[B[o].weights[0]+BigInt(k?3:d)]};
  }
  const carrier=n=>n===1?ZERO:n===2?TWO:seedCol([ZERO],n-1);
  function node(B,P,tick,x=ZERO){
    if(!P.length)return ZERO;
    tick(P.length+1,2*P.length+8);
    let v=1n;
    const weights=new Array(P.length+1);
    weights[P.length]=v;
    for(let j=P.length-1;j>=0;j--){
      const i=P[j];
      if(!Number.isSafeInteger(i)||i<0||i>=B.length||isU(B[i]))throw Error("父项越界");
      v+=B[i].weights[j]??1n;
      weights[j]=v;
    }
    if(!x.a.length&&!x.w.length)return {...ZERO,P,weights};
    weights[0]+=eta(x.a)+(x.w.length?1n:0n);
    return {...x,P,weights};
  }
  function addMarks(x,n,tick){
    if(!n)return x.v;
    const m=x.d*n;
    tick(m+x.v.length,m+x.v.length);
    const v=x.v.slice();
    for(let j=0;j<m;j++)v.push(1+j%x.d);
    return v;
  }
  function offers(B,x,tick){
    const R=x.r+2,groups=new Map();
    function covers(f,g){
      tick(f.length+1);
      return g.every((j,i)=>j<0||f[i]===j);
    }
    function offer(t,s,f){
      const g=groups.get(t)||[];
      tick(g.length+1,4);
      if(g.some(y=>y.s>=s&&covers(y.f,f)))return;
      for(let k=g.length;k--;)
        if(s>=g[k].s&&covers(f,g[k].f))g.splice(k,1);
      g.push({t,s,f});
      groups.set(t,g);
    }
    for(const {t,s,f} of x.w){
      if(s>0)offer(t,s,f);
      if(s===R)continue;
      const v=B[t].v;
      let high=0;
      for(let i=v.length;i--;){
        tick();
        if(v[i]>high&&x.v[f[i]]>0){
          high=v[i];
          tick(v.length,v.length);
          offer(t,R,v.map((a,k)=>k<i?k:Math.abs(a)<high?f[k]:-1));
        }
      }
    }
    function cmp(y,z){
      if(y.t!==z.t)return y.t-z.t;
      if(y.s!==z.s)return y.s-z.s;
      tick(y.f.length);
      for(let i=0;i<y.f.length;i++)if(y.f[i]!==z.f[i])return y.f[i]-z.f[i];
      return 0;
    }
    return [...groups.values()].flat().sort(cmp);
  }
  function cohort(B,t,tick){
    const y=B[t];
    let id=t;
    for(const e of y.w){
      tick();
      if(e.s===y.r+2&&e.f.length===y.v.length&&e.t<id)id=e.t;
    }
    return id;
  }
  function restore(B,x,{t,s,f},tick){
    const y=B[t];
    tick(y.v.length+x.v.length+f.length,y.v.length+2*x.v.length);
    // Images in a live line are kept literally. Positions unused by every
    // transferred line can be grouped by row in this new negative suffix.
    const group=cohort(B,t,tick),live=new Set(),carry=[],unused=new Set();
    for(const e of x.w){
      if(cohort(B,e.t,tick)===group)continue;
      tick(e.f.length,e.f.length+1);
      for(const i of e.f)live.add(i);
      carry.push(e);
    }
    const v=y.v.slice(),inv=new Array(x.v.length);
    f.forEach((j,i)=>{if(j>=0)inv[j]=i;});
    for(let j=0;j<inv.length;j++){
      if(inv[j]!==undefined)continue;
      const k=Math.abs(x.v[j]);
      if(!live.has(j)){
        if(unused.has(k))continue;
        unused.add(k);
      }
      inv[j]=v.length;
      v.push(-k);
    }
    const keep=new Map();
    function add(edge){
      tick(edge.f.length+2,2*edge.f.length+8);
      const key=edge.t+"/"+edge.f.join(".");
      if(!keep.has(key)||keep.get(key).s<edge.s)keep.set(key,edge);
    }
    for(const e of y.w)add(e);
    for(const e of carry){
      tick(e.f.length,e.f.length);
      add({t:e.t,s:Math.min(e.s,s-1),f:e.f.map(i=>inv[i])});
    }
    return {...y,v,w:[...keep.values()]};
  }

  function stride(B,x,tick){
    let p=0;
    while(x.P.length===1){
      tick();
      x=B[x.P[0]];
      if(!x.d)p++;
    }
    return p;
  }
  // Append one column per next(). A true return marks the end of a block.
  // In particular, inversion need not build the unused right hand side.
  function* stream(B,x,tick,depth=0){
    if(depth>420)limit();
    const end=B.length,{d,r,P,a}=x;
    function put(y){
      if(B.length>=(depth?TABLE:WIDTH))limit();
      tick(1,2);
      B.push(y);
    }
    if(!d){
      if(!P.length)throw Error("不能从空根取正前缀");
      const p=P.at(-1),q=P.length-1,width=end-p;
      const move=(j,i)=>j>=p?j+i*width:j;
      const pivot=B[p],tail=pivot.P.slice(q);
      for(let i=1;;i++){
        const head=P.slice(0,q).map(v=>move(v,i-1)).concat(tail);
        put(node(B,head,tick,pivot));
        yield width===1;
        for(let j=p+1;j<end;j++){
          const y=B[j];
          if(isU(y))put(seedCol(B,y.d));
          else{
            tick(y.w.length,4*y.w.length);
            const z=y.w.length?{...y,w:y.w.map(e=>({...e,t:move(e.t,i)}))}:y;
            put(node(B,y.P.map(v=>move(v,i)),tick,z));
          }
          yield j+1===end;
        }
      }
    }
    if(!r){
      const {o,k}=x,F=[];
      for(let i=0;;i++){
        if(k){
          const z={d,r:k,a:snapshot(F,tick),v:[],w:[]};
          F.push(node(F,i?[i-1]:[],tick,z));
          put(node(B,i?[end+i-1]:[o,o],tick,z));
        }else if(d===2)put(node(B,Array(i+1).fill(o+i),tick));
        else put(seedCol(B,d-1));
        yield true;
      }
    }
    if(a.length){
      const last=a.at(-1),same=empty(last);
      const T=a.slice(0,-1),born=same&&T.length>0;
      tick(T.length,T.length);
      const v=born?addMarks(x,1,tick):x.v;
      const inner=same?null:stream(T,last,tick,depth+1);
      const gap=same?1:stride(B,x,tick);
      let w=x.w,identity;
      for(let i=0;;i++){
        if(!same&&(i||last.a.length)){
          for(let left=i?gap:1;left>0;left--)
            while(!inner.next().value)tick();
        }
        const z={d,r,a:same?T:snapshot(T,tick),v,w};
        put(node(B,i?[end+i-1]:P,tick,z));
        yield true;
        if(born){
          if(!identity){
            tick(v.length,v.length);
            identity=v.map((_,i)=>i);
          }
          tick(w.length+1,w.length+5);
          w=w.concat([{t:end+i,s:r+2,f:identity}]);
        }
      }
    }
    const choices=offers(B,x,tick),children=[];
    for(;;){
      const p=B.length;
      put(node(B,P,tick));
      yield choices.length===0;
      for(let j=0;j<choices.length;j++){
        const y=children[j]??=restore(B,x,choices[j],tick);
        put(node(B,[p],tick,y));
        yield j+1===choices.length;
      }
    }
  }
  function step(A,n,tick){
    tick(A.length,A.length);
    const x=A.at(-1),B=A.slice(0,-1);
    if(!x||!n||empty(x))return B;
    if(n>WIDTH)limit();
    const next=stream(B,x,tick);
    while(n>0)if(next.next().value)n--;
    return B;
  }
  // Delete whole subtrees of the flattened control at once. Every discarded
  // non-initial root of this very control adds one packet of active slots.
  function trim(B,x,w,tick,depth=0){
    if(depth>420)limit();
    const a=x.a;
    let i=0;
    while(w>0n&&i<a.length){
      tick();
      const cost=1n+eta(a[i].a);
      if(w<cost)break;
      w-=cost;i++;
    }
    tick(a.length,i+2);
    const b=a.slice(0,i);
    if(w)b.push(trim(b,a[i],w-1n,tick,depth+1));
    if(!b.length&&!x.w.length)return node(B,x.P,tick);
    let n=0;
    for(let j=Math.max(b.length,1);j<a.length;j++)if(empty(a[j]))n++;
    return node(B,x.P,tick,{...x,a:b,v:addMarks(x,n,tick)});
  }
  function leading(B,x,want,tick){
    if(want===1n)return ZERO;
    for(;;){
      tick();
      if(x.weights[0]===want)return x;
      if(x.weights[0]<want||want<1n)throw Error("非标准计数");
      if(isU(x)){
        const u=Number(want-B[x.o].weights[0]);
        if(!x.k&&u>=2)return {...x,d:u,weights:[want]};
        x=node(B,x.k?[x.o,x.o]:[x.o],tick);
        continue;
      }
      if(x.r){
        const extra=x.w.length?1n:0n;
        const base=x.weights[0]-eta(x.a)-extra;
        if(want>base)return trim(B,x,want-base-extra,tick);
        x=node(B,x.P,tick);
        continue;
      }
      let rem=x.weights[0]-want,stack=x.P.slice();
      while(rem>0n){
        tick();
        const r=stack.length-1,y=B[stack.pop()];
        if(r===0){
          x=y;
          break;
        }
        const u=y.weights[r]??1n;
        if(rem>=u)rem-=u;
        else{
          tick(y.P.length,stack.length+y.P.length);
          stack=stack.concat(y.P.slice(r));
          rem--;
        }
      }
      if(!rem)return node(B,stack,tick);
    }
  }
  function decode(a,tick=budget(),trace=null){
    if(a.length>WIDTH)limit();
    if(!a.length)return [];
    if(a[0]!==1)throw Error("非空计数序列以 1 开始");
    if(a.length===1)return [ZERO];
    if(!Number.isSafeInteger(a[1])||a[1]>MAX_D||a[1]<1)limit();
    // Start one seed higher. Keep consuming the same stream until
    // the requested digit is smaller than its next entry.
    let i=1,x=carrier(a[1]+1);
    const B=[ZERO];
    while(i<a.length){
      const w=big(a[i]);
      if(w<=0n||x.weights[0]<=w)throw Error("非标准计数，第 "+(i+1)+" 列不可达");
      if(i===a.length-1){
        B.push(leading(B,x,w,tick));
        if(trace)trace(i,x,B[i],true);
        return B;
      }
      const next=stream(B,leading(B,x,w+1n,tick),tick);
      let old=x;
      do{
        const full=next.next().value;
        const t=big(a[i]);
        if(B[i].weights[0]!==t){
          x=B.pop();
          break;
        }
        if(trace)trace(i,old,B[i],full);
        old=null;
        i++;
      }while(i<a.length);
    }
    return B;
  }
  function fs(a,n){
    nat(n);
    if(a===TOP)return seed(n);
    if(!n||!a.length||a.at(-1)===1)return a.slice(0,-1);
    if(n>WIDTH)limit();
    const tick=budget();
    return word(step(decode(a,tick),n,tick));
  }

  // Compose the affine maps only along the live right edge.
  function returnView(a,math=false){
    const base=math?tex(a):label(a);
    if(!a?.length)return base;
    const tick=budget(),gaps=[];
    let B=decode(a,tick),x=B.at(-1),p=1n,first=1n;
    while(x.a.length&&!empty(x.a.at(-1))){
      const step=stride(B,x,tick);
      gaps.push(step);
      p*=BigInt(step);
      B=x.a;
      x=B.at(-1);
      if(!x.a.length)first=0n;
    }
    if(!gaps.length)return base;
    const seq=Array.from({length:5},(_,i)=>first+BigInt(i)*p).join(", ");
    if(math)return base+"\\quad p="+gaps.join("\\cdot ")+"\\quad ("+seq+",\\ldots)";
    return base+"  ·  p="+gaps.join("×")+"  →  "+seq+", …";
  }
  function rowLabel(x,math=false){
    if(!x.d)return String(x.P.length);
    if(isU(x))return math?"U_{"+x.d+"}":"U"+x.d;
    return x.a.length?(math?"F_{"+x.a.length+"}":"F"+x.a.length):"R";
  }
  function rowView(a,math=false){
    return a===TOP||!a.length?(math?tex(a):label(a)):decode(a).map(x=>rowLabel(x,math)).join(", ");
  }
  function dotted(A,math=false){
    return A.map(x=>x.d?(math?"\\dot{"+digit(x)+"}":"·"+digit(x)):digit(x)).join(",");
  }
  const dots=(a,math=false)=>a===TOP||!a.length?(math?tex(a):label(a)):dotted(decode(a),math);
  function terms(a) {
    const out=[];
    for(let i=0;i<a.length;) {
      let j=i+1;
      while(j<a.length && a[j]!==1) j++;
      const s=a.slice(i,j).join(",");
      if(out.length && out.at(-1)[0]===s) out.at(-1)[1]++;
      else out.push([s,1]);
      i=j;
    }
    return out;
  }
  function sum(a,math=false) {
    if(a===TOP) return math?texTop:title;
    if(!a.length) return "0";
    return terms(a).map(([s,n])=>"("+s+")"+(n>1?(math?"\\cdot ":"·")+n:"")).join(" + ");
  }
  // An up arrow names a physical prefix of this forest. Other controls
  // are named once and printed as normalised local counts in the legend.
  function data(A){
    let start=-1,base=0n,length=0;
    const tick=budget(),dict=new Map();
    const D=A.map((x,i)=>{
      if(isU(x)){
        start=i+1;
        base=A[x.o].weights[0]+1n;
      }
      let note=x.P.join(","),tag="";
      if(isU(x))tag="U"+x.d;
      else if(x.r){
        if(x.a.length){
          let shared=start>=0&&start+x.a.length<=i;
          for(let k=0;shared&&k<x.a.length;k++){
            tick();
            if(x.a[k].weights[0]+base!==A[start+k].weights[0])shared=false;
          }
          if(shared)tag="↑"+(start+x.a.length-1);
          else{
            tick(x.a.length,x.a.length);
            const key=word(x.a).join(",");
            if(!dict.has(key)){
              length+=key.length+12;
              dict.set(key,dict.size+1);
            }
            tag="@"+dict.get(key);
          }
        }else tag="@0";
        note+=tag;
        if(x.v.length){
          tick(x.v.length,3*x.v.length);
          note+=";"+x.v.join(",");
        }
        for(const e of x.w){
          tick(e.f.length+1,3*e.f.length);
          note+=";"+e.t+"^"+e.s+":"+e.f.join(".");
          if(note.length>150000)limit();
        }
      }
      if(x.d)note=digit(x)+"|"+(x.r?note:tag);
      length+=note.length+2;
      if(length>150000)limit();
      return {note:"["+note+"]",tag};
    });
    D.legend=[...dict].map(([c,id])=>" / @"+id+"=("+c+")").join("");
    return D;
  }
  function listText(A){
    const notes=data(A);
    return notes.map(x=>x.note).join("")+notes.legend;
  }
  function fullView(a,g){
    if(a===TOP||!a.length)return label(a);
    try{return g(a);}
    catch(e){if(e instanceof RangeError)return label(a);throw e;}
  }
  const list=a=>fullView(a,b=>listText(decode(b)));
  function parse(raw){
    const s=String(raw).trim().replaceAll("，",",").replaceAll("；",";");
    if(s.length>160000)limit();
    if(/^(TOP|(?:Limit of )?GWC-(?:Phi|Φ)|∞)$/i.test(s))return TOP;
    if(s==="0"||s==="∅")return [];
    const tick=budget();
    if(/^S\d+(?:\[\d+\])*$/i.test(s)){
      const [n,...steps]=s.match(/\d+/g).map(Number);
      if(steps.length>WIDTH)limit();
      seed(n);
      let A=n<2?(n?[ZERO]:[]):[ZERO,carrier(n)];
      for(const i of steps){
        if(nat(i)>WIDTH&&A.length&&!empty(A.at(-1)))limit();
        A=step(A,i,tick);
      }
      return word(A);
    }
    let a=[];
    const count=v=>canon(big(v));
    const rawSeq=s.replace(/\s+/g,"");
    const form=/^(J|Phi|Φ)(?:\[(\d+),(\d+)\])?(?:\^(\d+))?\((0|1(?:,\d+)*)\)((?:\[\d+\])*)$/i.exec(rawSeq);
    if(form){
      const [,f,ds,rs,k,body,path]=form;
      if(f.toUpperCase()==="J"&&k)throw Error("J 不取迭代次数");
      const levels=f.toUpperCase()==="J"?0:Number(k??1);
      const value=phiWord(body==="0"?[]:body.split(",").map(count),Number(ds??2),Number(rs??1),levels,tick);
      if(!path)return value;
      const steps=path.match(/\d+/g).map(Number);
      if(steps.length>WIDTH)limit();
      let A=decode(value,tick);
      for(const n of steps){
        if(nat(n)>WIDTH&&A.length&&!empty(A.at(-1)))limit();
        A=step(A,n,tick);
      }
      return word(A);
    }
    const path=/^(?:\((1(?:,\d+)*)\)|(1(?:,\d+)*))((?:\[\d+\])+)$/.exec(rawSeq);
    if(path){
      const steps=path[3].match(/\d+/g).map(Number);
      if(steps.length>WIDTH)limit();
      let A=decode((path[1]||path[2]).split(",").map(count),tick);
      for(const i of steps){
        if(nat(i)>WIDTH&&A.length&&!empty(A.at(-1)))limit();
        A=step(A,i,tick);
      }
      return word(A);
    }
    if(s.startsWith("(")){
      for(const part of s.replace(/\s/g,"").split("+")){
        const m=/^\((1(?:,\d+)*)\)(?:[·×*](\d+))?$/.exec(part);
        if(!m)throw Error("分段和示例 (1,3)·2 + (1,2,4)");
        const b=m[1].split(",").map(count),n=nat(Number(m[2]||1));
        if(!n||b.lastIndexOf(1)>0)throw Error("每段只有一个 1，重复次数须为正整数");
        if(a.length+b.length*n>WIDTH)limit();
        for(let i=0;i<n;i++)a.push(...b);
      }
    }else if(s.startsWith("[")){
      const t=s.replace(/\s/g,""),temp=[];
      for(const m of t.split("/",1)[0].matchAll(/\[([^\[\]]*)\]/g)){
        if(a.length>=WIDTH)limit();
        const id=m[1].match(/^(\d+)\|/);
        if(id||!m[1]){
          const n=id?count(id[1]):1;
          a.push(n);temp.push({...ZERO,weights:[big(n)]});
        }else{
          if(!/^\d+(,\d+)*$/.test(m[1]))throw Error("请输入完整父表");
          const x=node(temp,m[1].split(",").map(Number),tick);
          temp.push(x);a.push(digit(x));
        }
      }
      if(!a.length||listText(decode(a,tick)).replaceAll(" ","")!==t)throw Error("父表与标准式不一致");
      return a;
    }else{
      const t=s.replace(/[−-]/g,"·").replace(/\s*,\s*|\s+/g,",");
      if(!/^\d+(?:,·?\d+)*$/.test(t))throw Error("请输入计数序列、分段和、父表、S4[2][3] 或 TOP");
      a=t.replaceAll("·","").split(",").map(count);
      if(t.includes("·")){
        if(dotted(decode(a,tick))!==t)throw Error("点标记与标准式不一致");
        return a;
      }
    }
    decode(a,tick);
    return a;
  }
  // A local forest sits under H as its digits plus 2. Its first Φ value
  // has a chain of prefixes. During inversion one extra prefix is emitted
  // per lost ordinary ancestor or terminal. See 列数.zh-CN.md.
  function phiWord(a,d,r,layers,tick){
    if(d<2||d>MAX_D||!Number.isSafeInteger(d)||r<1||nat(r)>WIDTH||nat(layers)>WIDTH)limit();
    if(a.length+r+1+layers>WIDTH)limit();
    if(a.length&&(a[0]!==1||a.some(x=>!big(x))))throw Error("局部森林以 1 开头，各位必须为正数");
    const H=[1,d+1,...Array(r-1).fill(4)];
    const under=digits=>H.concat(digits.map(x=>canon(big(x)+2n)));
    const src=under(a),height=[],mass=[0n],first=[1n];
    function emit(j){
      tick(1,1);
      if(first.length>=WIDTH)limit();
      first.push(first.at(-1)+1n+mass[j]);
    }
    const g=x=>x.P.length===1?height[x.P[0]]+1+Number(x.w.length>0):0;
    function trace(i,old,y,full){
      if(i<H.length)return;
      const j=i-H.length;
      height[i]=g(y);
      if(old&&j){
        const t=g(old)-height[i];
        if(!(t>=0))throw Error("父链计数异常");
        for(let k=0;k<t;k++)emit(j);
      }
      mass.push(mass.at(-1)+1n+eta(y.a));
      if(full||j===a.length-1)emit(j+1);
    }
    decode(src,tick,layers?trace:null);
    if(!layers)return src;
    let L=first;
    for(let layer=1;layer<layers;layer++){
      tick(L.length,L.length);
      const Y=[1n];
      for(const x of L)Y.push(Y.at(-1)+1n+x);
      L=Y;
    }
    if(L.length+H.length>WIDTH)limit();
    return under(L);
  }
  // For a single H followed by a nonempty forest, its maximum direct
  // controller gives the exact interval. The left tie is a strict record.
  function interval(a,fmt=0){
    const math=fmt===2,html=fmt===1;
    try{
      if(!a||a.length<3||a[1]<3)return pretty(a,fmt);
      const tick=budget(),A=decode(a,tick);
      if(!isU(A[1]))return pretty(a,fmt);
      let i=1;
      while(i<A.length&&isU(A[i]))i++;
      if(i===A.length)return pretty(a,fmt);
      let t=i;
      for(let j=i;j<A.length;j++){
        const y=A[j];
        if(!y.P.length||isU(y)||y.P.length===1&&y.P[0]<i)return pretty(a,fmt);
        const X=y.a,Y=A[t].a;
        let k=0;
        while(k<X.length&&k<Y.length&&X[k].weights[0]===Y[k].weights[0])k++;
        tick(k+1);
        if(k===Y.length&&X.length>k||k<X.length&&k<Y.length&&X[k].weights[0]>Y[k].weights[0])t=j;
      }
      const ix=A[1].d+","+(i-1),name=math?"\\Phi_{"+ix+"}":html?"Φ<sub>"+ix+"</sub>":"Φ["+ix+"]";
      const digits=A[t].a.map(digit);
      const p=digits.every(v=>v===1)?digits.length:"J("+digits.join(",")+")";
      const l=name+"("+p+")",val="J("+A.slice(i).map(x=>String(x.weights[0]-2n)).join(",")+")";
      if(t===A.length-1)return val+" = "+l;
      const u=typeof p==="number"?p+1:p+"+1",lt=html?" &lt; ":" < ";
      return l+lt+val+lt+name+"("+u+")";
    }catch(e){if(e instanceof RangeError)return math?tex(a):label(a);throw e;}
  }

  // The power view only folds sums whose absorption can be justified
  // from the controls. J(d,r)(...) denotes the full forest rank otherwise.
  function showPowers(a,fmt=0,uniform=false){
    if(a===TOP||!a.length)return fmt===2?tex(a):label(a);
    if(a.length>520)limit();
    const A=decode(a),math=fmt===2,html=fmt===1;
    const w=math?"\\omega":"ω",la=math?"\\lambda":"λ",ep=math?"\\varepsilon":"ε";
    const mu=math?"\\mu":"μ",tau=math?"\\tau":"τ",phi=math?"\\Phi":"Φ";
    const times=math?"\\cdot ":"·",timed=(x,n)=>n===1?x:x+times+n;
    const sub=(b,x)=>math?b+"_{"+x+"}":html?b+"<sub>"+x+"</sub>":b+"["+x+"]";
    const pow=(b,x)=>String(x)==="1"?b:math?"{"+b+"}^{"+x+"}":html?b+"<sup>"+x+"</sup>":b+"^("+x+")";
    const eps=b=>(math?"\\varepsilon^{+}":"ε⁺")+"("+b+")";
    const labelOf=(d,k)=>k===1?(d===2?la:sub(math?"\\Lambda":"Λ",d)):sub(mu,d+","+(k-1));
    let fuel=50000;
    const use=n=>{if((fuel-=n)<0)limit();};
    function combine(xs){
      const out=[];
      for(let i=0;i<xs.length;){
        let j=i+1;
        while(j<xs.length&&xs[j]===xs[i])j++;
        out.push(xs[i]==="1"?String(j-i):timed(xs[i],j-i));
        i=j;
      }
      return out.join(" + ");
    }
    function forest(lo,hi,head,d,k){
      const vars=d+","+k;
      const O={n:0},I={n:1},memo=new WeakMap();
      function less(F,G){
        use(1+Math.min(F.length,G.length));
        for(let i=0;i<Math.min(F.length,G.length);i++){
          const u=F[i].weights[0],v=G[i].weights[0];
          if(u!==v)return u<v;
        }
        return F.length<G.length;
      }
      function plus(x,y){
        if(!x.n&&x.n===0)return y;
        if(y.n===0)return x;
        if(x.n&&y.n)return {n:x.n+y.n};
        if(x.n)return y;
        if(x.f&&y.f&&less(x.f,y.f))return y;
        return {sum:[x,y]};
      }
      const exp=x=>x.n===0?I:x.f?x:{e:x};
      function J(F,i,j){
        use(j-i+1);
        if(memo.has(F))return memo.get(F);
        let v=O;
        const kids=Array(j-i).fill(O);
        for(let l=j-1;l>=i;l--){
          const x=F[l];
          if(x.v.length||x.w.length){
            const offset=F[i].weights[0]-1n;
            const value={local:F.slice(i,j).map(z=>String(z.weights[0]-offset)).join(",")};
            memo.set(F,value);
            return value;
          }
          const nu=x.a.length?{f:x.a,u:J(x.a,0,x.a.length)}:O;
          const t=exp(plus(nu,kids[l-i]));
          if(x.P.length!==1)v=plus(t,v);
          else {
            const b=x.P[0]-i;
            if(b<0||b>=l-i)throw Error("森林父项出界");
            kids[b]=plus(t,kids[b]);
          }
        }
        memo.set(F,v);
        return v;
      }
      const omega=x=>x.e?.n===1;
      function prettyJ(x){
        use(1);
        if(x.local!==undefined)return sub("J",vars)+"("+x.local+")";
        if(x.n!==undefined)return String(x.n);
        if(x.sum){
          const [u,v]=x.sum;
          const l=prettyJ(u),r=prettyJ(v);
          if(l===r&&u.f)return timed(l,2);
          return l+"+"+r;
        }
        if(x.e){
          let b=x,h=0;
          while(b.e){h++;b=b.e;}
          if(b.n===1&&(h>6||uniform&&h>1))return pow("e",h)+"(1)";
          return pow(w,prettyJ(x.e));
        }
        let count=0;
        while(x.f){count++;x=x.u;}
        let tail;
        if(!uniform&&x.n===1){tail=sub(ep,0);count--;}
        else if(!uniform&&x.n===2){tail=sub(ep,w);count--;}
        else if(!uniform&&omega(x)){tail=sub(tau,vars);count--;}
        else tail=prettyJ(x);
        return count?pow(sub(phi,vars),count)+"("+tail+")":tail;
      }
      const v=J(A,lo,hi);
      if(!uniform&&v.n===1)return eps(head);
      if(!uniform&&v.f&&omega(v.u))return sub(tau,vars);
      const tail=prettyJ(v);
      return sub(ep,head+"+"+tail);
    }
    function ordinary(lo,hi){
      const raw=a.slice(lo,hi).map(v=>String(BigInt(v)-BigInt(a[lo])+1n)).join(",");
      if(raw==="1,2,4")return {v:sub(ep,0),fixed:true};
      let nodes=Array(hi-lo).fill(null);
      for(let i=hi-1;i>lo;i--){
        const x=A[i];
        if(x.P.length!==1)return {v:(math?"\\mathrm{M}":"M")+"("+raw+")"};
        const j=x.P[0]-lo,ys=nodes[i-lo];
        if(j<0||j>=i-lo)throw Error("普通父项出界");
        (nodes[j]??=[]).push(ys?pow(w,combine(ys.reverse())):"1");
      }
      return {v:pow(w,combine(nodes[0].reverse()))};
    }
    function one(lo,hi){
      if(lo+1===hi)return {v:"1"};
      if(!isU(A[lo+1]))return ordinary(lo,hi);
      let i=lo+1;
      const d=A[i].d;
      while(i<hi&&isU(A[i]))i++;
      const k=i-lo-1,first=i;
      let head=labelOf(d,k);
      while(i<hi&&!(A[i].P.length===1&&A[i].P[0]===lo))i++;
      if(i>first)head=forest(first,i,head,d,k);
      const xs=[];
      while(i<hi){
        const t=i++;
        while(i<hi&&!(A[i].P.length===1&&A[i].P[0]===lo))i++;
        xs.push(one(t,i));
      }
      if(!xs.length)return {v:head,head,p:1,fixed:true};
      if(xs.every(e=>e.head===head&&e.p===1)){
        const p=xs.length+1;
        return {v:pow(head,p),head,p};
      }
      if(xs.length===1){
        const y=xs[0];
        if(y.head===head&&y.p>1){
          const arg=Number.isFinite(y.p)?pow(head,y.p-1):y.v;
          return {v:pow(head,arg),head,p:Infinity};
        }
        if(y.base===head)return {v:pow(head,y.factor),head,p:Infinity};
        if(y.fixed)return {v:head+times+y.v};
      }
      const factor=pow(w,combine(xs.map(e=>e.v)));
      return {v:head+times+factor,base:head,factor};
    }
    const parts=[];
    for(let i=0;i<A.length;){
      let j=i+1;
      while(j<A.length&&!empty(A[j]))j++;
      parts.push(one(i,j).v);i=j;
    }
    return combine(parts);
  }
  function pretty(a,k=0,uniform=false){
    try{return showPowers(a,k,uniform);}
    catch(e){if(e instanceof RangeError)return k===2?tex(a):label(a);throw e;}
  }
  const green="#118376",blue="#3779b0",orange="#bf6429",purple="#9064bc",grey="#8794a6",red="#d44a56";
  function details(A){
    const D=data(A);
    for(let i=0;i<A.length;i++){
      const x=A[i];
      D[i].row=x.P.map((j,k)=>(D[j].row[k]||0)+1);
    }
    return D;
  }
  function matrix(a){
    const A=decode(a),D=details(A);
    if(A.length>850||D.some(t=>t.row.length>140))limit();
    let s='<span style="display:inline-flex;align-items:flex-end;vertical-align:middle;white-space:nowrap;line-height:1.18;font-variant-numeric:tabular-nums">';
    for(let i=0;i<A.length;i++){
      const t=D[i],x=A[i];
      const bg=empty(x)?"rgba(119,135,153,.16)":isU(x)?"rgba(204,122,59,.13)":x.r?"rgba(74,130,206,.09)":i%2?"rgba(24,146,151,.09)":"transparent";
      s+='<span title="'+t.note+'" style="display:flex;flex-direction:column;align-items:center;background:'+bg+';padding:.1em .3em">';
      if(t.tag)s+='<span style="font-size:.85em;color:'+(x.r?blue:orange)+'">'+t.tag+'</span>';
      const body=t.row.length?t.row.slice().reverse():isU(x)?[]:[0];
      for(const v of body)s+='<span style="font-size:.9em;color:'+(v?green:grey)+'">'+v+'</span>';
      s+='<span style="border-top:1px solid currentColor;font-weight:600;padding-top:.08em">'+a[i]+'</span></span>';
    }
    return s+"</span>"+legend(D);
  }
  function legend(D){
    return D.legend?'<span style="font-size:.84em;white-space:nowrap;opacity:.85">'+D.legend+'</span>':"";
  }
  function matrixTex(a){
    if(a===TOP||!a.length||a.length>65)return tex(a);
    const A=decode(a),D=details(A),h=Math.max(1,...D.map(d=>d.row.length));
    if(h>40)return tex(a);
    const M=[];
    if(A.some(x=>x.r))M.push(D.map((t,i)=>A[i].r?rowLabel(A[i],true):""));
    for(let j=h-1;j>=0;j--)M.push(D.map((t,i)=>t.row[j]??(j?"":rowLabel(A[i],true))));
    M.push(a);
    return "\\begin{bmatrix}"+M.map(x=>x.join("&")).join("\\\\")+"\\end{bmatrix}";
  }
  function diagram(a){
    if(a===TOP||!a.length)return label(a);
    const A=decode(a),N=A.length,D=details(A);
    if(N>750)limit();
    const X=[],caps=[],rows=[],links=[],arcs=[],bar=[],elts=[],badges=[];
    let width=2,edges=0,depth=0;
    const text=(x,y,z,c="currentColor",pt=12,s="")=>'<text x="'+x+'" y="'+y+'" text-anchor="middle" font-size="'+pt+'" fill="'+c+'" '+s+'>'+z+'</text>';
    function line(d,c,w=1.2,more=""){
      return '<path d="'+d+'" fill="none" stroke="'+c+'" stroke-width="'+w+'" stroke-linejoin="round" stroke-linecap="round" '+more+'/>';
    }
    for(let i=0;i<N;i++){
      const x=A[i],t=D[i];
      const cap=t.tag;
      const half=Math.max(x.r?21:17,4.4*String(a[i]).length+5,4*cap.length+7);
      if(i&&empty(x))width+=10;
      X.push(width+half);width+=half*2;
      caps.push(cap);
      for(let k=0;k<t.row.length;k++){
        if(++edges>6500)limit();
        const st=rows[k]??={last:[],all:[],ends:new Set()};
        const j=x.P[k];
        let lane=0;
        while((st.last[lane]??-1)>j)lane++;
        st.last[lane]=i;st.ends.add(j);st.ends.add(i);
        st.all.push({j,i,lane});
      }
      for(const e of x.w){
        if(arcs.length>=650)limit();
        arcs.push({i,j:e.t,k:String(e.s),col:e.s===x.r+2?blue:e.s?red:orange});
      }
    }
    let y=0;
    for(let k=0;k<rows.length;k++){
      const r=rows[k];
      const c=[green,blue,purple][k%3];
      for(const {j,i,lane} of r.all){
        const x0=X[i]-4,x1=X[j]+4,Y=y-13-lane*7;
        const d="M"+x0+" "+(y-7)+" Q"+(x0-3)+" "+Y+" "+(x0-10)+" "+Y+" H"+(x1+10)+" Q"+(x1+3)+" "+Y+" "+x1+" "+(y-7);
        links.push('<g><title>第 '+(k+1)+' 行 · '+i+' → '+j+'</title>'+line(d,c,1.24,'opacity=".78"')+
          line("M"+x1+" "+(y-11)+"v4l4 -1",c,1.25)+'</g>');
      }
      for(const i of r.ends){
        const v=D[i].row[k]||0;
        elts.push('<g><title>'+D[i].note+'</title>'+text(X[i],y+4,v,v?c:grey,13)+'</g>');
      }
      y-=23+7*r.last.length;
    }
    const head=y+1,high=A.some(x=>x.d),base=rows.length?23:19;
    for(let i=0;i<N;i++){
      const x=A[i],t=D[i];
      const tag=caps[i]||"";
      let g=text(X[i],head,a[i],"currentColor",14,'font-weight="600"');
      if(i&&empty(x))g+=line("M"+(X[i]-20)+" "+(head-11)+" V"+(base+4),grey,1,'stroke-dasharray="3 4" opacity=".5"');
      if(tag)g+=text(X[i],base,tag,x.r?blue:orange,12);
      if(high||rows.length)g+=text(X[i],base+(high?14:0),i,grey,10);
      if(empty(x)&&rows.length&&!rows[0].ends.has(i))g+=text(X[i],4,"0",grey,13);
      bar.push('<g><title>'+t.note+'</title>'+g+'</g>');
    }
    const lanes=[];
    for(const {i,j,k,col} of arcs.sort((e,f)=>e.i-e.j-(f.i-f.j)||e.j-f.j)){
      let l=0;
      while(lanes[l]?.some(([a,b])=>j<=b&&a<=i))l++;
      (lanes[l]??=[]).push([j,i]);
      const y0=base+20,Y=base+35+25*l,u0=Math.floor((i+j-1)/2),x=(X[u0]+X[u0+1])/2;
      const d="M"+(X[i]-3)+" "+y0+" V"+(Y-7)+"q0 7 -7 7 H"+(X[j]+10)+"q-7 0 -7 -7 V"+y0;
      const u=Math.max(8,k.length*3.4+3);
      links.push('<g><title>'+i+' → '+j+' · '+k+'</title>'+line(d,col)+line("M"+X[j]+" "+(y0+4)+"l3 -4 3 4",col)+'</g>');
      badges.push('<g><title>'+i+' → '+j+' · '+k+'</title><rect x="'+(x-u)+'" y="'+(Y-9)+'" width="'+(2*u)+'" height="18" rx="9" stroke="'+col+'" fill="var(--background-color,#fafafa)"/>'+text(x,Y+3.6,k,col,10.5)+'</g>');
    }
    const bottom=arcs.length?base+27+25*lanes.length:base+(high?20:5);
    const h=bottom-head+17;
    return '<svg xmlns="http://www.w3.org/2000/svg" width="'+(width+2)/16+'em" height="'+h/16+'em" viewBox="0 '+(head-15)+' '+(width+2)+' '+h+'" role="img" aria-label="GWC-ΦR '+label(a)+'" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums">'+links.join("")+badges.join("")+elts.join("")+bar.join("")+'</svg>'+legend(D);
  }
  const notation={
    id:"graded-wire-columns-phi-return-20261214",name:"GWC-ΦR",simple_name:"GWC-ΦR",
    description:[
      "步幅显示父链上的普通祖先数及最内层收到的前五个指标。试 1,3,4[3][2][2][2][1][2][1][1][1]。没有下传指标时只列计数。",
      "输入 TOP、1,3,4[3][1]、(1,3,4)[5][2] 或 S4[2][3]。Sn 是顶端第 n 项。",
      "1,2 是 ω，1,2,4 是 ε₀，1,3 是 BMS 极限 λ。1,3,1,3 是 λ·2，1,3,2,4 是 λ²，1,3,3 是 λ 之后第一个 ε 数。",
      "取 A=1,3,4。A[1] 起每次多写 3,5,9,17,… 中下一位。换到递推视图，A[i][n] 在 i≥2 时每增一行就多作用一次 Φ。e(x)=ω^x。",
      "J(1,2) 把局部森林接在 1,3 下。Phi(1,2) 给该森林先做一次 Φ 再接入。可写 Phi[2,1]^3(1,2)[4]。Φ区间只比较局部的 J 值。",
      "幂式中 ε⁺ 取严格更大的首个 ε 数。Λ 是一类种子的极限，μ 是 Φ 的首个不动点，τ 是 Φ(ω)。M 保留普通矩阵，J 保留整片森林的局部计数。",
      "列表从 0 编号。[] 是根，普通列写各行父号。有竖线的列左侧是计数，U 是种子。↑j 指本片森林到第 j 列为止的前缀，其余控制由 @ 编号，@0 为空。",
      "分号后是位置串和各条 来源^强度:像表。上弧是普通父项，下方弧线是返回线。点列标出种子和带记录的列。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex:tex,from_display:parse},
    display_equiv:{
      "步幅":{name:"步幅",plain:a=>returnView(a),html:a=>returnView(a),latex:a=>returnView(a,true)},
      "幂式":{name:"幂式",plain:a=>pretty(a),html:a=>pretty(a,1),latex:a=>pretty(a,2)},
      "递推":{name:"递推",plain:a=>pretty(a,0,true),html:a=>pretty(a,1,true),latex:a=>pretty(a,2,true)},
      "Φ区间":{name:"Φ区间",plain:a=>interval(a),html:a=>interval(a,1),latex:a=>interval(a,2)},
      "分段和":{name:"分段和",plain:a=>sum(a),html:a=>sum(a),latex:a=>sum(a,true),from_display:parse},
      "点列":{name:"点列",plain:a=>dots(a),html:a=>dots(a),latex:a=>dots(a,true),from_display:parse},
      "行标":{name:"行标",plain:a=>rowView(a),html:a=>rowView(a),latex:a=>rowView(a,true)},
      "列表":{name:"列表",plain:list,html:list,latex:tex,from_display:parse},
      "矩阵":{name:"矩阵",plain:list,html:a=>fullView(a,matrix),latex:matrixTex,from_display:parse},
      "山脉图":{name:"山脉图",plain:list,html:a=>fullView(a,diagram),latex:matrixTex,from_display:parse}
    },
    compare,is_limit:a=>a===TOP||!!a.length&&a.at(-1)>1,
    FS:fs,FS_short:fs,FS_alter:fs,
    init:()=>[TOP,...["S6","S5","S5[2]","S5[2][3][1]","S4","S4[4]","S4[3]",
      "S4[3][3][1]","1,3,4","1,3,4[5]","1,3,4[4]","1,3,4[3]","1,3,4[3][3]",
      "1,3,4[3][2]","1,3,4[3][1]","1,3,4[2]","1,3,4[2][3]","1,3,4[2][2]",
      "1,3,4[2][1]","1,3,3","1,3,2,4,3,5","1,3,2,4,3","1,3,2,4,2,4","1,3,2,4",
      "1,3,2,3,5","1,3,2","1,3,1,3","S3","S3[5]","S3[4]","S3[3]","S3[2]","1,2,1,2","S2","S1","S0"].map(parse)]
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
