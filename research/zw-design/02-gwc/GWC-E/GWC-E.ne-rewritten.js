/* GWC-E · Graded Wire Columns, exponent trees · 2026-12-14
 * Standard words are JSON arrays of exact counts. Large digits are decimal
 * strings. Row calculations use BigInt, including the inverse at fixed width.
 */
(() => {
  "use strict";
  const TOP=null, title="Limit of GWC-E",texTop="\\mathrm{Limit\\ of\\ GWC-E}";
  const WIDTH=4096, MAX_D=Number.MAX_SAFE_INTEGER-2*WIDTH-8;
  const ZERO={d:0,r:0,m:-1,g:0,q:1}, TWO={...ZERO,P:[0],weights:[2n,1n]};
  const empty=x=>!(x.d||x.P);
  function limit(){ throw new RangeError("GWC-E 网页计算上限，请减小指标或列数"); }
  function budget(){
    const until=Date.now()+1050;
    let cells=1350000,left=9000000,checks=0;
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
  // g is depth. A unit carries its parent's count in q.
  // Bars, packets, and finite columns carry the nearest root count in q.
  const cell=(d,r,m,g,q)=>({d,r,m,g,q});
  const unit=(d,r,g,q)=>cell(d,r,-1,g,q);
  const bar=(d,r,g,q)=>cell(d,r,0,g,q);
  const carrier=n=>n===1?ZERO:n===2?TWO:unit(n-1,1,1,1);
  const floor=x=>x.q+x.d+2*(x.r-1)+(x.m>=0?1:0);
  function digit(x){
    if(x.P)return canon(x.weights[0]+BigInt(x.q)-1n);
    if(empty(x))return 1;
    const n=floor(x)+(x.D||0);
    if(!Number.isSafeInteger(n))limit();
    return n;
  }
  const word=A=>A.map(digit);
  function finite(B,o,P,tick,g=0,q=1){
    let v=1n;
    const weights=new Array(P.length+1);
    weights[P.length]=v;
    tick(P.length+1,2*P.length+1);
    for(let i=P.length-1;i>=0;i--){
      const j=o+P[i];
      if(j<o||j>=B.length)throw Error("父项越界");
      v+=j===o?1n:B[j].weights?.[i]??1n;
      weights[i]=v;
    }
    return {...ZERO,g,q,P,weights};
  }
  function anchor(B){
    let j=B.length-1;
    while(j>=0&&B[j].m>0)j--;
    return j;
  }
  function bottom(B,g){
    let j=B.length-1;
    while(j>=0&&B[j].g===g&&B[j].P)j--;
    return j;
  }
  function rootIndex(B,g){
    let j=B.length-1;
    while(j>=0&&(B[j].g!==g||B[j].P||B[j].m>=0))j--;
    if(j<0)throw Error("缺少树根");
    return j;
  }
  const slots=x=>x.v||[], lines=x=>x.w||[];
  // Ports are ordered. Slot images use zero-based indices.
  const base=x=>x.hold||lines(x)[0]?.t||0;
  function face(H,x,n,tick,needMap=false){
    const w=lines(x),R=x.r+2, dst=slots(x);
    for(let k=0;k<(x.active||0);k++){
      tick();
      const {t,s,f}=w[k];
      if(n--===0)return {k,t,s,f};
      if(s===R)continue;
      const src=slots(H[t]);
      let high=0;
      for(let i=src.length-1;i>=0;i--){
        tick();
        if(src[i]>high && dst[f[i]]>0){
          high=src[i];
          if(n--===0){
            if(!needMap)return {k,t,s:R};
            tick(src.length,src.length);
            return {k,t,s:R,f:src.map((a,j)=>j<i?j:Math.abs(a)<high?f[j]:-1)};
          }
        }
      }
    }
    return null;
  }
  // Index of the frozen branch the body takes after first copies.
  function chosen(H,x,tick,advance=0,map=false) {
    const w=lines(x);
    if(!w.length)return null;
    if((x.pick||[])[0]===1 && lines(H[w[0].t])[0]?.t===w[1].t) {
      const opt=face(H,x,(x.j||0)+advance,tick,map);
      if(opt?.s && H[w[1].t].m<H[opt.t].m)return opt;
    }
    return {k:0,...w[0]};
  }
  function plan(H,x,tick){
    return chosen(H,x,tick,Math.max(x.m-3,0));
  }
  function bind(H,x,p,tick) {
    if(x.m<=0)return x;
    const live=base(x), t=x.hold?plan(H,x,tick)?.t||0:0, f=t||live||x.b||0;
    let L=x.m+(H[live].L||0);
    if(t) {
      let run=x,carry=[];
      for(;;){
        tick();
        const w=lines(run);
        if(run.active) {
          const {k,t}=plan(H,run,tick);
          tick(2+w.length+carry.length);
          const item=H[t];
          for(let i=run.active;i<w.length;i++)carry.push(w[i].t);
          if(k){
            carry.push(w[0].t);
            for(const i of run.pick)carry.push(w[i].t);
          }
          carry=carry.filter(j=>H[j].m!==item.m);
          run=item;
        }else{
          if(!carry.length&&!w.length)break;
          run=H[carry[0]||w[0].t];
          carry=[];
        }
        L+=run.m;
      }
    }
    const F=L+(H[x.b||0].F||0),D=F+(H[p].D||0);
    if(!Number.isSafeInteger(D))limit();
    return {...x,p,f,L,F,D,live,t};
  }
  function transmit(H,x,tick) {
    const {k,t,s,f}=chosen(H,x,tick,0,true);
    const y=H[t], old=slots(x), w=lines(x);
    const z={...y,b:x.b,hold:x.hold};
    if(!x.active||(!k&&x.active===w.length))return z;
    tick(slots(y).length+f.length+old.length,slots(y).length+2*old.length);
    const v=slots(y).slice(),map=Array(old.length).fill(-1);
    f.forEach((j,i)=>{if(j>=0)map[j]=i;});
    for(let j=0;j<old.length;j++)if(map[j]===-1){
      map[j]=v.length;v.push(-Math.abs(old[j]));
    }
    const extra=[];
    function send(i){
      tick();
      const e=w[i];
      if(H[e.t].m!==y.m){
        tick(e.f.length,4+e.f.length);
        extra.push({t:e.t,s:Math.min(e.s,s-1),f:e.f.map(j=>map[j])});
      }
    }
    for(let i=x.active;i<w.length;i++)send(i);
    if(k){send(0);for(const i of x.pick)send(i);}
    const a=y.active||0, data=lines(y);
    tick(data.length,data.length+extra.length);
    return {...z,v,w:data.slice(0,a).concat(extra,data.slice(a))};
  }
  function direct(H,x,tick){
    if(x.t)return transmit(H,x,tick);
    return x.live?{...H[x.live],b:x.b}:H[x.f];
  }
  function mark(x,k,tick) {
    if(!k)return x;
    const wired=lines(x).length>0;
    const v=wired?slots(x).slice():[];
    const advance=Math.min(Math.max(0,x.m-3),k),born=wired?advance:Math.min(1,advance);
    tick(1+born*x.d,slots(x).length+born*x.d);
    if(!advance)return {...x,m:x.m-k,L:x.L-k,F:x.F-k,D:x.D-k};
    for(let i=0;i<born;i++)for(let j=1;j<=x.d;j++)v.push(j);
    return {...x,m:x.m-k,v,j:wired?(x.j||0)+advance:0,L:x.L-k,F:x.F-k,D:x.D-k};
  }
  function step(A,n,tick,stop=Infinity){
    const x=A.at(-1),B=A.slice(0,-1);
    if(!x||!n||empty(x))return B;
    tick(B.length);
    const {d,r,m,g,q}=x, end=B.length;
    function put(y){
      if(B.length>=WIDTH)limit();
      tick(1,5); B.push(y);
      return B.length>=stop;
    }
    if(x.P){
      const o=bottom(B,g),P=x.P,p=P.at(-1),h=P.length-1;
      if(!p&&!h){
        const b=rootIndex(B,g);
        for(let t=0;t<n;t++)for(let j=b;j<end;j++)if(put(B[j]))return B;
      }else{
        const w=end-o-p,move=(z,t)=>z>=p?z+t*w:z;
        const tail=p?B[o+p].P.slice(h):[];
        for(let t=1;t<=n;t++){
          const u=P.slice(0,h).map(z=>move(z,t-1)).concat(tail);
          if(put(finite(B,o,u,tick,g,q)))return B;
          for(let j=o+p+1;j<end;j++){
            const s=B[j].P.map(z=>move(z,t));
            if(put(finite(B,o,s,tick,g,q)))return B;
          }
        }
      }
    }else if(m<0){
      for(let i=0;i<n;i++){
        let y;
        if(r>1){
          y=cell(d,r-1,i,g-1,q);
          if(i)Object.assign(y,{p:0,b:0,f:0,L:i,F:i,D:i,live:0,t:0});
        }else if(d>2){
          const a=1+Math.floor(i/2);
          y=i%2?bar(d-1,a,g-1,q):unit(d-1,a,g,q);
        }else y=finite(B,end-1,Array(i+1).fill(i),tick,g-1,q);
        if(put(y))return B;
      }
    }else if(m===0){
      for(let i=0;i<n;i++)if(put(unit(d,r,g+1+i,q+i*(d+2*r-2))))return B;
    }else{
      const j=anchor(B);
      if(j<0)throw Error("缺少本组行首");
      const H=B.slice(j);
      if(m>1){
        const y=mark(x,1,tick);
        if(put(y)||n===1)return B;
        let f,pick;
        if(m>3){
          tick(slots(y).length,slots(y).length);
          f=slots(y).map((_,j)=>j);
          const read=face(H,x,x.j||0,tick);
          const picked=new Set(x.pick||[]);
          if(read)picked.add(read.k);
          pick=[...picked].sort((a,b)=>a-b).map(a=>a+1);
          tick(1+pick.length,pick.length);
        }
        H.push(y);
        for(let i=1;i<n;i++){
          const t=H.length-1;
          tick(1,lines(y).length+5);
          const z=m===2?{...y,b:t}:m===3?{...y,hold:t}:
             {...y,w:[{t,s:r+2,f},...lines(y)],active:1+lines(y).length,hold:0,j:0,pick};
          const c=bind(H,z,x.p,tick);
          if(put(c))return B;
          H.push(c);
        }
      }else if(!x.f){
        const y=H[x.p];
        for(let t=0;t<n;t++)if(put(y))return B;
      }else{
        const y=direct(H,x,tick);
        for(let i=0;i<n;i++){
          const c=bind(H,y,i?H.length-1:x.p,tick);
          if(put(c))return B;
          H.push(c);
        }
      }
    }
    return B;
  }

  // Move along the first copy while trimming everything to its right.
  // At a matrix row we skip a complete suffix of the pointed column.
  function leading(B,x,want,tick){
    const top=big(digit(x));
    if(top===want)return x;
    if(want<1n||want>top)throw Error("非标准计数");
    if(want===1n)return ZERO;
    for(;;){
      tick();
      if(x.P){
        if(want>BigInt(x.q)){
          const o=bottom(B,x.g);
          let rem=big(digit(x))-want,stack=x.P.slice();
          while(rem){
            tick();
            const j=stack.pop(),r=stack.length,y=B[o+j];
            const u=j===0?1n:y.weights?.[r]??1n;
            if(rem>=u)rem-=u;
            else{
              tick(y.P.length);
              stack=stack.concat(y.P.slice(r));
              rem--;
            }
          }
          return finite(B,o,stack,tick,x.g,x.q);
        }
        x=B[rootIndex(B,x.g)];
        tick(B.length);
        if(big(digit(x))===want)return x;
      }
      if(empty(x))throw Error("非法根计数");
      const {d,r,g,q}=x,w=Number(want),v=w-floor(x);
      if(v>0){
        if(x.m<=0)throw Error("无效指标");
        const H=B.slice(anchor(B));
        while(x.D>v){
          tick();
          if(x.p&&v<=H[x.p].D){x=H[x.p];continue;}
          if(v>x.D-x.m)return mark(x,x.D-v,tick);
          if(!x.f)throw Error("首列距离错误");
          x=bind(H,direct(H,mark(x,x.m-1,tick),tick),x.p,tick);
        }
        if(x.D!==v)throw Error("返回位置错位");
        return x;
      }
      // At a fixed depth, first copies alternate a unit and a bar,
      // then lower the type. Drop into the parent only at the root count.
      const h=x.m<0?g:g+1,u=w-q;
      if(u>=d){
        const s=1+Math.floor((u-d)/2);
        return (u-d)%2?bar(d,s,h-1,q):unit(d,s,h,q);
      }
      if(u>=2)return unit(u,1,h,q);
      if(u===1)return {...TWO,g:h-1,q};
      x=B[rootIndex(B,h-1)];
      tick(B.length);
      if(u===0)return x;
    }
  }
  function decode(a,tick=budget()){
    tick(a.length);
    if(!a.length)return [];
    if(a.length>WIDTH)limit();
    if(a[0]!==1)throw Error("非空计数序列以 1 开始");
    if(a.length===1)return [ZERO];
    if(!Number.isSafeInteger(a[1])||a[1]>MAX_D||a[1]<1)limit();
    let A=[ZERO,carrier(a[1]+1)];
    for(let i=1;i<a.length;i++){
      tick();
      const x=A[i],w=big(a[i]);
      if(!x||w<=0n||big(digit(x))<w)throw Error("非标准计数，第 "+(i+1)+" 列不可达");
      if(big(digit(x))===w)continue;
      A.length=i;
      if(i+1===a.length){A.push(leading(A,x,w,tick));break;}
      A.push(leading(A,x,w+1n,tick));
      A=step(A,a.length-i,tick,a.length);
      if(big(digit(A[i]))!==w)throw Error("GWC-E 首列恢复失败");
    }
    return A;
  }
  function fs(a,n){
    nat(n);
    if(a===TOP)return seed(n);
    if(!n||!a.length||a.at(-1)===1)return a.slice(0,-1);
    if(n>WIDTH)limit();
    const tick=budget();
    return word(step(decode(a,tick),n,tick));
  }
  function rowLabel(x,math=false){
    if(empty(x))return "0";
    const v=x.P?String(x.P.length):x.m<0?"U":x.m?"M"+x.m:"E";
    const s=x.P?v:math?v+"_{"+x.d+","+x.r+"}":v+"("+x.d+","+x.r+")";
    return x.g?(math?"{"+s+"}^{["+x.g+"]}":s+"·"+x.g):s;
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
  function data(A){
    let origin=0,length=0;
    return A.map((x,i)=>{
      if(empty(x))origin=i;
      let note="";
      if(x.P||empty(x)){
        if(x.g)note=digit(x)+"|"+x.g+"/";
        note+=(x.P||[]).join(",");
      }else{
        const z=[x.g,x.d,x.r,x.m,x.p||0,x.b||0,x.hold||0,x.active?lines(x)[0].t:0];
        while(z.length>4&&!z.at(-1))z.pop();
        note=digit(x)+"|"+z.join(",");
        if(slots(x).length){
          if(slots(x).length>60000)limit();
          note+=";"+x.v.join(",");
        }
        for(const e of lines(x).slice(x.active||0)){
          note+=";"+e.t+"^"+e.s+":"+e.f.join(".");
          if(note.length>150000)limit();
        }
        origin=i;
      }
      length+=note.length+2;
      if(length>150000)limit();
      return {note:"["+note+"]",origin};
    });
  }
  const listText=A=>data(A).map(x=>x.note).join("");
  function fullView(a,g){
    if(a===TOP||!a.length)return label(a);
    try{return g(a);}
    catch(e){if(e instanceof RangeError)return label(a);throw e;}
  }
  const list=a=>fullView(a,b=>listText(decode(b)));
  function parse(raw){
    const s=String(raw).trim().replaceAll("，",",").replaceAll("；",";");
    if(s.length>160000)limit();
    if(/^(TOP|GWC-E|Limit of GWC-E|∞)$/i.test(s))return TOP;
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
      let o=0;
      for(const m of t.matchAll(/\[([^\[\]]*)\]/g)){
        if(a.length>=WIDTH)limit();
        const id=m[1].match(/^(\d+)\|/);
        if(id||!m[1]){
          a.push(id?count(id[1]):1);
          o=temp.length;temp.push(ZERO);
        }else{
          if(!/^\d+(,\d+)*$/.test(m[1]))throw Error("请输入完整父表");
          const x=finite(temp,o,m[1].split(",").map(Number),tick);
          temp.push(x);a.push(digit(x));
        }
      }
      if(!a.length||listText(decode(a,tick))!==t)throw Error("父表与标准式不一致");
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
  // Exact local exponents when every available frozen source has
  // grade at most 6. Arithmetic below epsilon_0, in Cantor normal form.
  // All paths that cannot pass this test retain their J label.
  function localJ(xs,fmt){
    if(xs.length>80||xs.some(x=>x.m>7 || lines(x).length!==(x.active||0)))return null;
    for(const x of xs)for(const w of lines(x))if(xs[w.t-1]?.m>=7)return null;
    let fuel=7500;
    const end={};
    function check(n=1){if((fuel-=n)<0)throw end;}
    function cmp(a,b){
      check();
      if(a===b)return 0;
      for(let i=0;i<Math.min(a.length,b.length);i++){
        const c=cmp(a[i],b[i]);
        if(c)return c;
      }
      return a.length-b.length;
    }
    function add(a,b){
      if(!b.length)return a;
      let n=a.length;
      while(n&&cmp(a[n-1],b[0])<0)n--;
      check(n+b.length);
      return a.slice(0,n).concat(b);
    }
    const O=[],I=[O],exp=u=>[u],L=u=>exp(add(I,u));
    const math=fmt===2,html=fmt===1,om=math?"\\omega":"ω";
    function print(n){
      check(n.length+1);
      if(!n.length)return "0";
      const parts=[];
      for(let i=0;i<n.length;){
        let k=i+1;
        while(k<n.length&&cmp(n[i],n[k])===0)k++;
        if(!n[i].length)parts.push(String(k-i));
        else{
          const t=print(n[i]);
          const b=t==="1"?om:math?om+"^{"+t+"}":html?om+"<sup>"+t+"</sup>":om+"^("+t+")";
          parts.push(b+(k-i>1?(math?"\\cdot ":"·")+(k-i):""));
        }
        i=k;
      }
      return parts.join("+");
    }
    try{
      const K=[O],u=[O],h=[O],e=[O];
      let J=O;
      for(const x of xs){
        const a=base(x),f=lines(x)[0]?.t||0,p=x.p||0,b=x.b||0;
        const j=K[a];
        let y=O,z=O,l=O;
        if(x.m>=3){
          y=add(u[f],exp(Array(x.m-3).fill(O)));
          z=add(j,exp(y));
          l=add(h[b],L(z));
        }else{
          const v=x.hold&&f?add(j,exp(u[f])):j;
          if(x.m===2){
            z=a?add(v,I):O;
            l=add(h[b],L(z));
          }else if(a||b)l=add(add(h[b],a?L(v):O),I);
        }
        const w=add(e[p],exp(l));
        K.push(z);u.push(y);h.push(l);e.push(w);
        J=add(J,exp(w));
      }
      return print(J);
    }catch(err){if(err===end)return null;throw err;}
  }
  // Read each whole tree as a product. Adjacent units of one tier
  // are powers of the same base. The display is not used by FS.
  function showPowers(a,fmt=0){
    if(a===TOP||!a.length)return fmt===2?tex(a):label(a);
    const A=decode(a),math=fmt===2,html=fmt===1;
    if(A.length>650)limit();
    const w=math?"\\omega":"ω",la=math?"\\lambda":"λ",ep=math?"\\varepsilon":"ε";
    const times=math?"\\cdot ":"·",heads=[],sum=[];
    const sub=(b,x)=>math?b+"_{"+x+"}":html?b+"<sub>"+x+"</sub>":b+"["+x+"]";
    const pow=(b,x)=>x==="1"?b:math?"{"+b+"}^{"+x+"}":html?b+"<sup>"+x+"</sup>":b+"^("+x+")";
    const eps=b=>(math?"\\varepsilon^{+}":"ε⁺")+"("+b+")";
    const name=x=>x.r===1?(x.d===2?la:sub(math?"\\Lambda":"Λ",x.d)):sub(math?"\\tau":"τ",x.d+","+(x.r-1));
    const lower=(y,x,t)=>y.d<x.d||y.d===x.d&&(y.r<x.r||y.r===x.r&&y.t<t);
    function put(x,t,u){
      const s=heads.at(-1).terms;
      if(!x){s.push({matrix:u});return;}
      // Each strictly lower tier is below this base. Its product
      // on the left is absorbed, including the leading unit.
      while(s.length&&lower(s.at(-1),x,t))s.pop();
      let last=s.at(-1);
      if(!last||last.d!==x.d||last.r!==x.r||last.t!==t){
        last={d:x.d,r:x.r,t,b:t?eps(name(x)):name(x),args:[],ones:0};
        s.push(last);
      }
      if(u==="1")last.ones++;
      else{last.ones=0;last.args.push(u);}
    }
    function close(){
      const {x,terms}=heads.pop();
      const v=terms.map(y=>{
        if(y.matrix)return y.matrix;
        if(y.ones)y.args.push(String(y.ones));
        return pow(y.b,y.args.join("+"));
      }).join(times)||"1";
      if(!x.d)sum.push(v);else put(x,0,v);
    }
    for(let i=0;i<A.length;i++){
      const x=A[i];
      if(x.m<0&&!x.P){
        while(heads.length>x.g)close();
        heads.push({x,terms:[]});
      }else{
        while(heads.length>x.g+1)close();
        if(x.P){
          const digits=[1,x.weights[0]];
          while(A[i+1]?.P&&A[i+1].g===x.g)digits.push(A[++i].weights[0]);
          const s=digits.join(",");
          const val=s==="1,2"?w:s==="1,2,4"?sub(ep,0):(math?"\\mathrm{M}":"M")+"("+s+")";
          put(null,0,val);
        }else if(x.m===0)put(x,1,"1");
        else{
          const xs=[x];
          while(A[i+1]?.m>0&&A[i+1].g===x.g)xs.push(A[++i]);
          const val=localJ(xs,fmt)||sub("J",x.d+","+x.r)+"("+xs.map(t=>t.D).join(",")+")";
          put(x,1,val);
        }
      }
    }
    while(heads.length)close();
    const pieces=[];
    for(let i=0;i<sum.length;){
      let j=i+1;
      while(j<sum.length&&sum[j]===sum[i])j++;
      pieces.push(sum[i]==="1"?String(j-i):sum[i]+(j-i>1?times+(j-i):""));
      i=j;
    }
    return pieces.join(" + ");
  }
  const pretty=(a,k=0)=>{try{return showPowers(a,k);}catch(e){if(e instanceof RangeError)return k===2?tex(a):label(a);throw e;}};
  const green="#118376",blue="#3779b0",orange="#bf6429",purple="#9064bc",grey="#8794a6",red="#d44a56";
  function details(A){
    const D=data(A);
    let start=0,frame=0;
    for(let i=0;i<A.length;i++){
      const x=A[i];
      if(!x.P)start=i;
      else if(A[i-1].g!==x.g)start=i-1;
      if(x.m<=0)frame=i;
      const row=(x.P||[]).map((j,k)=>(j?(D[start+j].row[k]||0):0)+1);
      Object.assign(D[i],{start,frame,row,col:x.P?i-start:x.m>0?i-frame:0});
    }
    return D;
  }
  function matrix(a){
    const A=decode(a),D=details(A);
    if(A.length>850||D.some(t=>t.row.length>140))limit();
    let s='<span style="display:inline-flex;align-items:flex-end;vertical-align:middle;white-space:nowrap;line-height:1.18;font-variant-numeric:tabular-nums">';
    for(let i=0;i<A.length;i++){
      const t=D[i],x=A[i];
      const bg=empty(x)?"rgba(119,135,153,.16)":x.P?i%2?"rgba(24,146,151,.09)":"transparent":x.m>0?"rgba(74,130,206,.09)":"rgba(204,122,59,.13)";
      s+='<span title="'+t.note+'" style="display:flex;flex-direction:column;align-items:center;background:'+bg+';padding:.1em .3em">';
      const body=t.row.length?t.row.slice().reverse():[rowLabel(x)];
      for(const v of body)s+='<span style="font-size:.9em;color:'+(x.P?green:empty(x)?"inherit":x.m>0?blue:orange)+'">'+v+'</span>';
      s+='<span style="border-top:1px solid currentColor;font-weight:600;padding-top:.08em">'+a[i]+'</span></span>';
    }
    return s+"</span>";
  }
  function matrixTex(a){
    if(a===TOP||!a.length||a.length>65)return tex(a);
    const A=decode(a),D=details(A),h=Math.max(1,...D.map(d=>d.row.length));
    if(h>40)return tex(a);
    const M=[];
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
      const cap=x.P?"":rowLabel(x);
      const half=Math.max(x.m>0?21:17,4.4*String(a[i]).length+5,4*cap.length+7);
      if(i&&empty(x))width+=10;
      X.push(width+half);width+=half*2;
      caps.push(cap);
      for(let k=0;k<t.row.length;k++){
        if(++edges>6500)limit();
        const st=rows[k]??={last:[],all:[],ends:new Set()};
        const j=t.start+x.P[k];
        let lane=0;
        while((st.last[lane]??-1)>j)lane++;
        st.last[lane]=i;st.ends.add(j);st.ends.add(i);
        st.all.push({j,i,lane});
      }
      function edge(j,k,col){
        if(arcs.length>=750)limit();
        if(j)arcs.push({i,j:t.frame+j,k,col});
      }
      edge(x.p,"p",green);edge(x.b,"b",purple);edge(x.hold,"z",orange);
      const picked=new Set(x.pick||[]);
      for(const [h,e] of lines(x).entries()){
        const k=(h>=(x.active||0)?"~":picked.has(h)?"*":"")+e.s;
        edge(e.t,k,e.t===x.t&&x.hold?red:h===0?orange:blue);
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
      const label=x.P?t.col:high?caps[i]:0;
      let g=text(X[i],head,a[i],"currentColor",14,'font-weight="600"');
      if(i&&empty(x))g+=line("M"+(X[i]-20)+" "+(head-11)+" V"+(base+4),grey,1,'stroke-dasharray="3 4" opacity=".5"');
      g+=text(X[i],base,label,x.P?grey:empty(x)?grey:x.m>0?blue:orange,x.P?10:12);
      if(x.m>0)g+=text(X[i],base+14,t.col,grey,10);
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
    const bottom=arcs.length?base+27+25*lanes.length:base+(A.some(x=>x.m>0)?20:5);
    const h=bottom-head+17;
    return '<svg xmlns="http://www.w3.org/2000/svg" width="'+(width+2)/16+'em" height="'+h/16+'em" viewBox="0 '+(head-15)+' '+(width+2)+' '+h+'" role="img" aria-label="GWC-E '+label(a)+'" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums">'+links.join("")+badges.join("")+elts.join("")+bar.join("")+'</svg>';
  }
  const notation={
    id:"graded-wire-columns-exponent-20261214",name:"GWC-E",simple_name:"GWC-E",
    description:[
      "幂式分级连线列。输入 TOP、S3[5]、S4[2][3]、1,3,2,4,8 或 (1,3)·2 + (1,2,4)。",
      "1,2 是 ω，1,2,4 是 ε₀。1,3 是 BMS 极限 λ。1,3,1,3 是 λ·2，1,3,3 是 λ²，1,3,4 是 λ 之后的首个 ε 数。",
      "幂式中 ε⁺ 取严格更大的首个 ε 数，M 是斜 BMS 局部计数，J 是局部序数指数，下标为类型和级，参数是各标记到本组起点的步数。简单的 J 会直接化简，例如 J(1,2)=ω^(ω^ω)。",
      "点列标出高层。行标 U 是幂的根，E 开出逐层加深的 U，M 是程序。括号内为类型与级，点后为深度。",
      "列表中 [] 是根，有限行写父号 [0] 或 [计数|深度/父号]。高层写作 [计数|深度,类型,级,余量,p,b,z,f]，末尾零指针略去。",
      "p,b,z,f 依次为同位、调用、续接及前驱。分号后是正负位置及传入线的 来源^强度:像表。图上方短弧连接矩阵父项，下方圆框弧连接高层来源。* 表示选中，~ 表示等待。图太大时显示计数。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex:tex,from_display:parse},
    display_equiv:{
      "幂式":{name:"幂式",plain:a=>pretty(a),html:a=>pretty(a,1),latex:a=>pretty(a,2)},
      "分段和":{name:"分段和",plain:a=>sum(a),html:a=>sum(a),latex:a=>sum(a,true),from_display:parse},
      "点列":{name:"点列",plain:a=>dots(a),html:a=>dots(a),latex:a=>dots(a,true),from_display:parse},
      "行标":{name:"行标",plain:a=>rowView(a),html:a=>rowView(a),latex:a=>rowView(a,true)},
      "列表":{name:"列表",plain:list,html:list,latex:tex,from_display:parse},
      "矩阵":{name:"矩阵",plain:list,html:a=>fullView(a,matrix),latex:matrixTex,from_display:parse},
      "山脉图":{name:"山脉图",plain:list,html:a=>fullView(a,diagram),latex:matrixTex,from_display:parse}
    },
    compare,is_limit:a=>a===TOP||!!a.length&&a.at(-1)>1,
    FS:fs,FS_short:fs,FS_alter:fs,
    init:()=>[TOP,...["S6","S5","S5[3]","S5[2]","S4","S4[5]","S4[4]","S4[3]",
      "S4[3][9]","S4[3][9][2][2][2][1][1][2][1][1]","S4[3][4]","S4[3][2]","S4[3][1]",
      "S4[2]","S4[2][4]","S4[2][3]","S4[2][2]","S4[2][2][2]","1,3,3,4",
      "1,3,3,3","1,3,3","1,3,2,4,8","1,3,2,4","1,3,2","1,3,1,3",
      "S3","S3[5]","S3[4]","S3[3]","S3[2]","1,2,1,2","S2","S1","S0"].map(parse)]
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
