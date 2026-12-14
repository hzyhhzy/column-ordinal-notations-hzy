/* GWC-T (graded wire columns, triangular transfers) 2026-12-14.
 * ne-rewritten custom notation. Words are arrays of positive counts,
 * null is the external limit. No evaluation of ordinal ranks.
 */
(() => {
  "use strict";
  const TOP = null, title = "Limit of GWC-T";
  const WIDTH = 4096, MAX_D = Number.MAX_SAFE_INTEGER-2*WIDTH-8, CELLS = 1000000;
  function limit() { throw new RangeError("GWC-T 网页计算上限，请减小指标或列数"); }
  function budget() {
    const until = Date.now() + 1050;
    let cells = CELLS, left = 5000000, checks = 0;
    function pay(steps=1,mem=0) {
      left -= steps; cells -= mem;
      if (left < 0 || cells < 0 || (++checks % 512 === 0 && Date.now() > until)) limit();
    }
    return pay;
  }
  function nat(n) {
    if (!Number.isSafeInteger(n) || n < 0) throw Error("需要自然数指标");
    return n;
  }
  function lex(a,b) {
    for (let i=0;i<Math.min(a.length,b.length);i++) {
      if(a[i]!==b[i]) return a[i]<b[i]?-1:1;
    }
    return Math.sign(a.length-b.length);
  }
  function compare(a,b) {
    if(a===b) return 0;
    if(a===TOP || b===TOP) return a===TOP?1:-1;
    return lex(a,b);
  }
  function seed(n) {
    if(nat(n)>MAX_D) limit();
    return n===0?[]:n===1?[1]:[1,n];
  }
  function cell(h,d=0,r=0,m=-1,k=0) {
    if(!d) return {h:h+r,d:0,r:0,m:-1,k:0};
    return {h,d,r,m,k};
  }
  function digit(x) {
    const c=x.r?x.h+Math.max(2,x.d)+x.r+x.k+(x.m<0?0:2+(x.D||0)):x.h+x.d+1;
    if(!Number.isSafeInteger(c))limit();
    return c;
  }
  const word=A=>A.map(digit);
  const label=a=>a===TOP?title:a.length?a.join(","):"0";
  const texTop="\\mathrm{Limit\\ of\\ GWC-T}";
  const tex=a=>a===TOP?texTop:label(a);
  const anchor=A=>{
    let j=A.length-1;
    while(j>=0 && A[j].m>=0)j--;
    return j;
  };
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
  function step(A,n,tick,stop=Infinity) {
    const x=A.at(-1);
    if(!x||!n||!x.h)return A.slice(0,-1);
    const B=A.slice(0,-1), {h,d,r,k,m}=x;
    function put(t) {
      if(B.length>=WIDTH)limit();
      tick(1,4);B.push(t);
      return B.length>=stop;
    }
    if(!d || m<0 && k) {
      let j=B.length-1;
      while(j>=0 && (d?(B[j].m>=0 || B[j].k!==k-1):B[j].h!==h-1))j--;
      if(j<0)throw Error("缺少上一深度");
      for(let t=0;t<n;t++){
        if(put(d?B[j]:cell(h-1)))return B;
        for(let i=j+1;i<A.length-1;i++)if(put(A[i]))return B;
      }
    }else if(m<0 && r<=1){
      const a=h+r,z=d-r;
      if(put(cell(a,Math.max(0,z-1))))return B;
      for(let t=1;t<n;t++)if(put(cell(a,z,t)))return B;
    }else if(m<0){
      for(let t=0;t<n;t++){
        const c=cell(h,d,r-1,t-1);
        if(t>1)Object.assign(c,{p:0,b:0,f:0,L:t-1,F:t-1,D:t-1,live:false});
        if(put(c))return B;
      }
    }else{
      const j=anchor(B);
      if(j<0)throw Error("缺少局部根");
      const H=B.slice(j);
      if(!m){
        for(let t=1;t<=n;t++)for(const y of H)if(put({...y,k:k+t}))return B;
      }else if(m>1){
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
        const y=x.p?H[x.p]:cell(h,d,r,0,k);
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

  // Drop whole runs of the first-column path using the two distances.
  function leading(B,x,want,tick) {
    const c=digit(x);
    if(want===c)return x;
    if(want<1||want>c)throw Error("非标准计数");
    let {h,d,r,k,m}=x;
    if(r){
      const a=h+Math.max(2,d),b=a+r;
      if(want>b+k+2){
        const H=B.slice(anchor(B));
        const value=want-b-k-2;
        while(x.D>value){
          tick();
          if(x.p && value<=H[x.p].D){x=H[x.p];continue;}
          if(value>x.D-x.m)return mark(x,x.D-value,tick);
          if(!x.f)throw Error("首列距离错误");
          x=bind(H,direct(H,mark(x,x.m-1,tick),tick),x.p,tick);
        }
        if(x.D!==value)throw Error("返回位置错位");
        return x;
      }
      if(want===b+k+2)return cell(h,d,r,0,k);
      if(want>=b)return cell(h,d,r,-1,want-b);
      if(want>a)return cell(h,d,want-a);
      h++;
    }
    return want>h?cell(h,want-h-1):cell(want-1);
  }
  function decode(a,tick=budget()) {
    tick(a.length);
    if(!a.length)return [];
    if(a.length>WIDTH || a[1]>MAX_D)limit();
    if(a[0]!==1 || a.some(y=>!Number.isSafeInteger(y)||y<=0))
      throw Error("非空计数序列以 1 开始，各项为正整数");
    if(a.length===1)return [cell(0)];
    let A=[cell(0),cell(1,a[1]-1)];
    for(let i=1;i<a.length;i++){
      tick();
      const x=A[i];
      if(!x||digit(x)<a[i])throw Error("非标准计数，第 "+(i+1)+" 列不可达");
      if(digit(x)===a[i])continue;
      A.length=i;
      if(i+1===a.length){A.push(leading(A,x,a[i],tick));break;}
      A.push(leading(A,x,a[i]+1,tick));
      A=step(A,a.length-i,tick,a.length);
      if(digit(A[i])!==a[i])throw Error("GWC-T 首列恢复失败");
    }
    return A;
  }
  function fs(a,n) {
    nat(n);
    if(a===TOP)return seed(n);
    if(!n||!a.length||a.at(-1)===1)return a.slice(0,-1);
    if(n>WIDTH)limit();
    const tick=budget();
    return word(step(decode(a,tick),n,tick));
  }
  function dotted(A,math=false) {
    return A.map((x,i)=>{
      const d=String(digit(x));
      return x.m>=0||x.r>(A[i-1]?.r||0)?(math?"\\dot{"+d+"}":"·"+d):d;
    }).join(",");
  }
  const dots=(a,math=false)=>a===TOP||!a.length?(math?tex(a):label(a)):dotted(decode(a),math);
  function pairText(A){
    return A.map(x=>"["+digit(x)+(x.m>=0?","+x.m:x.r?","+(-x.r):"")+"]").join("");
  }
  const pairs=a=>a===TOP||!a.length?label(a):pairText(decode(a));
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
  function parse(raw) {
    const s=String(raw).trim().replaceAll("，",",").replaceAll("；",";");
    if(s.length>160000) limit();
    if(/^(TOP|GWC-T|Limit of GWC-T|∞)$/i.test(s)) return TOP;
    if(s==="0" || s==="∅") return [];
    const tick=budget();
    if(/^S\d+(?:\[\d+\])*$/i.test(s)) {
      const [n,...steps]=s.match(/\d+/g).map(Number);
      if(steps.length>WIDTH) limit();

      let A=n<2?(n?[cell(0)]:[]):[cell(0),cell(1,n-2)];
      seed(n);
      for(const i of steps) {
        tick(A.length);
        if(nat(i)>WIDTH && A.at(-1)?.h) limit();
        A=step(A,i,tick);
      }
      return word(A);
    }
    let a=[];
    if(s.startsWith("(")) {
      for(const part of s.replace(/\s/g,"").split("+")) {
        const m=/^\((1(?:,\d+)*)\)(?:[·×*](\d+))?$/.exec(part);
        if(!m) throw Error("分段和示例 (1,3)·2 + (1,2,4)");
        const b=m[1].split(",").map(Number), n=nat(Number(m[2]||1));
        if(!n || b.lastIndexOf(1)>0) throw Error("每段只有一个 1，重复次数须为正整数");
        if(a.length+b.length*n>WIDTH) limit();
        for(let i=0;i<n;i++) a.push(...b);
      }
    } else if(/[·−-]/.test(s) && !s.startsWith("[")) {
      const t=s.replace(/[−-]/g,"·").replace(/\s*,\s*|\s+/g,",");
      if(!/^\d+(?:,·?\d+)*$/.test(t)) throw Error("点列示例 1,3,·4,·5");
      a=t.replaceAll("·","").split(",").map(Number);

      if(dotted(decode(a,tick))!==t) throw Error("点标记与标准式不一致");
      return a;
    } else if(s.startsWith("[")) {
      const t=s.replace(/\s/g,"");
      if(/^(?:\[\d+(?:,-?\d+)?\])+$/.test(t) && t.startsWith("[1]")) {
        for(const m of t.matchAll(/\[(\d+)/g)) a.push(Number(m[1]));

        if(pairText(decode(a,tick))!==t) throw Error("列码与标准式不一致");
        return a;
      }
      for(const m of t.matchAll(/\[(\d+)\|[^\[\]]*\]/g))a.push(Number(m[1]));
      if(a.length>WIDTH)limit();
      if(!a.length || listText(decode(a,tick))!==t)throw Error("请输入展开器生成的完整列表");
      return a;
    }else{
      if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s))throw Error("请输入计数序列、分段和、列表、S4[3][5][2] 或 TOP");
      a=s.split(/[\s,]+/).map(Number);
    }
    decode(a,tick);
    return a;
  }
  function data(A) {
    let base=0,length=0;
    return A.map((x,i)=>{
      if(x.m<0)base=i;
      const z=[x.h,x.d,x.r,x.m,x.k,x.p||0,x.b||0,x.j||0,x.hold||0,x.active||0];
      while(z.length>1 && z.at(-1)===(z.length===4?-1:0))z.pop();
      let note=digit(x)+"|"+z.join(",");
      length+=note.length+2;
      if(slots(x).length){
        if(slots(x).length>60000)limit();
        const s=";"+x.v.join(",");length+=s.length;note+=s;
      }
      const marked=new Set(x.pick||[]);
      for(const [i,e] of lines(x).entries()){
        const s=";"+(marked.has(i)?"*":"")+e.t+"^"+e.s+":"+e.f.join(".");
        length+=s.length;
        if(length>150000)limit();
        note+=s;
      }
      if(length>150000)limit();
      return {note:"["+note+"]",base};
    });
  }
  const listText=A=>data(A).map(x=>x.note).join("");
  function fullView(a,g) {
    if(a===TOP||!a.length)return label(a);
    try{return g(a);}
    catch(e){if(e instanceof RangeError)return label(a);throw e;}
  }
  const list=a=>fullView(a,b=>listText(decode(b)));

  const lime="#108276",amber="#bf6429",violet="#8862bd",blue="#3779b0";
  function matrix(a) {
    const A=decode(a),N=Math.max(...A.map(c=>slots(c).length));
    if(N>105||N*A.length>24000)limit();
    const notes=data(A);
    let s='<span style="display:inline-flex;line-height:1.22;white-space:nowrap;vertical-align:middle;text-align:center;font-variant-numeric:tabular-nums">';
    function column(text,tip,bg) {
      s+='<span title="'+tip+'" style="padding:0 .34em;background:'+bg+'">'+text.join("<br>")+'</span>';
    }
    const ink=(v,c)=>'<span style="color:'+c+'">'+v+'</span>';
    column(["c","h","d","r","k","m","#","p","b","j","a","t","v",...Array.from({length:N},(_,i)=>"v"+i)],
           "计数、外深度、行数、级数、树内深度、余量、局部编号、上一个同位、上一调用、读位、基点、接收者、可见线数、位置串","transparent");
    A.forEach((t,i)=>{
      const v=slots(t),id=i-notes[i].base;
      column(["<b>"+a[i]+"</b>",t.h,t.d||"·",t.r||"·",t.k||"·",
        t.m<0?"·":ink(t.m,t.m?blue:amber),id||"·",ink(t.p||"·",lime),ink(t.b||"·",violet),t.m>0?(t.j||0):"·",ink(t.live||"·",amber),ink(t.t||"·",blue),t.m>0?(t.active||0):"·",
        ...Array.from({length:N},(_,j)=>j<v.length?ink(v[j]>0?"+"+v[j]:v[j],v[j]>0?lime:amber):"&#160;")],
        notes[i].note,!t.h?"rgba(114,136,164,.19)":i%2?"rgba(114,136,164,.065)":"transparent");
    });
    return s+"</span>";
  }
  function diagram(a) {
    const A=decode(a),D=data(A),N=A.length;
    if(N>850)limit();
    const X=[],Y=[],arcs=[],up=[],sub=[],dots=[],tree=[],paths=[];
    let max=0,w=4;
    for(let i=0;i<N;i++){
      const x=A[i],u=Math.max(34,10+9*String(a[i]).length,12+7*String(x.m).length);
      X.push(w+u/2);w+=u;max=Math.max(max,x.h+x.k);
    }
    const base=38+max*18,grey="#8492a3";
    function text(x,y,s,ink="currentColor",em=12) {
      return '<text x="'+x+'" y="'+y+'" text-anchor="middle" font-size="'+em+'" fill="'+ink+'">'+s+'</text>';
    }
    for(let i=0;i<N;i++){
      const t=A[i],o=D[i].base;
      Y[i]=base-(t.h+t.k)*18;
      const c=t.m===0?amber:t.m>0?blue:t.r?violet:lime;
      const parent=t.m>=0?(i-1):t.k?sub[t.k-1]:t.h?up[t.h-1]:-1;
      if(parent>=0)tree.push('<path d="M'+X[parent]+' '+Y[parent]+' L'+X[i]+' '+Y[i]+'" stroke="'+(t.m>=0?blue:grey)+'" opacity=".68"/>');
      if(t.m<0){up[t.h]=i;sub[t.k]=i;}
      function edge(j,k,c) {
        if(arcs.length>=700)limit();
        if(j)arcs.push({i,j:o+j,k,c});
      }
      edge(t.p,"p",lime);edge(t.b,"b",violet);
      edge(t.hold,"a",amber);
      const picked=new Set(t.pick||[]);
      for(const [i,e] of lines(t).entries())edge(e.t,(i>=(t.active||0)?"~":picked.has(i)?"*":"")+e.s,e.t===t.live?amber:e.t===t.t?"#d44a56":blue);
      dots.push('<g><title>'+D[i].note+'</title>'+text(X[i],15,a[i],"currentColor",13)+
        '<circle cx="'+X[i]+'" cy="'+Y[i]+'" r="3.5" fill="'+c+'"/>'+
        text(X[i],base+18,t.m>=0?t.m:t.r?"r"+t.r:t.d?"d"+t.d:"·",c)+
        text(X[i],base+32,t.m>=0?i-o:"",grey,10)+'</g>');
    }
    const last=[];
    for(const {i,j,k,c} of arcs.sort((a,b)=>a.j-b.j||a.i-b.i)){
      let lane=0;
      while((last[lane]??-1)>=j)lane++;
      last[lane]=i;
      const y=base+54+24*lane, x=(X[i]+X[j])/2, y0=base+37, radius=Math.max(8,4+String(k).length*3);
      const gap=Math.min(10,(X[i]-X[j])/4);
      const d="M"+(X[i]-3)+" "+y0+" V"+(y-gap)+" q0 "+gap+" -"+gap+" "+gap+" H"+(X[j]+3+gap)+" q-"+gap+" 0 -"+gap+" -"+gap+" V"+y0;
      paths.push('<g><title>'+sourcelabel(i,j,k)+'</title><path fill="none" d="'+d+'" stroke="'+c+'" stroke-width="1.2"/>'+
        '<path fill="'+c+'" d="M'+X[j]+' '+(y0+5)+'l3 -6 3 6Z"/>'+
        '<circle cx="'+x+'" cy="'+y+'" r="'+radius+'" fill="var(--background-color,#fafafa)" stroke="'+c+'"/>'+text(x,y+3.6,k,c,10.5)+'</g>');
    }
    function sourcelabel(i,j,k) { return (i+1)+" → "+(j+1)+" ("+k+")"; }
    const h=base+43+24*last.length;
    return '<svg xmlns="http://www.w3.org/2000/svg" width="'+(w+4)/16+'em" height="'+h/16+'em" viewBox="0 0 '+(w+4)+' '+h+'" style="vertical-align:middle;max-width:none" role="img" aria-label="GWC-T '+label(a)+'"><g fill="none" stroke-width="1.3">'+tree.join("")+'</g>'+paths.join("")+dots.join("")+'</svg>';
  }

  const notation={
    id:"graded-wire-columns-tri-20261214",name:"GWC-T",simple_name:"GWC-T",
    description:[
      "分级连线列，三角传参。可以输入 TOP、S3[3][5]、1,2,4,4,6,7,8,9 或 (1,3)·2 + (1,2,4)。",
      "1,2 是 ω，1,2,4 是 ε₀，1,3 是 BMS 极限 λ，1,3,1,3 是 λ·2，1,3,4 是 λ²。",
      "点列标出每个标记和上升的级。列码 [计数,余量] 在普通根上用负级数，零级省略。",
      "列表为 [计数|h,d,r,m,k,p,b,j,a,v]，省去默认的尾字段。h 外深度，d 行数，r 级数，m 余量（普通根 −1，标柱 0），k 局部深度。",
      "每个普通根之后，从 1 给本头的标记编号。p 接上个同位，b 接前一个调用，j 是读位，a 是指定基点，v 是可见线数。分号后先列有符号位置，再列各来源^强度:像表，位置从 0 数。* 是选中的线，超过 v 的线还在等待。",
      "图的顶部是计数，节点下是余量与局部编号。绿弧 p，紫弧 b，橙弧标出基点，红弧标出接收者，其他来源为蓝色。~ 表示等待中的线。大图回退到计数。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex:tex,from_display:parse},
    display_equiv:{
      "分段和":{name:"分段和",plain:a=>sum(a),html:a=>sum(a),latex:a=>sum(a,true),from_display:parse},
      "点列":{name:"点列",plain:a=>dots(a),html:a=>dots(a),latex:a=>dots(a,true),from_display:parse},
      "列码":{name:"列码",plain:pairs,html:pairs,latex:tex,from_display:parse},
      "列表":{name:"列表",plain:list,html:list,latex:tex,from_display:parse},
      "矩阵":{name:"矩阵",plain:list,html:a=>fullView(a,matrix),latex:tex,from_display:parse},
      "连线图":{name:"连线图",plain:list,html:a=>fullView(a,diagram),latex:tex,from_display:parse}
    },
    compare,is_limit:a=>a===TOP || !!a.length && a.at(-1)>1,
    FS:fs,FS_short:fs,FS_alter:fs,
    init:()=>[TOP,...["S6","S5","S4","S4[4]","S4[3]","S4[3][7]","S4[3][7][2][2][1][1]","S4[3][6]","S4[3][6][2][2][1]","S4[2]","1,3,2","1,3,1,3","S3","S3[4]","S3[3]","S3[3][10]","S3[3][10][2][2][2][1][1][2][1][1]","S3[3][6]","S3[3][5]","S3[3][4]","S3[3][3]","1,2,4,4,6,6","1,2,4,4","1,2,4","1,2,1,2","S2","S1","S0"].map(parse)]
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined" && module.exports)module.exports=notation;
})();
