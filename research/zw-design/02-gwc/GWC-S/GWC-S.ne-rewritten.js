/* GWC-S · Synchronized Graded Wire Columns · 2026-12-13. Standalone NER.
 * Records are immutable. The signature of an expression is its count word.
 * Calls share a single output column. Earlier terminal frames use a linked stack.
 */
(() => {
  "use strict";
  const TOP = null, title = "Limit of GWC-S";
  const WIDTH = 4096, MAX_D = Number.MAX_SAFE_INTEGER-2*WIDTH-8, CELLS = 1850000;
  function limit() { throw new RangeError("GWC-S 网页计算上限，请减小指标或列数"); }
  function budget(rows=Infinity) {
    const until = Date.now() + 1050;
    let cells = CELLS, left = 9000000, checks = 0;
    function pay(steps=1,mem=0) {
      left -= steps; cells -= mem;
      if (left < 0 || cells < 0 || (++checks % 512 === 0 && Date.now() > until)) limit();
    }
    pay.rows=rows; pay.uid=0; pay.cache=new WeakMap();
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
  function digit({h,d,r,g}) {
    return r?h+Math.max(2,d)+r+g:h+d+1;
  }
  const word = A => A.map(digit);
  const label = a => a===TOP?title:a.length?a.join(","):"0";
  const texTop = "\\mathrm{Limit\\ of\\ GWC-S}";
  const tex = a => a===TOP?texTop:label(a);

// Tasks within a live packet evolve independently. Their order is immaterial.
  const task=(g,v=[],w=[],wait=0)=>({g,v,w,wait});
  const save=(live,p)=>({live,p,length:(p?.length||0)+1});
  function cell(h,d=0,r=0,g=0) {
    if(!d)return {h:h+r,d:0,r:0,g:0};
    if(g>=2)return {h,d,r,g,live:[task(g)]};
    if(g===1)return {h,d,r,g,p:save([])};
    return {h,d,r,g};
  }
  function rawGrowth(x,i,prev,d,R,tick,n=1) {
    if(x.g===2)return task(2,x.v,x.w,x.wait+i);
    const steps=Math.min(n,x.g-2),len=x.v.length+steps*d;
    tick(1+len+(i?x.w.length:0),7+len*(i?2:1)+(i?x.w.length:0));
    const v=x.v.slice();
    for(let k=0;k<steps;k++)for(let j=1;j<=d;j++)v.push(j);
    if(!i)return task(x.g-steps,v,x.w);
    const edge={t:prev,s:R,f:Array.from({length:len},(_,j)=>j)};
    return task(x.g-1,v,x.w.concat([edge]));
  }
  function grow(x,i,prev,tick,n=1) {
    const d=Math.min(x.d,tick.rows);
    tick(x.live.length,x.live.length*3);
    const live=x.live.map((t,j)=>rawGrowth(t,i,prev?.live[j],d,x.r+2,tick,n));
    return {h:x.h,d:x.d,r:x.r,g:x.g-n,live,p:x.p,a:i?1:x.a};
  }
  // Only new negative slots used by other incoming wires need to be stored.
  function restore(x,t,s,cut,tick) {
    if(x.w.length===1)return task(t.g,t.v,t.w);
    tick(1+cut.length+x.v.length+t.v.length,6+x.v.length+t.v.length);
    const v=t.v.slice(),image=Array(x.v.length);
    for(let j=0;j<cut.length;j++)if(cut[j]>=0)image[cut[j]]=j;
    for(const e of x.w)if(e.t!==t) {
      tick(1+e.f.length);
      for(const q of e.f)if(image[q]===undefined)image[q]=-1;
    }
    for(let j=0;j<image.length;j++)if(image[j]===-1) {
      image[j]=v.length;
      v.push(-Math.abs(x.v[j]));
    }
    const w=[], seen=new Map();
    function add(u,a,f) {
      if(!seen.has(u))seen.set(u,new Map());
      const m=seen.get(u),last=f.at(-1),old=m.get(last);
      if(old)old.s=Math.max(old.s,a);
      else{const z={t:u,s:a,f};w.push(z);m.set(last,z)}
    }
    for(const e of t.w){tick(1,6);add(e.t,e.s,e.f)}
    for(const e of x.w)if(e.t!==t){
      tick(1+e.f.length,6+e.f.length);
      add(e.t,Math.min(e.s,s-1),e.f.map(k=>image[k]));
    }
    return task(t.g,v,w);
  }
  // A sufficient local simulation test. Only unmarked slots after the
  // common marked prefix may be folded; frozen sources must be identical.
  function covers(y,x,tick) {
    if(y.g!==x.g || y.wait!==x.wait || x.mask&~y.mask)return false;
    let p=x.v.length;
    while(p && x.v[p-1]<0)p--;
    if(y.v.length<p)return false;
    for(let i=0;i<p;i++)if(x.v[i]!==y.v[i])return false;
    tick(1+x.v.length);
    const map=[];
    for(const e of x.w) {
      let ok=false;
      next: for(const r of y.w) {
        tick();
        if(r.t!==e.t || r.s<e.s)continue;
        tick(e.f.length);
        for(let i=0;i<e.f.length;i++) {
          const j=e.f[i],k=j<p?j:map[j];
          if(k!==undefined && k!==r.f[i])continue next;
        }
        for(let i=0;i<e.f.length;i++)if(e.f[i]>=p)map[e.f[i]]=r.f[i];
        ok=true;break;
      }
      if(!ok)return false;
    }
    return true;
  }
  function call(live,R,tick) {
    const old=tick.cache.get(live);
    if(old)return old;
    const out=[],seen=new Set();
    function keep(u) {
      tick(1+u.v.length+u.w.length,u.w.length+6);
      u.mask=0;
      const edges=u.w.map(({t,s,f})=>{
        if(!tick.ids)tick.ids=new WeakMap();
        if(!tick.ids.has(t))tick.ids.set(t,++tick.uid);
        u.mask|=1<<(tick.ids.get(t)%31);
        tick(f.length);
        return tick.ids.get(t)+":"+s+":"+f.join(".");
      }).sort();
      const key=[u.g,u.wait,u.v.join(","),edges.join(";")].join("|");
      tick(key.length);
      if(seen.has(key))return;
      seen.add(key);
      if(out.length<600) {
        tick(2*out.length);
        for(const old of out)if(covers(old,u,tick))return;
        let k=0;
        for(const old of out)if(!covers(u,old,tick))out[k++]=old;
        out.length=k;
      }
      out.push(u);
    }
    for(const x of live){
      tick();
      if(x.wait){keep(task(2,x.v,x.w,x.wait-1));continue}
      for(const {t,s,f} of x.w) {
        tick();
        if(s)keep(restore(x,t,s,f,tick));
        if(s===R)continue;
        let high=0;
        for(let j=f.length-1;j>=0;j--) {
          tick();
          const k=t.v[j];
          if(k>high && x.v[f[j]]>0) {
            high=k;tick(f.length,f.length);
            const cut=t.v.map((v,i)=>i<j?i:Math.abs(v)<k?f[i]:-1);
            keep(restore(x,t,R,cut,tick));
          }
        }
        if(x.w.length===1 && s)break;
      }
    }
    tick.cache.set(live,out);
    return out;
  }
  function resume(x,tick) {
    const {h,d,r}=x, p=x.p.p, live=call(x.p.live,r+2,tick);
    if(!live.length)return p?{h,d,r,g:1,p}:null;
    let g=2;
    for(const t of live)g=Math.max(g,t.g);
    return {h,d,r,g,p,live};
  }
  function step(A,n,tick,stop=Infinity) {
    const x=A.at(-1);
    if(!x || !n || !x.h)return A.slice(0,-1);
    const B=A.slice(0,-1),{h,d,r,g}=x;
    function put(c){
      if(B.length>=WIDTH)limit();
      tick(1,1);B.push(c);
      return B.length>=stop;
    }
    if(!d) {
      let j=B.length-1;
      while(j>=0 && B[j].h!==h-1)j--;
      if(j<0)throw Error("缺少上一深度");
      for(let i=0;i<n;i++){
        if(put(cell(h-1)))return B;
        for(let k=j+1;k<A.length-1;k++)if(put(A[k]))return B;
      }
    }else if(!g && r<=1){
      const b=h+r,z=d-r;
      if(put(cell(b,Math.max(0,z-1))))return B;
      for(let i=1;i<n;i++)if(put(cell(b,z,i)))return B;
    }else if(!g){
      for(let i=0;i<n*(r-1);i++)if(put(cell(h,d,r-1,i)))return B;
    }else if(g===1){
      if(put({h,d,r,g:0,a:x.a}))return B;
      const y=resume(x,tick);
      if(y&&put(y))return B;
      for(let i=1;i<n;i++){
        if(put(cell(h,d,r)))return B;
        if(y&&put(y))return B;
      }
    }else if(g===2){
      let p=x.p;
      for(let i=0;i<n;i++){
        p=save(x.live,p);
        if(put({h,d,r,g:1,p,a:i?1:x.a}))return B;
      }
    }else{
      let prev=null;
      for(let i=0;i<n;i++){
        prev=grow(x,i,prev,tick);
        if(put(prev))return B;
      }
    }
    return B;
  }
  function leading(x,k,tick) {
    const c=digit(x);
    if(k===c)return x;
    if(k>c || k<1)throw Error("非标准计数");
    let {h,d,r,g}=x;
    const z=k-(c-g);
    if(g && z>=1) {
      if(g>2)x=grow(x,0,null,tick,g-Math.max(2,z));
      if(z===1 && x.g===2)return {h,d,r,g:1,p:save(x.live,x.p),a:x.a};
      return x;
    }
    if(g && z===0)return {h,d,r,g:0,a:x.a};
    if(r){
      const base=h+Math.max(2,d);
      if(k>base)return cell(h,d,k-base);
      h++;
    }
    return k>h?cell(h,k-h-1):cell(k-1);
  }

  function decode(a,tick) {
    tick(a.length);
    if(!a.length) return [];
    if(a.length>WIDTH || a[1]>MAX_D) limit();
    if(a[0]!==1 || a.some(x=>!Number.isSafeInteger(x)||x<1))
      throw Error("非空计数序列从 1 开始，后面为正整数");
    if(a.length===1) return [cell(0)];
    let A=[cell(0),cell(1,a[1]-1)];
    for(let i=1;i<a.length;i++) {
      tick();
      if(!A[i] || digit(A[i])<a[i])
        throw Error("非标准计数，第 "+(i+1)+" 列不可达");
      if(digit(A[i])===a[i]) continue;
      A.length=i+1;
      if(i===a.length-1) {A[i]=leading(A[i],a[i],tick);break;}
      A[i]=leading(A[i],a[i]+1,tick);
      A=step(A,a.length-i,tick,a.length);
      if(digit(A[i])!==a[i]) throw Error("GWC-S 首列恢复失败");
    }
    return A;
  }
  function fs(a,n) {
    nat(n);
    if(a===TOP) return seed(n);
    if(!n || !a.length || a.at(-1)===1) return a.slice(0,-1);
    if(n>WIDTH) limit();
    const tick=budget(a.length+1);
    return word(step(decode(a,tick),n,tick));
  }
  // A dot is either a rise to the next tier or a new growth sibling.
  function dotted(A,math=false) {
    return A.map((t,i)=>{
      const c=String(digit(t));
      const dot=t.r>(A[i-1]?.r||0) || (t.a>0 && A[i-t.a].g>0);
      return dot?(math?"\\dot{"+c+"}":"·"+c):c;
    }).join(",");
  }
  const dots=(a,math=false)=>a===TOP||!a.length?(math?tex(a):label(a)):
    dotted(decode(a,budget(a.length+1)),math);
  // Each entry stores the count, then a negative tier or a positive distance.
  function pairText(A) {
    return A.map(t=>{
      const j=t.a||-t.r;
      return "["+digit(t)+(j?","+j:"")+"]";
    }).join("");
  }
  const pairs=a=>a===TOP||!a.length?label(a):pairText(decode(a,budget(a.length+1)));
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
    if(/^(TOP|GWC-S|Limit of GWC-S|∞)$/i.test(s)) return TOP;
    if(s==="0" || s==="∅") return [];
    const tick=budget();
    if(/^S\d+(?:\[\d+\])*$/i.test(s)) {
      const [n,...steps]=s.match(/\d+/g).map(Number);
      if(steps.length>WIDTH) limit();
      tick.rows=steps.length+1;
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
      tick.rows=a.length+1;
      if(dotted(decode(a,tick))!==t) throw Error("点标记与标准式不一致");
      return a;
    } else if(s.startsWith("[")) {
      const t=s.replace(/\s/g,"");
      if(/^(?:\[\d+(?:,-?\d+)?\])+$/.test(t) && t.startsWith("[1]")) {
        for(const m of t.matchAll(/\[(\d+)/g)) a.push(Number(m[1]));
        tick.rows=a.length+1;
        if(pairText(decode(a,tick))!==t) throw Error("列码与标准式不一致");
        return a;
      }
      for(const m of t.matchAll(/\[(\d+)(?:,(\d+)(?:,(\d+),(\d+))?)?(?:;[^\[\]]*)?\]/g))
        a.push(digit(cell(...m.slice(1).map(x=>Number(x||0)))));
      if(a.length>WIDTH) limit();
      tick.rows=a.length+1;
      if(!a.length || listText(decode(a,tick))!==t) throw Error("请输入展开器生成的完整列表");
      return a;
    } else {
      if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s))
        throw Error("请输入计数序列、分段和、列表、S4[3][4][2] 或 TOP");
      a=s.split(/[\s,]+/).map(Number);
    }
    tick.rows=a.length+1;
    decode(a,tick);
    return a;
  }

function listText(A){
    return A.map(({h,d,r,g,p})=>"["+(r?[h,d,r,g]:d?[h,d]:[h]).join(",")+(p?";"+p.length:"")+"]").join("");
  }
  function fullView(a,fn){
    if(a===TOP||!a.length)return label(a);
    try{return fn(a,decode(a,budget(a.length+1)))}
    catch(e){if(e instanceof RangeError)return label(a)+" （图幅或计算超限）";throw e}
  }
  const list=a=>fullView(a,(_,A)=>listText(A));
  const teal="#098678", amber="#c06320", violet="#8068be";
  function data(A){
    const origin=new Map(),frames=new Map();
    let work=0,start=0;
    return A.map((x,i)=>{
      if(!x.h){origin.clear();frames.clear();start=i}
      const {h,d,r,g,p}=x;
      const refs=new Map();
      function add(j,s){
        if(j==null||j>=i)return;
        const k=j+"/"+s;
        if(!refs.has(k))refs.set(k,{j,s,count:0});
        refs.get(k).count++;
      }
      const live=x.live||p?.live||[];
      const hist=new Map();
      for(const t of live){
        if((work+=1+t.w.length)>110000)limit();
        const k=String(t.g)+(t.wait?"+"+t.wait:"");
        hist.set(k,(hist.get(k)||0)+1);
        for(const e of t.w)add(origin.get(e.t),e.s);
      }
      if(x.live)for(const t of live)origin.set(t,i);
      if(p){
        const saved=frames.get(p)??frames.get(p.p);
        if(saved!=null)add(saved,-1);
        if(!frames.has(p))frames.set(p,i);
      }
      const title=(i-start+1)+"　"+listText([x])+(hist.size?"　"+[...hist].map(([u,n])=>u+(n>1?" × "+n:"")).join("，"):"");
      return {title,edges:[...refs.values()],size:live.length};
    });
  }
  function matrix(a,A){
    if(A.length>1500)return label(a)+" （图幅超限）";
    const D=data(A);
    const span=(v,c="")=>'<span style="padding:.06em .32em;'+(c?"color:"+c:"")+'">'+v+'</span>';
    const col=(t,s,d)=>'<span title="'+s+'" style="display:grid;grid-auto-rows:1.42em;background:'+d+'">'+t.join("")+'</span>';
    let out='<span style="display:inline-flex;line-height:1.32;white-space:nowrap;text-align:center;font-variant-numeric:tabular-nums">';
    out+=col(["c","h","d","r","g","p","N"].map(s=>span(s)),"计数、深度、行数、级数、余量、待执行数、当前记录数","transparent");
    A.forEach(({h,d,r,g,p},i)=>{
      out+=col([span("<b>"+a[i]+"</b>"),span(h),span(d||"·"),span(r||"·",violet),span(r?g:"·",teal),
        span(p?.length||"·",amber),span(D[i].size||"·")],D[i].title,!h?"rgba(106,134,160,.18)":i%2?"rgba(106,134,160,.055)":"transparent");
    });
    return out+"</span>";
  }
  function diagram(a,A) {
    const up=Math.max(...A.map(x=>x.h)),huge=label(a)+" （图幅超限）";
    if(A.length>1100||up>450)return huge;
    const D=data(A), base=78+up*18, pos=[],last=[], strokes=[],dots=[], lanes=new Map();
    const txt=(x,y,t,c="currentColor",n=12)=>'<text x="'+x+'" y="'+y+'" fill="'+c+'" font-size="'+n+'">'+t+'</text>';
    let width=6,height=base,edgeCount=0;
    for(let i=0;i<A.length;i++){
      const {h,d,r,g,p}=A[i],b=String(r?r+"·"+g:d?"d"+d:""),k=String(p?"↑"+p.length:"");
      const w=Math.max(32,12+8*String(a[i]).length,10+7*b.length,8+7*k.length);
      const x=width+w/2, y=base-42-18*h;
      width+=w;pos.push(x);
      if(h){
        strokes.push('<path d="M'+pos[last[h-1]]+' '+(y+18)+' L'+x+' '+y+' V'+(base-42)+'" opacity=".27" stroke="currentColor"/>');
      }else if(i)strokes.push('<path d="M'+(x-w/2)+' 4 V'+base+'" stroke="currentColor" stroke-dasharray="2 3" opacity=".35"/>');
      last[h]=i;
      dots.push('<g><title>'+D[i].title+'</title><rect x="'+(x-w/2)+'" y="1" width="'+w+'" height="'+base+'" fill="transparent"/>'+
        txt(x,15,a[i],"currentColor",14)+'<circle cx="'+x+'" cy="'+y+'" r="3.7" fill="'+(r?teal:"currentColor")+'"/>'+
        txt(x,base-24,b,violet,11)+txt(x,base-9,k,amber,11)+'</g>');
      for(const e of D[i].edges){
        if(++edgeCount>1700)return huge;
        const len=i-e.j;
        if(!lanes.has(len))lanes.set(len,[]);
        lanes.get(len).push({...e,i});
      }
    }
    for(const len of [...lanes.keys()].sort((a,b)=>a-b)){
      const band=height;let lane=0,prev=-1;
      for(const {i,j,s,count} of lanes.get(len)){
        lane=prev===i?lane+1:0;prev=i;
        const x=pos[j]+3,y=pos[i]-3,u=(x+y)/2,v=band+19+17*lane;
        const t=s<0?"↑":String(s), color=s<0?amber:s===A[i].r+2?teal:violet;
        const ctrl=base+4*(v-base)/3;
        strokes.push('<path d="M'+x+' '+base+' C'+x+' '+ctrl+' '+y+' '+ctrl+' '+y+' '+base+'" stroke="'+color+'" stroke-width="1.3"'+(s<0?' stroke-dasharray="4 2"':'')+'/>'+
          '<path d="M'+(y-2.6)+' '+(base+4)+' l2.6 -4 2.6 4" stroke="'+color+'"/>');
        dots.push('<g><title>第 '+(j+1)+' 列 → 第 '+(i+1)+' 列　'+(s<0?"待执行":"强度 "+s+"　共 "+count+" 根")+'</title>'+
          '<ellipse cx="'+u+'" cy="'+v+'" rx="'+Math.max(7,3*t.length+3)+'" ry="7" fill="'+color+'"/>'+txt(u,v+4,t,"white",10)+'</g>');
        height=Math.max(height,v+7);
      }
    }
    width+=6;height+=8;
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+width+' '+height+'" width="'+width/16+'em" height="'+height/16+'em" role="img" aria-label="GWC-S '+label(a)+'" style="vertical-align:middle;max-width:none"><g fill="none" stroke-linecap="round">'+strokes.join("")+'</g><g text-anchor="middle">'+dots.join("")+'</g></svg>';
  }
  const notation={
    id:"graded-wire-columns-s-20261213",name:"GWC-S",simple_name:"GWC-S",
    description:[
      "同步版分级连线列。每次返回只写一列空位和至多一列同步结果。所有行数、级数使用同一条规则。",
      "计数串请用逗号分隔。可输入 TOP、S3[3][3][2]、1,2,4,4,5,6,7,7,6,4,4,6,5,5 或 (1,3)·2 + (1,2,4)。",
      "1,2 是 ω，1,2,4 是 ε₀，1,3 是 BMS 极限 λ，1,3,2 是 λ·ω，1,3,4 是 λ²。",
      "点列标出升入下一级或同批新副本。列码 [计数,标号] 省略零标号，负号为级数，正数为紧邻同批副本。",
      "列表 [h,d,r,g;p] 为深度、行数、级数、余量及待执行数，空字段可省。矩阵中 N 为优化后当前或下一批记录数量，悬停可查各余量和等待数。",
      "图上方是计数，点高是深度，下方为级数·余量与待执行数。弧线标强度，橙色虚线表示待执行项。相同两列同强度的线合画，悬停显示根数。"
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
    init:()=>[TOP,seed(6),seed(5),seed(4),parse("S4[3]"),parse("S4[3][4][2]"),parse("S4[3][3][2]"),
      parse("S4[2]"),parse("1,3,2"),parse("1,3,1,3"),seed(3),parse("S3[3]"),parse("12445677644655".split("").join(",")),parse("S3[3][3][2]"),parse("1,2,4"),seed(2),seed(1),[]]
  };
  if(typeof register_notation==="function") register_notation(notation);
  if(typeof module!=="undefined" && module.exports) module.exports=notation;
})();
