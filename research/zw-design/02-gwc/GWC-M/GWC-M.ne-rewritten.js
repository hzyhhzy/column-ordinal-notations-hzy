/* GWC-M · Graded Wire Columns, matrix returns 2026-12-13.
 * NER custom notation, no imports. Expressions are exact count words or null.
 * All siblings in a growth batch share one marked word. The last bar of a local matrix releases its returns.
 * The UI limits below never turn an unfinished prefix into a complete result.
 */
(() => {
  "use strict";
  const TOP = null, title = "Limit of GWC-M";
  const WIDTH = 4096, MAX_D = Number.MAX_SAFE_INTEGER-2*WIDTH-8, CELLS = 1000000;
  function limit() { throw new RangeError("GWC-M 网页计算上限，请减小指标或列数"); }
  function budget(rows=Infinity) {
    const until = Date.now() + 1050;
    let cells = CELLS, left = 5000000, checks = 0;
    function pay(steps=1,mem=0) {
      left -= steps; cells -= mem;
      if (left < 0 || cells < 0 || (++checks % 512 === 0 && Date.now() > until)) limit();
    }
    pay.rows=rows;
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
  function cell(h,d=0,r=0,g=0) {
    if(!d) return {h:h+r,d:0,r:0,g:0};
    return {h,d,r,g};
  }
  function digit({h,d,r,g,k=0}) {
    return r?h+Math.max(2,d)+r+Math.abs(g)+k:h+d+1;
  }
  const word = A => A.map(digit);
  const label = a => a===TOP?title:a.length?a.join(","):"0";
  const texTop = "\\mathrm{Limit\\ of\\ GWC-M}";
  const tex = a => a===TOP?texTop:label(a);

  const slots=t=>t.v||[];
  // One wire at a time. Equal options are written just once.
  function options(A,tick) {
    const x=A.at(-1), R=x.r+2, end=slots(x), out=[];
    const pos=new Map(A.map((t,i)=>[t,i]));
    for(let e=x.w;e;e=e.next) {
      const {t,s,f}=e, v=slots(t);
      tick(1,5);
      if(t.g===1) {
        tick(s?1:v.length);
        if(s || v.some((k,i)=>k>0 && end[f[i]]>0)) out.push({t,s:0,f:[]});
        continue;
      }
      if(s) out.push({t,s,f});
      if(s===R) continue;
      let high=0;
      for(let i=v.length-1;i>=0;i--) {
        tick();
        if(v[i]>high && end[f[i]]>0) {
          high=v[i];
          tick(v.length,4+v.length);
          const cut=v.map((k,j)=>j<i?j:Math.abs(k)<high?f[j]:-1);
          out.push({t,s:R,f:cut});
        }
      }
    }
    function cmp(a,b) {
      tick(1+(a.t===b.t?a.f.length:0));
      return pos.get(a.t)-pos.get(b.t) || a.s-b.s || lex(a.f,b.f);
    }
    out.sort(cmp);
    return out.filter((a,i)=>!i || cmp(a,out[i-1])!==0);
  }
  function glue(x,{t,s,f},tick) {
    if(!s) return {h:t.h,d:t.d,r:t.r,g:t.g,v:t.v,w:t.w};
    const from=slots(x);
    tick(from.length+slots(t).length+f.length,2*from.length+slots(t).length);
    const v=slots(t).slice(), inv=Array(from.length).fill(-1);
    f.forEach((j,i)=>{if(j>=0) inv[j]=i;});
    for(let j=0;j<from.length;j++) if(inv[j]<0) {
      inv[j]=v.length;
      v.push(-Math.abs(from[j]));
    }
    const seen=new Map();
    let w=null;
    function add(u,a,b) {
      tick(1+b.length,5+b.length);
      if(!seen.has(u)) seen.set(u,new Map());
      // For one source the last image determines the whole injection.
      const T=seen.get(u), key=b.at(-1), prev=T.get(key);
      if(prev) prev.s=Math.max(prev.s,a);
      else { w={t:u,s:a,f:b,next:w}; T.set(key,w); }
    }
    for(let e=t.w;e;e=e.next) add(e.t,e.s,e.f);
    for(let e=x.w;e;e=e.next) if(e.t!==t && e.t.g>1) add(e.t,Math.min(e.s,s-1),e.f.map(j=>inv[j]));
    return {h:t.h,d:t.d,r:t.r,g:t.g,v,w};
  }
  // A return column is never a new source until it grows. Materialize only
  // when the column is actually expanded or the full wiring is displayed.
  function pending(x,opt,tick) {
    const {d,r,g}=opt.t;
    let y;
    const read=()=>y??=glue(x,opt,tick);
    return {h:x.h,k:(x.k||0)+1,d,r,g,get v(){return read().v;},get w(){return read().w;}};
  }

  function mark(x,n,tick) {
    // At most one top row leaves the synchronized bottom block in a return.
    const d=Math.min(x.d,tick.rows),length=slots(x).length+n*d;
    tick(length,length);
    const v=slots(x).slice();
    for(let i=0;i<n;i++) for(let j=1;j<=d;j++)v.push(j);
    return {...x,g:x.g-n,v};
  }

  // stop is used by the inverse parser only. A public FS is always complete.
  function step(A,n,tick,stop=Infinity) {
    const x=A.at(-1);
    if(!x || !n || !x.h) return A.slice(0,-1);
    const B=A.slice(0,-1), {h,d,r,g}=x;
    function put(c) {
      if(B.length>=WIDTH) limit();
      tick(1,1); B.push(c);
      return B.length>=stop;
    }
    if(!d || !g && x.k) {
      let j=B.length-1;
      while(j>=0 && (d?(B[j].k||0)!==x.k-1:B[j].h!==h-1)) j--;
      if(j<0) throw Error("GWC-M 缺少上一深度");
      for(let i=0;i<n;i++) {
        if(put(d?{...cell(h,d,r),k:x.k-1}:cell(h-1)))return B;
        for(let k=j+1;k<A.length-1;k++) if(put(A[k])) return B;
      }
    } else if(!g && r<=1) {
      const b=h+r,z=d-r;
      if(put(cell(b,Math.max(0,z-1)))) return B;
      for(let i=1;i<n;i++) if(put(cell(b,z,i))) return B;
    } else if(!g) {
      for(let i=0;i<n;i++) if(put(cell(h,d,r-1,i))) return B;
    } else if(g===1) {
      const root={h,d,r,g:0,k:x.k},bar={h,d,r,g:-1,k:(x.k||0)+1,v:x.v,w:x.w};
      if(put({...root,a:x.a}))return B;
      for(let i=1;i<n;i++) if(put(bar))return B;
    } else if(g<0) {
      let j=B.length-1;
      while(j>=0 && B[j].g===-1) j--;
      if(j<0 || B[j].g || B[j].r!==r)throw Error("GWC-M 标柱缺少根");
      const closed=j+1<B.length, block=[];
      for(let u=0;u<n;u++) {
        if(put({...B[j],k:x.k+u,a:0}))return B;
        if(closed) {
          for(let z=j+1;z<A.length-1;z++) if(put({...B[z],k:x.k+u+1}))return B;
        }else if(!u){
          for(const opt of options(A,tick)){
            const y=pending(x,opt,tick);
            y.a=block.length+1;
            block.push(y);
            if(put(y))return B;
          }
        }else for(const c of block) {
          if(put({h,d,r,g:c.g,k:x.k+u+1,a:c.a,get v(){return c.v},get w(){return c.w}}))return B;
        }
      }
    } else {
      let t=mark(x,1,tick);
      if(put(t) || n===1)return B;
      tick(t.v.length,t.v.length);
      const f=Array.from({length:t.v.length},(_,j)=>j);
      for(let i=1;i<n;i++) {
        t={...t,a:1,w:{t,s:r+2,f,next:x.w}};
        if(put(t))return B;
      }
    }
    return B;
  }

  // Keep only the first replacement until the requested column count is reached.
  function leading(x,k,tick) {
    const c=digit(x);
    if(k===c) return x;
    if(k>c || k<1) throw Error("非标准计数");
    let {h,d,r,g}=x;
    if(g<0)g=1;
    if(g && k>c-g) return mark(x,c-k,tick);
    if(g && k===c-g) return {h,d,r,g:0,k:x.k,a:x.a};
    if(x.k){
      const lower=Math.min(c-g-k,x.k);
      if(k===c-g-lower)return {h,d,r,g:0,k:x.k-lower};
    }
    if(r) {
      const base=h+Math.max(2,d);
      if(k>base) return cell(h,d,k-base);
      h++;
    }
    return k>h ? cell(h,k-h-1) : cell(k-1);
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
      if(digit(A[i])!==a[i]) throw Error("GWC-M 首列恢复失败");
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
      const dot=t.g<0 || t.r>(A[i-1]?.r||0) || (t.a>0 && A[i-t.a]?.g>0);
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
    if(/^(TOP|GWC-M|Limit of GWC-M|∞)$/i.test(s)) return TOP;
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
      for(const m of t.matchAll(/\[(\d+)(?:,(\d+)(?:,(\d+),(-?\d+)(?:,(\d+))?)?)?(?:;[^\[\]]*)?\]/g))
        a.push(digit(cell(...m.slice(1,5).map(x=>Number(x||0))))+Number(m[5]||0));
      if(a.length>WIDTH) limit();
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

  // Read the actual slots and all incoming wires. No hidden closure to print.
  function data(A) {
    let base=0, lookup=new Map(), length=0;
    return A.map((c,i)=>{
      if(!c.h) {base=i;lookup=new Map();}
      const parts=[c.h], edges=[], v=slots(c);
      if(c.d)parts.push(c.d);
      if(c.r)parts.push(c.r,c.g);
      if(c.k)parts.push(c.k);
      let note=parts.join(",");
      length+=note.length+2;
      if(v.length) {
        if(v.length>70000)limit();
        const text=";"+v.join(",");
        length+=text.length;
        note+=text;
      }
      for(let e=c.w;e;e=e.next) {
        const j=lookup.get(e.t);
        if(j===undefined || j>=i)throw Error("GWC-M 内部来源错位");
        const text=";"+(j-base)+"^"+e.s+":"+e.f.join(".");
        length+=text.length;
        if(length>150000)limit();
        edges.push({j,s:e.s,f:e.f,text});
      }
      edges.sort((a,b)=>a.j-b.j || a.s-b.s || lex(a.f,b.f));
      note+=edges.map(e=>e.text).join("");
      if(length>150000)limit();
      lookup.set(c,i);
      return {note:"["+note+"]",base,edges};
    });
  }
  const listText=A=>data(A).map(v=>v.note).join("");
  // A long wiring table can exceed the display limit even for a short word.
  // The lossless pair code still describes the full word in such cases.
  function fullView(a,render) {
    if(a===TOP||!a.length)return label(a);
    try { return render(a); }
    catch(e) { if(e instanceof RangeError)return pairs(a); throw e; }
  }
  const list=a=>fullView(a,x=>listText(decode(x,budget())));
  const teal="#098678", amber="#c06320", violet="#8068be";
  const sign=n=>n>0?"+"+n:String(n);
  function matrix(a) {
    if(a===TOP || !a.length) return label(a);
    const A=decode(a,budget()), rows=Math.max(...A.map(c=>slots(c).length));
    if(rows>100 || rows*A.length>26000)return label(a)+" （矩阵过大）";
    const D=data(A);
    let s='<span style="display:inline-flex;line-height:1.2;white-space:nowrap;vertical-align:middle;text-align:center;font-variant-numeric:tabular-nums">';
    function col(xs,tip,bg) {
      s+='<span title="'+tip+'" style="padding:0 .3em;background:'+bg+'">'+xs.join("<br>")+"</span>";
    }
    const style=(x,c)=>'<span style="color:'+c+'">'+x+'</span>';
    col(["c","h","d","r","g","k",...Array.from({length:rows},(_,i)=>"v"+i)],
        "计数、外深度、行数、级数、余量、树内深度、位置串","transparent");
    A.forEach((t,i)=>{
      const v=slots(t);
      col(["<b>"+a[i]+"</b>",t.h,t.d||"·",style(t.r||"·",violet),t.g===-1?style("▮",amber):t.g||"·",style(t.k||"·",teal),
        ...Array.from({length:rows},(_,k)=>k<v.length?style(sign(v[k]),v[k]>0?teal:amber):"&#160;")],
        D[i].note,!t.h?"rgba(106,134,160,.18)":i%2?"rgba(106,134,160,.055)":"transparent");
    });
    return s+"</span>";
  }
  function diagram(a) {
    if(a===TOP || !a.length) return label(a);
    const A=decode(a,budget()), X=[], up=Math.max(...A.map(c=>c.h+(c.k||0)));
    const rows=Math.max(...A.map(c=>slots(c).length));
    const huge=label(a)+" （图幅超限）";
    if(A.length>1400 || up>520 || rows>96)return huge;
    const D=data(A), baseline=30+up*17, base=baseline+21+rows*14;
    const parent=[], last=[], inner=[], arrows=[], nodes=[], groups=new Map();
    let w=4,bottom=base, count=0;
    const txt=(x,y,s,css,n=12)=>'<text x="'+x+'" y="'+y+'" fill="'+css+'" font-size="'+n+'">'+s+'</text>';
    for(let i=0;i<A.length;i++) {
      const u=Math.max(31,11+9*String(a[i]).length,12+7*String(A[i].r+"·"+A[i].g).length);
      X.push(w+u/2);w+=u;
    }
    for(let i=0;i<A.length;i++) {
      const t=A[i], {h,d,r,g}=t, {note,base:first,edges}=D[i];
      const x=X[i], y=baseline-17*(h+(t.k||0)), cc=t.g<0?amber:t.k?teal:r?violet:"currentColor";
      const p=t.k?inner[t.k-1]:last[h-1];parent[i]=y;inner[t.k||0]=i;
      if(h>0) {
        arrows.push('<path d="M'+X[p]+' '+parent[p]+' L'+x+' '+y+'" stroke="'+(t.g<0?amber:t.k?teal:"currentColor")+'" opacity="'+(t.k?".85":".24")+'"/>');
        arrows.push('<path d="M'+x+' '+(y+4)+' V'+baseline+'" stroke="currentColor" opacity=".25" stroke-dasharray="2 3"/>');
      } else if(i) {
        arrows.push('<path d="M'+(x-14)+' 7 V'+base+'" stroke="currentColor" opacity=".32" stroke-dasharray="3 3"/>');
      }
      last[h]=i;
      for(const edge of edges) {
        if(++count>1800)return huge;
        const span=i-edge.j;
        if(!groups.has(span))groups.set(span,[]);
        groups.get(span).push({i,...edge});
      }
      nodes.push('<g><title>'+(i-first)+'　'+note+'</title><rect x="'+(x-14)+'" y="0" width="28" height="'+base+'" fill="transparent"/>'+
        txt(x,14,a[i],"currentColor",14)+'<circle cx="'+x+'" cy="'+y+'" r="'+(r?3.6:3)+'" fill="'+cc+'"/>'+
        txt(x,baseline+13,r?r+"·"+(g<0?"▮":g):d?"d"+d:"",cc,11)+
        slots(t).map((v,k)=>txt(x,baseline+28+14*k,sign(v),v>0?teal:amber,11)).join("")+'</g>');
    }
    // Each span gets its own band. Parallel wires have separate labels.
    let floor=base;
    for(const span of [...groups.keys()].sort((a,b)=>a-b)) {
      let prev=-1,lane=0;
      for(const {i,j,s,f} of groups.get(span)) {
        lane=i===prev?lane+1:0;prev=i;
        const x=X[j]+2, y=X[i]-2, h=floor-base+18+16*lane;
        const color=s===A[i].r+2?teal:s?amber:violet;
        bottom=Math.max(bottom,base+h);
        arrows.push('<path d="M'+x+' '+base+' C'+x+' '+(base+4*h/3)+' '+y+' '+(base+4*h/3)+' '+y+' '+base+'" stroke="'+color+'" opacity=".83"/>'+
          '<path d="M'+(y-2.3)+' '+(base+4)+' l2.3 -4 2.3 4" stroke="'+color+'"/>');
        const u=(x+y)/2,v=base+h;
        nodes.push('<g><title>'+(j-D[i].base)+' → '+(i-D[i].base)+'　'+s+'　'+f.join(",")+'</title>'+
          '<ellipse cx="'+u+'" cy="'+v+'" rx="'+Math.max(7,3*String(s).length+3)+'" ry="7" fill="'+color+'"/>'+txt(u,v+3.6,s,"white",10)+'</g>');
      }
      floor=bottom;
    }
    w+=4;bottom+=10;
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+w+' '+bottom+'" width="'+w/16+'em" height="'+bottom/16+
      'em" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums" role="img" aria-label="GWC-M '+label(a)+
      '"><g fill="none" stroke-linecap="round" stroke-width="1.2">'+arrows.join("")+'</g><g text-anchor="middle">'+nodes.join("")+'</g></svg>';
  }

  const notation={
    id:"graded-wire-columns-m-20261213",name:"GWC-M",simple_name:"GWC-M",
    description:[
      "分级连线列的矩阵版。删掉标柱时，把去顶后的块逐层接回。可输入 TOP、S3[3][3][2]、1,2,4,4,5,5,5 或 (1,3)·2 + (1,2,4)。",
      "1,2 是 ω，1,2,4 是 ε₀，1,3 是 BMS 极限 λ，1,3,2 是 λ·ω，1,3,4 是 λ²。",
      "点列如 1,3,·4,·5。点标出标柱、升一级或新副本。可用负号代替点。",
      "列码 [计数,标号] 省略零标号。负数的绝对值是级数，正数是向左的距离。",
      "列表为 [h,d,r,g,k]，无内容的末字段可略。h 外深度，d 行数，r 级数，g 余量（−1 代表标柱），k 局部深度。每个 1 开始新段，列号从 0 数。",
      "分号后是位置串，正数为标记，绝对值为行号。其后的每条线写作 来源^强度:像表。位置从 0 编号，点号分隔。",
      "图上方是计数，绿色树枝在局部矩阵内，橙色标出标柱，点高为 h+k，点下为级数·余量或行数，再下是位置串。圆圈内是线强度。悬停可看完整数据。完整位置表超限时改用无损列码。"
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
      parse("S4[2]"),parse("1,3,2"),parse("1,3,1,3"),seed(3),parse("S3[3]"),parse("S3[3][4][2][2][2][1]"),parse("S3[3][3][2]"),parse("1,2,4,4,5"),parse("1,2,4,4,4,6,6"),parse("1,2,4,4,4,5,6,7,6,5,6,7,6,5"),parse("1,2,4"),seed(2),seed(1),[]]
  };
  if(typeof register_notation==="function") register_notation(notation);
  if(typeof module!=="undefined" && module.exports) module.exports=notation;
})();
