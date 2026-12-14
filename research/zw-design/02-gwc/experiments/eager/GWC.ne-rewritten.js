/* GWC · Graded Wire Columns — provisional rules 2026-12-13.
 * NER custom notation, no imports. Expressions are exact count words or null.
 * Only direct wires are stored. A path carries the minimum of its strengths.
 * The UI limits below never turn an unfinished prefix into a complete result.
 */
(() => {
  "use strict";
  const TOP = null, title = "Limit of GWC";
  const WIDTH = 4096, MAX_D = 1000000000, CELLS = 430000;
  function limit() { throw Error("GWC 网页计算上限，请减小指标或列数"); }
  function budget() {
    const until = Date.now() + 1050;
    let cells = CELLS, left = 5000000, checks = 0;
    return (steps=1, mem=0) => {
      left -= steps; cells -= mem;
      if (left < 0 || cells < 0 || (++checks % 512 === 0 && Date.now() > until)) limit();
    };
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
  function digit({h,d,r,g}) {
    return r?h+Math.max(2,d)+r+g:h+d+1;
  }
  const word = A => A.map(digit);
  const label = a => a===TOP?title:a.length?a.join(","):"0";
  const texTop = "\\mathrm{Limit\\ of\\ GWC}";
  const tex = a => a===TOP?texTop:label(a);

  const slots=t=>t.v||[];
  // Direct wires have a total injection. A cut uses -1 for unpaired slots.
  function covers(a,b,tick) {
    tick(b.length);
    for(let j=0;j<b.length;j++) if(b[j]>=0 && a[j]!==b[j]) return false;
    return true;
  }
  function options(A,tick) {
    const x=A.at(-1), R=x.r+2, end=slots(x);
    if(!x.raw?.length) return [];
    const pos=new Map();
    A.forEach((t,i)=>pos.set(t,i));
    const queue=new Map([[x,new Map([["",{s:R,f:null}]])]]);
    const batches=[];
    for(let i=A.length-1;i>0;i--) {
      const t=A[i], paths=queue.get(t);
      if(!paths) continue;
      queue.delete(t);
      const set=[], v=slots(t);
      function put(s,f) {
        if(!s || set.some(b=>b.s>=s && covers(b.f,f,tick))) return;
        for(let j=set.length-1;j>=0;j--)
          if(set[j].s<=s && covers(f,set[j].f,tick)) set.splice(j,1);
        set.push({t,s,f});
      }
      for(const {s,f} of paths.values()) {
        if(t!==x && t.g) {
          put(s,f);
          // A full-strength path is an inclusion. For other paths a later
          // cut at an equal or higher row covers an earlier one.
          if(s<R) {
            let high=0;
            for(let j=v.length-1;j>=0;j--) {
              tick();
              if(v[j]>high && end[f[j]]>0) {
                high=v[j];
                tick(v.length,v.length);
                put(R,v.map((u,l)=>l<j?l:Math.abs(u)<high?f[l]:-1));
              }
            }
          }
        }
        // Process the directed acyclic graph once, from right to left.
        // Among paths with the same source and images only the strongest matters.
        for(const e of t.raw||[]) {
          if(!(pos.get(e.t)<i)) throw Error("GWC 内部来源错位");
          tick(1+e.f.length, f?e.f.length:0);
          const a=f?e.f.map(j=>f[j]):e.f, key=a.join(","), q=Math.min(s,e.s);
          let table=queue.get(e.t);
          if(!table) queue.set(e.t,table=new Map());
          if(!table.has(key) || table.get(key).s<q) {
            tick(key.length,8+key.length/4);
            table.set(key,{s:q,f:a});
          }
        }
      }
      if(set.length>1) {
        for(const b of set) {
          tick(t.d+v.length,2*t.d+v.length);
          b.rows=Array.from({length:t.d},()=>[]);
          b.f.forEach((j,l)=>{if(j>=0)b.rows[Math.abs(v[l])-1].push(j);});
        }
        set.sort((a,b)=>{
          if(a.s!==b.s)return a.s-b.s;
          tick(t.d+v.length);
          for(let k=0;k<t.d;k++) {
            const c=lex(a.rows[k],b.rows[k]);
            if(c)return c;
          }
          return 0;
        });
      }
      if(set.length)batches.push(set);
    }
    return batches.reverse().flat();
  }
  function glue(p,{t,s,f},tick) {
    const from=slots(p);
    tick(from.length+slots(t).length+f.length,2*from.length+slots(t).length);
    const v=slots(t).slice(), inv=Array(from.length).fill(-1);
    f.forEach((j,i)=>{if(j>=0)inv[j]=i;});
    for(let j=0;j<from.length;j++) if(inv[j]<0) {
      inv[j]=v.length;
      v.push(-Math.abs(from[j]));
    }
    const raw=(t.raw||[]).concat({t:p,s:s-1,f:inv});
    tick(raw.length,raw.length);
    return {...t,v,raw,base:t};
  }
  function grow(p,t,tick) {
    const n=slots(t).length;
    tick(n+p.d,n+slots(p).length+p.d);
    const v=slots(p).slice();
    for(let j=1;j<=p.d;j++)v.push(j);
    return {...p,v,base:null,
      raw:[{t,s:p.r+2,f:Array.from({length:n},(_,j)=>j)}]};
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
    if(!d) {
      let j=B.length-1;
      while(j>=0 && B[j].h!==h-1) j--;
      if(j<0) throw Error("GWC 缺少上一深度");
      for(let i=0;i<n;i++) {
        if(put(cell(h-1))) return B;
        for(let k=j+1;k<A.length-1;k++) if(put(A[k])) return B;
      }
    } else if(!g && r<=1) {
      const b=h+r,z=d-r;
      if(put(cell(b,Math.max(0,z-1)))) return B;
      for(let i=1;i<n;i++) if(put(cell(b,z,i))) return B;
    } else if(!g) {
      for(let i=0;i<n+r-1;i++) if(put(cell(h,d,r-1,i))) return B;
    } else {
      let t={...x,g:g-1};
      const p=t;
      if(put(p)) return B;
      for(const opt of options(A,tick)) if(put(glue(p,opt,tick))) return B;
      for(let i=1;i<n;i++) {t=grow(p,t,tick);if(put(t))return B;}
    }
    return B;
  }

  // Keep only the first replacement until the requested column count is reached.
  function leading(x,k) {
    const c=digit(x);
    if(k===c) return x;
    if(k>c || k<1) throw Error("非标准计数");
    let {h,d,r,g}=x;
    if(g && k>=c-g) return {...x,g:g-(c-k)};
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
      if(i===a.length-1) {A[i]=leading(A[i],a[i]);break;}
      A[i]=leading(A[i],a[i]+1);
      A=step(A,a.length-i,tick,a.length);
      if(digit(A[i])!==a[i]) throw Error("GWC 首列恢复失败");
    }
    return A;
  }
  function fs(a,n) {
    nat(n);
    if(a===TOP) return seed(n);
    if(!n || !a.length || a.at(-1)===1) return a.slice(0,-1);
    if(n>WIDTH) limit();
    const tick=budget();
    return word(step(decode(a,tick),n,tick));
  }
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
    if(/^(TOP|GWC|Limit of GWC|∞)$/i.test(s)) return TOP;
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
    } else if(s.startsWith("[")) {
      const t=s.replace(/\s/g,"");
      for(const m of t.matchAll(/\[(\d+)(?:,(\d+)(?:,(\d+),(\d+))?)?(?:;[^\[\]]*)?\]/g))
        a.push(digit(cell(...m.slice(1).map(x=>Number(x||0)))));
      if(a.length>WIDTH) limit();
      if(!a.length || listText(decode(a,tick))!==t) throw Error("请输入展开器生成的完整列表");
      return a;
    } else {
      if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s))
        throw Error("请输入计数序列、分段和、列表、S4[3][3][2] 或 TOP");
      a=s.split(/[\s,]+/).map(Number);
    }
    decode(a,tick);
    return a;
  }

  // Direct data. Whole addends are independent and numbered from zero.
  function data(A) {
    let base=0, lookup=new Map(), length=0;
    return A.map((c,i)=>{
      if(!c.h) {base=i;lookup=new Map();}
      const parts=[c.h];
      if(c.d) parts.push(c.d);
      if(c.r) parts.push(c.r,c.g);
      let note=parts.join(","), owner, source, strength;
      if(c.raw?.length) {
        const e=c.raw.at(-1);
        source=lookup.get(e.t); strength=e.s;
        if(c.base) {
          owner=lookup.get(c.base);
          note+=";"+(owner-base)+"←"+(source-base)+"^"+strength+":"+(e.f.length?e.f.join("."):"-");
        } else note+=";+"+(source-base);
      }
      length+=note.length;
      if(length>150000) limit();
      lookup.set(c,i);
      return {note:"["+note+"]",base,source,owner,strength};
    });
  }
  const listText=A=>data(A).map(v=>v.note).join("");
  const list=a=>a===TOP||!a.length?label(a):listText(decode(a,budget()));
  const teal="#0b9285", amber="#cf7130", violet="#8b70c5";
  function matrix(a) {
    if(a===TOP || !a.length) return label(a);
    const A=decode(a,budget()), D=data(A);
    let s='<span style="display:inline-flex;line-height:1.18;white-space:nowrap;vertical-align:middle;text-align:center;font-variant-numeric:tabular-nums">';
    function col(xs,color,tip,bg="") {
      s+='<span title="'+tip+'" style="padding:0 .32em;color:'+color+';background:'+bg+'">'+xs.join("<br>")+"</span>";
    }
    col(["g","r","d","h","c"],"currentColor","余量、级数、行数、深度、计数");
    A.forEach(({h,d,r,g},i)=>{
      const p=D[i];
      const accent=p.owner!=null?amber:p.source!=null?teal:"currentColor";
      col([g||"·",r||"·",d||"·",h,"<b>"+a[i]+"</b>"],accent,p.note,!h?"rgba(106,134,160,.16)":i%2?"rgba(106,134,160,.05)":"transparent");
    });
    return s+"</span>";
  }
  function diagram(a) {
    if(a===TOP || !a.length) return label(a);
    const A=decode(a,budget()), D=data(A), X=[], up=Math.max(...A.map(c=>c.h));
    if(A.length>1400 || up>520) return label(a)+" （图幅超限）";
    const baseline=26+up*19, last=[], arrows=[], nodes=[];
    let w=4,bottom=baseline+26;
    const txt=(x,y,s,css,n=12)=>'<text x="'+x+'" y="'+y+'" fill="'+css+'" font-size="'+n+'">'+s+'</text>';
    for(let i=0;i<A.length;i++) {
      const u=Math.max(28,11+9*String(a[i]).length,10+6*String(A[i].r+"·"+A[i].g).length);
      X.push(w+u/2);w+=u;
    }
    function arc(i,j,color,tag,lane) {
      const x=X[i]-2, y=X[j]+2, base=baseline+18;
      const h=11+Math.sqrt(x-y)*3+lane;
      bottom=Math.max(bottom,base+h+10);
      arrows.push('<path d="M'+x+' '+base+' C'+x+' '+(base+1.33*h)+' '+y+' '+(base+1.33*h)+' '+y+' '+base+'" stroke="'+color+'" opacity=".78"/>'+
        '<path d="M'+(y-2.3)+' '+(base+4)+' l2.3 -4 2.3 4" stroke="'+color+'"/>');
      if(tag!=null) {
        const u=(x+y)/2,v=base+h;
        nodes.push('<ellipse cx="'+u+'" cy="'+v+'" rx="'+Math.max(7,3*String(tag).length+3)+'" ry="7" fill="'+color+'"/>'+txt(u,v+3.6,tag,"white",10));
      }
    }
    for(let i=0;i<A.length;i++) {
      const {h,d,r,g}=A[i], {note,base,source,owner,strength}=D[i];
      const x=X[i], y=baseline-19*h;
      const cc=owner!=null?amber:source!=null?teal:r?violet:"currentColor";
      if(h>0) {
        arrows.push('<path d="M'+X[last[h-1]]+' '+(y+19)+' L'+x+' '+y+'" stroke="currentColor" opacity=".37"/>');
        arrows.push('<path d="M'+x+' '+(y+3)+' V'+baseline+'" stroke="currentColor" opacity=".22" stroke-dasharray="2 3"/>');
      } else if(i) {
        arrows.push('<path d="M'+(x-14)+' 7 V'+(baseline+12)+'" stroke="currentColor" opacity=".3" stroke-dasharray="3 3"/>');
      }
      last[h]=i;
      if(owner!=null) arc(i,owner,violet,null,13);
      if(source!=null) arc(i,source,cc,strength,0);
      nodes.push('<g><title>'+ (i-base)+'　'+note+'</title><rect x="'+(x-13)+'" y="0" width="26" height="'+(baseline+16)+'" fill="transparent"/>'+
        txt(x,15,a[i],"currentColor",14)+'<circle cx="'+x+'" cy="'+y+'" r="'+(r?3.6:3)+'" fill="'+cc+'"/>'+
        txt(x,baseline+13,r?r+"·"+g:d?"d"+d:"",cc,11)+'</g>');
    }
    w+=4;bottom=Math.ceil(bottom+2);
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+w+' '+bottom+'" width="'+w/16+'em" height="'+bottom/16+
      'em" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums" role="img" aria-label="GWC '+label(a)+
      '"><g fill="none" stroke-linecap="round" stroke-width="1.2">'+arrows.join("")+'</g><g text-anchor="middle">'+nodes.join("")+'</g></svg>';
  }

  const notation={
    id:"graded-wire-columns-20261213",name:"GWC",simple_name:"GWC",
    description:[
      "分级连线列（候选）。可输入 TOP、S4[3][3][2][1][1]、1,3,4 或 (1,3)·2 + (1,2,4)。",
      "1,2 是 ω，1,2,4 是 ε₀，1,3 是 BMS 极限 λ，1,3,2 是 λ·ω，1,3,4 是 λ²。",
      "列表为 [h,d,r,g]，尾部零可省。h 深度，d 行数，r 级数，g 余量。每个 1 开始新段，列号从 0 数。",
      "生长列的 +i 给出恒等线来源。返回列 t←i^s 写出保留列、来源列与线强度。冒号后依次列出 i 的各位置的像，从 0 编号，空表用 -。",
      "连线图上方是计数，点高为深度，点下为级数·余量或行数。青弧为生长，紫弧指向保留列，橙弧为返回中新接的线。悬停查看列数据。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex:tex,from_display:parse},
    display_equiv:{
      "分段和":{name:"分段和",plain:a=>sum(a),html:a=>sum(a),latex:a=>sum(a,true),from_display:parse},
      "列表":{name:"列表",plain:list,html:list,latex:tex,from_display:parse},
      "矩阵":{name:"矩阵",plain:list,html:matrix,latex:tex,from_display:parse},
      "连线图":{name:"连线图",plain:list,html:diagram,latex:tex,from_display:parse}
    },
    compare,is_limit:a=>a===TOP || !!a.length && a.at(-1)>1,
    FS:fs,FS_short:fs,FS_alter:fs,
    init:()=>[TOP,seed(6),seed(5),seed(4),parse("S4[3]"),parse("S4[3][3][2][1][1]"),
      parse("S4[2]"),parse("1,3,2"),parse("1,3,1,3"),seed(3),parse("1,2,4"),seed(2),seed(1),[]]
  };
  if(typeof register_notation==="function") register_notation(notation);
  if(typeof module!=="undefined" && module.exports) module.exports=notation;
})();
