/* MCS-omega. Derived from the local MCS NER adapter, 2026-12-12.
   The excess of h over the first source is the (finite) open order.
   Higher orders match every block directly to the original. */
(() => {
  "use strict";
  const TOP = null, MAX_COLS = 4096, MAX_UNITS = 140000, MAX_ORDER = 100000;
  function budget(ms = 750) {
    const end = Date.now() + ms;
    let work = 0;
    return (n = 1) => {
      work += n;
      if (work > 1800000 || Date.now() > end) throw Error("MCSω 网页计算上限");
    };
  }
  // The same open level has different numeric codes at different first sources.
  const level = ([h,f]) => h > f[0] ? MAX_COLS + h - f[0] : h;
  function cmp(u,v) {
    for (let i = 0; i < Math.min(u.length, v.length); ++i)
      if (u[i] !== v[i]) return u[i] < v[i] ? -1 : 1;
    return Math.sign(u.length - v.length);
  }
  function compare(a,b) {
    if (a === b) return 0;
    if (a === TOP || b === TOP) return a === TOP ? 1 : -1;
    for (let j = 0; j < Math.min(a.length, b.length); j++) {
      const u = a[j], v = b[j];
      for (let k = 0; k < Math.min(u.length, v.length); k++) {
        const f = u[k][1], g = v[k][1];
        if (f.at(-2) !== g.at(-2)) return Math.sign(f.at(-2) - g.at(-2));
        const h = level(u[k]), l = level(v[k]);
        if (h !== l) return h < l ? -1 : 1;
        const s = cmp(f,g);
        if (s) return s;
      }
      if (u.length !== v.length) return Math.sign(u.length - v.length);
    }
    return Math.sign(a.length - b.length);
  }
  function seed(n) {
    if (!Number.isSafeInteger(n) || n<0 || n>MAX_ORDER+2) throw Error("种子超限");
    return n<2 ? (n ? [[]] : []) : [[], [[n-2,[0,1]]]];
  }
  function append(row, letter) {
    const h = level(letter);
    while (row.length && row.at(-1) < h) row.pop();
    row.push(h);
  }
  function movement(f) {
    const c = f[0], p = f.at(-2), d = f.at(-1)-p;
    const map = new Map();
    for (let k=0; k<f.length; k+=2) map.set(f[k], f[k+1]);
    return z => z == null || z < c ? z : z >= p ? z+d : map.get(z);
  }
  function carry([h,f], image, tick) {
    tick(f.length);
    if (h>f[0]) {
      const c = image(f[0]);
      if (c == null) return;
      h = c + (h-f[0]);
    } else if (h>0) {
      const q = image(h-1);
      if (q == null) return;
      h = q+1;
    }
    const g = f.map(image);
    if (!g.includes(undefined)) return [h,g];
  }
  function donors(a,c,p,row,image,tick) {
    const old = [], result = [];
    for (const t of a[p]) {
      tick(Math.min(old.length,row.length)+1);
      append(old,t);
      if (t[1].at(-2) < c && cmp(old,row) > 0) {
        const z = carry(t,image,tick);
        if (z) result.push(z);
      }
    }
    return result;
  }
  function expand(a,n,tick,keep=MAX_COLS+1) {
    if (!Number.isSafeInteger(n) || n<0) throw Error("指标须为自然数");
    if (a === TOP) return seed(n);
    const j = a.length-1, out = a.slice(0,-1);
    if (!n || !a[j]?.length) return out;
    const [h,f] = a[j].at(-1), c = f[0], p = f.at(-2), d = j-p;
    if (keep > MAX_COLS && n > Math.floor((MAX_COLS-j)/d)) throw Error("超过列数上限");
    let used = 0;
    function charge(t,count=1) {
      used += (t[1].length+1)*count;
      if (used > MAX_UNITS) throw Error("超过列内数据上限");
    }
    for (const w of out) for (const t of w) charge(t);
    const step = movement(f);
    let im = Array.from({length:j+1},(_,z)=>z);
    for (let b=1; b<=n && out.length<keep; b++) {
      tick(j+1);
      const prev = im;
      im = prev.map(step);
      for (let i=p; i<j && out.length<keep; i++) {
        const w = [], seam = i === p, image = seam ? z=>prev[z] : z=>im[z];
        for (const t of (seam ? a[j].slice(0,-1) : a[i])) {
          const u = carry(t,image,tick);
          if (u) { charge(u); w.push(u); }
        }
        if (h && im[c] != null) {
          tick(i-c+1);
          const g = [], direct = h > c+1, copies = direct ? 1 : b;
          for (let z=c; z<=i; z++) if (im[z] != null) g.push(direct ? z : prev[z],im[z]);
          const u = [direct ? h-1 : prev[h-1], g];
          charge(u,copies);
          for (let l=0;l<copies;l++) w.push(u);
        }
        if (seam) {
          const row = [];
          for (const u of w) append(row,u);
          for (const u of donors(a,c,p,row,z=>im[z],tick)) { charge(u); w.push(u); }
        }
        out.push(w);
      }
    }
    return out;
  }
  const fs = (a,n) => expand(a,n,budget());
  function text(a) {
    if (a === TOP) return "TOP";
    function letter([h,f]) {
      let body = "";
      for (let i=0;i<f.length-2;i+=2) body += f[i]+">"+f[i+1]+",";
      return body+f.at(-2)+(h ? "^"+h : "");
    }
    return a.map(w=>"["+w.map(letter).join(";")+"]").join("") || "0";
  }
  function parse(s) {
    s = s.replace(/\s/g,"").replaceAll("→",">").replaceAll("⋆","*");
    if (/^TOP$/i.test(s)) return TOP;
    if (!s || s === "0") return [];
    if (/^S\d+$/i.test(s)) return seed(Number(s.slice(1)));
    if (/^P\d+$/i.test(s)) return fs(seed(4),Number(s.slice(1)));
    if (s.length>MAX_UNITS*8) throw Error("输入过长");
    const parts = s.match(/\[[^\[\]]*\]/g);
    if (!parts || parts.join("") !== s || parts.length>MAX_COLS) throw Error("输入如 [][0^1][0][2^3;0>2,1]");
    let used = 0;
    return parts.map((w,j) => w==="[]" ? [] : w.slice(1,-1).split(";").map(tok=>{
      const parts = tok.split(","), match = /^(\d+)(\*|\^(0|[1-9]\d*))?$/.exec(parts.pop());
      if (!match) throw Error("末项为父列号，可附自然数上标 ^h");
      const f = [];
      function pair(x,y) {
        if (!(x<y && y<=j) || (f.length && (x<=f.at(-2) || y<=f.at(-1))))
          throw Error("对应须两端递增并逐项右移");
        f.push(x,y);
      }
      for (const t of parts) {
        if (!/^\d+>\d+$/.test(t)) throw Error("中间项写成 x>y");
        pair(...t.split(">").map(Number));
      }
      pair(Number(match[1]),j);
      // Accept old starred expressions, but always store and emit the natural code.
      const h = match[2]==="*" ? f[0]+1 : Number(match[3]||0);
      if (!Number.isSafeInteger(h) || h > f[0]+MAX_ORDER) throw Error("阶数超限");
      if ((used+=f.length+1)>MAX_UNITS) throw Error("输入过长");
      return [h,f];
    }));
  }

  // Exact shortcut for prefixes of P_(1,m)[n]. See regularity §6.
  // Inspect real columns, including targets. The argument of fromCounts may
  // still be lowered, so commit only the preceding, already final columns.
  function firstOrderCounts(a,tick) {
    let m=0, next=0, ok=true;
    const states=[], T=[0n];
    function seam(b) {
      while (T.length<=b) {
        const k=T.length;
        tick(k);
        const R=BigInt((k-1)*m+1);
        states.push({r:R,u:BigInt(k),v:1n,w:k===1?1n:0n});
        let total=0n;
        for (let i=0;i<k;i++) {
          // a=i+1, d=k-a. u counts surviving cells, v the contributing
          // paths, w those paths on which just one cell remains.
          const s=states[i], d=k-i;
          total+=s.r*s.u;
          s.u=(s.r+1n)*s.u-s.v;
          s.v=(s.r+1n)*s.v-s.w;
          s.w=d<i?0n:d===i?1n:s.w*s.r*BigInt(d)/BigInt(d-i);
        }
        T.push(total);
      }
      return T[b];
    }
    function matches(j,w) {
      if (!j) return !w.length;
      const single=(h,p)=>w[0]?.[0]===h && w[0][1].length===2 &&
        w[0][1][0]===p && w[0][1][1]===j;
      if (!m) return w.length===1 && (single(1,0)||single(0,0));
      const i=j%m,b=(j-i)/m,c=(b-1)*m;
      if (w.length!==b+Number(i>0) || (i && !single(b*m+1,b*m))) return false;
      tick(b*(i+1));
      for(let l=Number(i>0);l<w.length;l++) {
        const [h,f]=w[l];
        if (h!==c || f.length!==2*(i+1)) return false;
        for(let z=0;z<=i;z++) if(f[2*z]!==c+z || f[2*z+1]!==c+m+z) return false;
      }
      return true;
    }
    return (w,j)=>{
      while (ok && next<j) {
        ok=matches(next,a[next]);
        if (ok && next && !m && a[next][0][0]===0) m=next;
        next++;
      }
      if (!ok || !matches(j,w)) return;
      if (!j) return 1n;
      if (!m) return BigInt(w[0][0]+2);
      const b=Math.floor(j/m);
      return j%m ? seam(b)+2n+seam(b+1)-BigInt(b)*BigInt(b*m+1) : seam(b)+1n;
    };
  }
  // Local work never depends on a cell's targets. A donor ends before c,
  // so all its sources and its grade survive unchanged. Its targets only
  // decide whether it passes the current domain test. Recurse on that donor
  // as stored, with strictly smaller last source.
  function counter(a,tick) {
    const shortcut=firstOrderCounts(a,tick);
    const memo = new Map(), tails = new Map(), cuts = new Map();
    let bytes = 0;
    // For every donor end D, the test (base + suffix) < D is determined
    // by which prefixes of D are <= base. All these prefixes have already
    // been row ends. The donors in any recursive call are strictly earlier.
    function interval(p,base) {
      if (!base.length) return 0;
      if (!cuts.has(p)) {
        const list=[];
        for(let i=0;i<=p;i++) {
          const row=[];
          for(const t of a[i]) {
            append(row,t);
            tick(1+row.length);
            bytes+=row.length*10+48;
            if (bytes>4800000) throw Error("计数缓存已满");
            list.push(row.slice());
          }
        }
        list.sort(cmp);
        cuts.set(p,list);
      }
      const list=cuts.get(p);
      let lo=0,hi=list.length;
      while(lo<hi) {
        const mid=(lo+hi)>>1;
        if (cmp(list[mid],base)>0) hi=mid;
        else lo=mid+1;
      }
      return lo;
    }
    function tailData(f,id) {
      if (tails.has(id)) return tails.get(id);
      const c=f[0], p=f.at(-2), domain=new Set(), row=[], arr=[];
      for(let i=0;i<f.length;i+=2) domain.add(f[i]);
      for (const t of a[p]) {
        tick(t[1].length+1);
        append(row,t);
        if(t[1].at(-2)>=c || t[1].some(z=>z>=c && z<p && !domain.has(z))) continue;
        tick(row.length);
        bytes+=row.length*10+48;
        if (bytes>4800000) throw Error("计数缓存已满");
        arr.push([row.slice(),t]);
      }
      tails.set(id,arr);
      return arr;
    }
    function cost([h,f],base,depth) {
      tick(f.length+base.length+1);
      let total=BigInt(h)+1n;
      if (!f[0] || !a[f.at(-2)].length) return total;
      if (depth>950) throw Error("计数递归过深");
      const id=f.filter((_,i)=>!(i%2)).join(",");
      const arr=tailData(f,id);
      if (!arr.length || cmp(base,arr.at(-1)[0])>=0) return total;
      const key = interval(f.at(-2),base)+"|"+h+"|"+id;
      if (memo.has(key)) return memo.get(key);
      // Every k from h down to 0 is visited once. Count its extra tail.
      // Visit k upwards so we can stop once even the last donor is covered.
      for(let k=0;k<=h;k++) {
        tick(base.length+1);
        const row=base.slice();
        if(k) append(row,[k-1,f]);
        if(cmp(row,arr.at(-1)[0])>=0) break;
        let lo=0, hi=arr.length;
        while (lo<hi) {
          const mid=(lo+hi)>>1;
          if(cmp(arr[mid][0],row)>0) hi=mid;
          else lo=mid+1;
        }
        for(let i=lo;i<arr.length;i++) {
          total+=cost(arr[i][1],row,depth+1);
          append(row,arr[i][1]);
        }
      }
      if ((bytes+=key.length+48)>4800000) throw Error("计数缓存已满");
      memo.set(key,total);
      return total;
    }
    return (w,j) => {
      const fast=shortcut(w,j);
      if (fast!==undefined) return fast;
      const row = [];
      let z = 1n;
      for (const t of w) { z += cost(t,row,0); append(row,t); }
      return z;
    };
  }
  function counts(a) {
    if (a === TOP) return "TOP";
    const weight = counter(a,budget(320));
    const result = [];
    for (const w of a) {
      try { result.push(weight(w,result.length).toString()); }
      catch { while (result.length<a.length) result.push("?"); break; }
    }
    return result.join(",") || "0";
  }
  function fromCounts(s) {
    s = s.replace(/\s/g,"").replaceAll("，",",");
    if (/^TOP$/i.test(s)) return TOP;
    if (!s || s==="0") return [];
    const ds = s.split(",");
    if (s.length>50000 || ds.length>MAX_COLS || ds.some(t=>!/^[1-9]\d*$/.test(t)))
      throw Error("请用逗号分隔正整数");
    const m = ds.length, tick = budget(), prefix = [];
    if (ds[0] !== "1") throw Error("非零标准式以 1 开头");
    if (m===1) return seed(1);
    const second = Number(ds[1]);
    // A third column is born while the second drops into its requested value.
    let a = seed(Math.max(2,second+(m>2?1:0)));
    const weight = counter(prefix,tick);
    for (let j=0; j<m; j++) {
      const want = BigInt(ds[j]);
      let w = a[j], v = weight(w,j);
      if (v<want) throw Error("非标准计数，第 "+(j+1)+" 项过大");
      while (v>want) {
        tick(j+1);
        const d = j-w.at(-1)[1].at(-2);
        const end = v===want+1n ? m : j+1;
        a = expand(prefix.concat([w]),Math.ceil((end-j)/d),tick,end);
        w = a[j];
        v--;
      }
      prefix.push(w);
    }
    return prefix;
  }

  // One source/target pair per row. Singletons keep the usual implicit target.
  function arrows(a, latex=false) {
    if (a === TOP || !a.length) return text(a);
    function letter([h,f]) {
      const grade = !h ? "" : latex ? "^{"+h+"}" : "^"+h;
      if (f.length===2) return f[0]+grade;
      const lines = [];
      for (let i=0; i<f.length; i+=2)
        lines.push(f[i]+(latex ? "&\\to " : "→")+f[i+1]);
      return (latex ? "\\left(\\begin{smallmatrix}"+lines.join("\\\\")+"\\end{smallmatrix}\\right)"
                    : "("+lines.join(",")+")")+grade;
    }
    const pair = latex ? ["\\left[","\\right]"] : ["[","]"];
    return a.map(w=>pair[0]+w.map(letter).join(latex ? "," : ";")+pair[1]).join("");
  }
  function parseArrows(source) {
    if (source.length>MAX_UNITS*10) throw Error("输入过长");
    let col = -1;
    const list = source.replace(/\s/g,"").replaceAll("→",">").replaceAll("⋆","*")
      .replace(/\[([^\[\]]*)\]/g,(_,body)=>{
        ++col;
        return "["+body.split(";").map(raw=>{
          if (!raw.startsWith("(")) return raw;
          const m = /^\(([\d,>]+)\)(\*|\^\d+)?$/.exec(raw);
          if (!m) throw Error("多对映射写成 (0→2,1→3)，层级放在括号外");
          const rows = m[1].split(","), last = /^(\d+)>(\d+)$/.exec(rows.pop());
          if (!last || Number(last[2])!==col) throw Error("最后一行必须指向第 "+col+" 列");
          return rows.concat(last[1]).join(",")+(m[2]||"");
        }).join(";")+"]";
      });
    return parse(list);
  }
  function arrowSVG(a) {
    if (a === TOP || !a.length) return text(a);
    // Coordinates are in 1/16 em. Keep both number columns aligned as digits widen.
    const shapes=[], edges=[], labels=[];
    let x=1, half=11;
    const size = n=>String(n).length*10;
    const label = (u,y,n,anchor="start")=>
      labels.push('<text x="'+u+'" y="'+y+'" text-anchor="'+anchor+'">'+n+'</text>');
    for (const word of a) {
      const left=x, top=word.reduce((r,[,f])=>Math.max(r,4*f.length),8);
      half=Math.max(half,top+3);
      x+=5;
      if (!word.length) x+=2;
      word.forEach(([h,f],k)=>{
        if (k) { label(x+1,4,","); x+=7; }
        const rows=f.length/2;
        if (rows===1) {
          labels.push('<g><title>'+f[0]+'→'+f[1]+'</title>');
          label(x+size(f[0])/2,5.5,f[0],"middle");
          labels.push('</g>');
          x+=size(f[0]);
        } else {
          const t=8*rows, mid=x+5+size(f.at(-2))+7;
          const right=mid+7+size(f.at(-1))+5;
          shapes.push('M'+(x+4)+' -'+t+' Q'+(x-3)+' 0 '+(x+4)+' '+t,
                      'M'+(right-4)+' -'+t+' Q'+(right+3)+' 0 '+(right-4)+' '+t);
          for (let i=0;i<f.length;i+=2) {
            const y=8*(i+1)-t;
            label(mid-7,y+5.5,f[i],"end");
            label(mid+7,y+5.5,f[i+1]);
            edges.push('M'+(mid-5)+' '+y+'h10m-3.5 -3.2 3.5 3.2 -3.5 3.2');
          }
          x=right;
        }
        if (h) {
          labels.push('<text x="'+x+'" y="'+(6-8*rows)+'" font-size="11">'+h+'</text>');
          x+=7*String(h).length;
        }
      });
      const right=x+4;
      shapes.push('M'+(left+3)+' -'+top+'h-3v'+(2*top)+'h3',
                  'M'+(right-3)+' -'+top+'h3v'+(2*top)+'h-3');
      x=right+4;
    }
    const width=x-2;
    return '<svg xmlns="http://www.w3.org/2000/svg" role="img" aria-label="'+arrows(a)+'" '+
      'viewBox="0 -'+half+' '+width+' '+(2*half)+'" width="'+width/16+'em" height="'+half/8+
      'em" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums">'+
      '<g fill="none" stroke="currentColor" stroke-width="1.1" stroke-linecap="round" stroke-linejoin="round">'+
      '<path d="'+shapes.join("")+'"/><path opacity=".84" d="'+edges.join("")+'"/></g>'+
      '<g font-size="16" fill="currentColor">'+labels.join("")+'</g></svg>';
  }
  // Vertical BMS-style arrangement. Each cell shows its two aligned rows of
  // addresses, with a single superscript for the whole table.
  function grid(a) {
    if (a===TOP || !a.length) return text(a);
    let height=1, units=0;
    for (const w of a) {
      height=Math.max(height,w.length);
      for (const t of w) units+=t[1].length;
    }
    if (height*a.length>2500 || units>12000) return text(a).replaceAll(">","&gt;");
    let s='<span style="display:inline-grid;grid-template-columns:repeat('+a.length+',max-content);'+
      'align-items:stretch;vertical-align:middle;line-height:1.14;text-align:center;'+
      'font-variant-numeric:tabular-nums;border-left:1.6px solid;border-right:1.6px solid;padding:0 .12em">';
    for(let r=0;r<height;r++) for(let j=0;j<a.length;j++) {
      const t=a[j][r];
      if (!t) {
        s+='<span style="opacity:.42;padding:.12em .23em">'+(r===0?'·':'')+'</span>';
        continue;
      }
      const [h,f]=t, type=Math.max(0,h-f[0]), pairs=[];
      for (let k=0;k<f.length;k+=2) pairs.push(f[k]+'→'+f[k+1]);
      const bg= type>=2 ? 'rgba(147,101,223,.18)' : type===1 ? 'rgba(41,152,174,.16)' :
                (r+j)%2 ? 'rgba(130,140,150,.09)' : 'transparent';
      s+='<span title="列 '+j+'  '+pairs.join(', ')+'  '+(type?'第 '+type+' 阶':'普通层 '+h)+
        '" style="display:flex;align-items:center;justify-content:center;background:'+bg+
        ';padding:.1em .28em;white-space:nowrap">';
      if (pairs.length===1) s+=f[0];
      else {
        s+='<span style="display:inline-grid;grid-template-columns:repeat('+pairs.length+
          ',max-content);column-gap:.28em;padding:0 .18em;border-left:1px solid;border-right:1px solid;font-size:.83em">';
        for(let parity=0;parity<2;parity++) for(let k=parity;k<f.length;k+=2) s+='<span>'+f[k]+'</span>';
        s+='</span>';
      }
      s+=(h?'<sup style="align-self:flex-start;font-size:.7em;padding-left:.06em">'+h+'</sup>':'')+'</span>';
    }
    return s+'</span>';
  }
  function gridTex(a) {
    if (a===TOP || !a.length) return text(a);
    let m=1, units=0;
    for (const w of a) {
      m=Math.max(m,w.length);
      for (const [,f] of w) units+=f.length;
    }
    if (m*a.length>750 || units>2400) return arrows(a,true);
    const rows=[];
    for (let i=0; i<m; i++) {
      rows.push(a.map(w=>{
        if (!w[i]) return i ? "{}" : "\\cdot";
        const [h,f]=w[i], up=[], down=[];
        for (let u=0; u<f.length; u+=2) { up.push(f[u]); down.push(f[u+1]); }
        const shape=up.length===1 ? String(up[0]) : "\\left(\\begin{smallmatrix}"+
          up.join("&")+"\\\\"+down.join("&")+"\\end{smallmatrix}\\right)";
        return shape+(h ? "^{"+h+"}" : "");
      }).join("&"));
    }
    return "\\begin{bmatrix}"+rows.join("\\\\")+"\\end{bmatrix}";
  }
  const notation = {
    id: "map-column-system-omega-20261212", name:"MCSω", simple_name:"MCSω",
    description: [
      "列号从 0 起。0>2,1 表示 0 映到 2、1 映到本列。设首源为 c。上标 0 省略，1 到 c 引用前列，h 大于 c 表示第 h−c 阶。二阶起从原块直接对齐。",
      "矩阵中右上角标层级，多对时上行是源、下行是目标。浅蓝是一阶，紫色是更高阶。竖排箭头每行一对。单对仅写源地址。",
      "输入 TOP、S4、S5 等。S4 对应整个 MCS，P2 是 S4[2]。列表只检验语法，计数序列从标准种子恢复。",
      "候选记号。计算受网页上限约束，计数未算完的后缀显示问号。"
    ],
    display: {name:"列表", plain:text, html:a=>text(a).replaceAll(">","&gt;"), latex:a=>arrows(a,true), from_display:parse},
    display_equiv: {
      "矩阵": {name:"矩阵",plain:text,html:grid,latex:gridTex,from_display:parse},
      "计数序列": {name:"计数序列",plain:counts,html:counts,from_display:fromCounts},
      "竖排箭头": {name:"竖排箭头",plain:a=>arrows(a),html:arrowSVG,latex:a=>arrows(a,true),from_display:parseArrows}
    },
    compare, FS:fs, FS_alter:fs, FS_short:fs, is_limit:a=>a===TOP || !!a.at(-1)?.length,
    init:()=>[TOP,seed(6),seed(5),seed(4),seed(3),fs(fs(fs(seed(3),2),1),1),seed(2),seed(1),seed(0)]
  };
  if (typeof register_notation === "function") register_notation(notation);
  if (typeof module !== "undefined" && module.exports) module.exports = notation;
})();
