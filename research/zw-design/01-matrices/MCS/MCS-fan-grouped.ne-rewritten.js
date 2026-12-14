/* Grouped multicolumn MCS (lossless candidate). This file is self-contained for ne-rewritten.
   A letter [h, f] has a natural superscript and a flat array of matched pairs.
   Positive h points to column h-1. Pointing at the first source means open. */
(() => {
  "use strict";
  const TOP = null, MAX_COLS = 4096, MAX_UNITS = 140000;
  function budget(ms = 750) {
    const end = Date.now() + ms;
    let work = 0;
    return (n = 1) => {
      work += n;
      if (work > 1800000 || Date.now() > end) throw Error("MCS 网页计算上限");
    };
  }
  // The same open level has different numeric codes at different first sources.
  const level = ([h,f]) => h === f[0]+1 ? Infinity : h;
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
    if (n >= MAX_COLS) throw Error("超过列数上限");
    return Array.from({length:n+1}, (_,j) => j ? [[1,[0,j]]] : []);
  }
  function append(row, letter) {
    const h = level(letter);
    while (row.length && row.at(-1) < h) row.pop();
    row.push(h);
  }
  function movement(f) {
    const c=f[0], d=f.at(-1)-f.at(-2);
    return z => z<c ? z : z+d;
  }
  function carry([h,f], image, tick) {
    tick(f.length);
    return [h ? image(h-1)+1 : 0, f.map(image)];
  }
  function donors(a,c,p,row,image,tick) {
    const old = [], result = [];
    for (const t of a[p]) {
      tick(Math.min(old.length,row.length)+1);
      append(old,t);
      if (t[1].at(-2) < c && cmp(old,row) > 0) {
        result.push(carry(t,image,tick));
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
    const shift = n => z => z<c ? z : z+n*d;
    for (let b=1; b<=n && out.length<keep; b++) {
      const prev=shift(b-1), im=shift(b);
      for (let i=p; i<j && out.length<keep; i++) {
        const w = [], seam = i === p, image = seam ? prev : im;
        for (const t of (seam ? a[j].slice(0,-1) : a[i])) {
          const u = carry(t,image,tick);
          charge(u); w.push(u);
        }
        const first=a[i][0];
        if (h && (i===c || first && first[0]===c+1 && first[1][0]===c)) {
          for (let s=b-1;s>=0;s--) {
            tick(i-c+1);
            const src=shift(s),g=[];
            for (let z=c;z<=i;z++) g.push(src(z),im(z));
            const u=[src(h-1),g];
            charge(u);w.push(u);
          }
        }
        if (seam) {
          const row = [];
          for (const u of w) append(row,u);
          for (const u of donors(a,c,p,row,im,tick)) { charge(u); w.push(u); }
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
    if (/^P\d+$/i.test(s)) return seed(Number(s.slice(1)));
    if (s.length>MAX_UNITS*8) throw Error("输入过长");
    const parts = s.match(/\[[^\[\]]*\]/g);
    if (!parts || parts.join("") !== s || parts.length>MAX_COLS) throw Error("输入如 [][0^1][0][2^3;0>2,1]");
    let used = 0;
    const a = parts.map((w,j) => w==="[]" ? [] : w.slice(1,-1).split(";").map(tok=>{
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
      if (h > f[0]+1) throw Error("上标不能超过首个源地址加一");
      if ((used+=f.length+1)>MAX_UNITS) throw Error("输入过长");
      return [h,f];
    }));
    let head=0;
    for (let j=0;j<a.length;j++) {
      if (!a[j].length || level(a[j][0])!==Infinity) head=j;
      for (let k=0;k<a[j].length;k++) {
        const t=a[j][k], f=t[1], c=f[0], p=f.at(-2);
        if (level(t)===Infinity) {
          if (k || c!==head || f.length!==2) throw Error("开放边必须从本组首列指向本列，并排在最前");
        } else {
          if (p-c!==j-head || f.length!==2*(p-c+1) ||
              a[c].length && level(a[c][0])===Infinity)
            throw Error("本版的表必须对齐两组的等长前缀");
          for (let s=0;s<=p-c;s++)
            if (f[2*s]!==c+s || f[2*s+1]!==head+s ||
                s && (!a[c+s].length || level(a[c+s][0])!==Infinity))
              throw Error("本版的配对必须连续，且不跨组");
        }
      }
    }
    return a;
  }

  // Erase just the final letter at the first seam. The row before it is fixed.
  function counter(a,tick) {
    const memo = new Map();
    let bytes = 0;
    function cost([h,f],base,depth) {
      tick(f.length+base.length+1);
      if (depth>950) throw Error("计数递归过深");
      const key = base.join(",")+"|"+h+"|"+f.join(",");
      if (memo.has(key)) return memo.get(key);
      const row = base.slice();
      let total = 1n;
      if (h) {
        const g = [h-1,f];
        total += cost(g,row,depth+1);
        append(row,g);
      }
      for (const u of donors(a,f[0],f.at(-2),row,movement(f),tick)) {
        total += cost(u,row,depth+1);
        append(row,u);
      }
      if ((bytes+=key.length+48)>2400000) throw Error("计数缓存已满");
      memo.set(key,total);
      return total;
    }
    return w => {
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
      try { result.push(weight(w).toString()); }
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
    let a = seed(m-1);
    const weight = counter(prefix,tick);
    for (let j=0; j<m; j++) {
      const want = BigInt(ds[j]);
      let w = a[j], v = weight(w);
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
  // Group consecutive increasing histories with a shared destination.
  // This is lossless for arbitrary words. It need not reproduce creation batches.
  function sheets(word) {
    const res=[];
    for (const t of word) {
      const f=t[1], last=res.at(-1), old=last?.at(-1)[1];
      let same=old && old.length===f.length;
      if (same) for (let i=0;i<f.length;i+=2) {
        if (f[i]>=old[i] || f[i+1]!==old[i+1]) { same=false; break; }
      }
      if (same) last.push(t); else res.push([t]);
    }
    return res.map(group=>group.reverse());
  }
  function tables(a,kind="plain") {
    if (a===TOP||!a.length) return text(a);
    const html=kind==="html", tex=kind==="tex";
    const sup=h=>!h?"":html?"<sup>"+h+"</sup>":tex?"^{"+h+"}":"^"+h;
    function sheet(group) {
      const g=group[0][1], lines=[];
      if (group.length===1&&g.length===2) return g[0]+sup(group[0][0]);
      for (let i=0;i<g.length;i+=2) {
        const left=group.map(([h,f])=>String(f[i])+(i?"":sup(h)));
        if (html) {
          const cells=left.map(s=>'<td style="border:0;text-align:right;padding:0 .13em">'+s+'</td>').join("");
          lines.push('<tr style="background:none;border:0">'+cells+'<td style="border:0;border-left:1px solid currentColor;text-align:right;padding:0 .16em">'+g[i+1]+'</td></tr>');
        } else if (tex) lines.push(left.join("&")+"&"+g[i+1]);
        else lines.push(left.join(",")+"|"+g[i+1]);
      }
      if (html) return '<span style="display:inline-flex;vertical-align:middle;align-items:center;border-left:1px solid currentColor;border-right:1px solid currentColor;border-radius:.28em;padding:0 .04em;margin:0 .06em"><table style="display:inline-table;line-height:1.1;border:0;border-spacing:0;border-collapse:collapse;margin:0;background:none;color:inherit;font:inherit"><tbody>'+lines.join("")+'</tbody></table></span>';
      if (tex) return "\\left(\\begin{array}{"+"r".repeat(group.length)+"|r}"+lines.join("\\\\")+"\\end{array}\\right)";
      return "("+lines.join("/")+")";
    }
    const l=tex?"\\left[":"[", r=tex?"\\right]":"]";
    return a.map(w=>l+sheets(w).map(sheet).join(tex?"\\,":";")+r).join("");
  }
  function parseTables(input) {
    if (input.length>MAX_UNITS*10) throw Error("输入过长");
    let j=-1;
    const s=input.replace(/\s/g,"").replace(/\[([^\[\]]*)\]/g,(_,w)=>{
      ++j;
      if (!w) return "[]";
      const parts=w.split(";").map(t=>{
        if (!t.startsWith("(")) return t;
        if (!t.endsWith(")")) throw Error("缺右括号");
        const rows=t.slice(1,-1).split("/").map(r=>{
          const parts=r.split("|");
          if (parts.length!==2 || !/^\d+$/.test(parts[1])) throw Error("目标列写在竖线右边");
          return [parts[0].split(","),parts[1]];
        });
        const width=rows[0][0].length;
        if (Number(rows.at(-1)[1])!==j||rows.some(([r])=>r.length!==width))
          throw Error("各行等长，末行目标为本列");
        const cols=[];
        for (let k=width-1;k>=0;k--) {
          const top=/^(\d+)(\^\d+)?$/.exec(rows[0][0][k]);
          if (!top) throw Error("源列上标写在首行");
          const pairs=rows.map(([r,v],i)=>{
            const u=i?r[k]:top[1];
            if (!/^\d+$/.test(u)) throw Error("地址须为自然数");
            return i===rows.length-1?u:u+">"+v;
          });
          cols.push(pairs.join(",")+(top[2]||""));
        }
        return cols.join(";");
      });
      return "["+parts.join(";")+"]";
    });
    return parse(s);
  }
  const notation = {
    id: "mcs-grouped-fan-20261212", name:"多列 MCS 分组候选", simple_name:"多列 MCS 分组",
    description: [
      "新表只登记切点所在组的对应。搬运整列时所有地址都有像。用本版的 TOP 或 Pn 重新开始。",
      "第 b 份产生新增对应时，前 b 份位置从近到远分别指向当前份。多列对应视图将共同目标放在竖线右边，左边每列上标写在第一行。最左边的源最后写入，优先控制。",
      "列号从 0 起。0>2,1 表示 0 映到 2、1 映到本列。省略上标表示 0。正上标 h 引用第 h−1 列，引用首个源地址时为开放层级。",
      "竖排箭头把每张多对映射画成两列，每行一对，右上角标整张表的层级。单对仅写源地址。",
      "可输入 TOP 或 P1、P2 等种子。列表只检验语法，计数序列从标准种子恢复。",
      "候选记号。计算受网页上限约束，计数未算完的后缀显示问号。"
    ],
    display: {name:"列表", plain:text, html:a=>text(a).replaceAll(">","&gt;"), from_display:parse},
    display_equiv: {
      "多列对应": {name:"多列对应",plain:a=>tables(a),html:a=>tables(a,"html"),latex:a=>tables(a,"tex"),from_display:parseTables},
      "计数序列": {plain:counts,html:counts,from_display:fromCounts},
      "竖排箭头": {name:"竖排箭头",plain:a=>arrows(a),html:arrowSVG,latex:a=>arrows(a,true),from_display:parseArrows}
    },
    compare, FS:fs, FS_alter:fs, FS_short:fs, is_limit:a=>a===TOP || !!a.at(-1)?.length,
    init:()=>[TOP,seed(3),seed(2),fs(seed(2),3),fs(seed(2),1),seed(1),fs(seed(1),3),fs(seed(1),2),fs(seed(1),1),seed(0),[]]
  };
  if (typeof register_notation === "function") register_notation(notation);
  if (typeof module !== "undefined" && module.exports) module.exports = notation;
})();
