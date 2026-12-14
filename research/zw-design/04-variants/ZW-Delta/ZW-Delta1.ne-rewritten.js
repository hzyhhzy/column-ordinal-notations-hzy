/* ZW-Δ1. NE-Rewritten. No dependencies.
 * The mathematical rule is in zw_delta1.py. Arrays here are ordinary counts.
 * Shared prefixes and lazy returns are representation optimizations only.
 */
(() => {
  "use strict";
  const TOP = null, WIDTH = 24000, empty = {size:0,rows:[]};
  const one = {h:1,W:empty,p:-1};
  function limit() { throw new RangeError("ZW-Δ1 网页计算上限，请减小输入长度或展开指标"); }
  function nat(v) {
    if (!Number.isSafeInteger(v) || v < 0) throw new RangeError("指标须为非负安全整数");
    return v;
  }
  function meter() {
    const end = Date.now()+1500;
    let cells = 4500000, ticks = 0;
    return (k=1) => {
      cells -= k;
      if (cells<0 || ((++ticks & 127)===0 && Date.now()>end)) limit();
    };
  }
  function seed(n) {
    if (nat(n)>WIDTH) limit();
    return Array.from({length:n},(_,i)=>i+1);
  }
  function live(e) { return e.i>=0 && (!e.f || e.f[e.i]===e.i); }
  function count(a,x) { return x.h + (x.p<0 ? 0 : a[x.p]-1); }

  // A table owns a prefix of rows. A pending activated return has an
  // already materialized right table, and a possibly pending left table.
  // An identity is encoded by null. Only the first size(source) entries
  // of an injection are used; many identity images share the same array.
  function rows(table,A,pay) {
    if (table.rows) return table.rows;
    const stack = [];
    for (let z=table; !z.rows; z=z.V) stack.push(z);
    while (stack.length) {
      const z = stack.pop(), {V,W,e}=z, m=V.size, L=W.size;
      pay(m+2*L);
      const pivot = A[V.rows[e.i].t].h, u=new Int32Array(L);
      for (let k=0;k<L;k++) u[k]=k<e.i?k:m+k;
      for (let k=e.i+1;k<m;k++) if (A[V.rows[k].t].h < pivot)
        u[e.f ? e.f[k] : k] = k;
      const out=V.rows.slice(0,m);
      for (let k=0;k<L;k++) {
        const {t,i,f}=W.rows[k];
        let image=u;
        if (f) {
          const len=A[t].W.size;
          pay(len);
          image=new Int32Array(len);
          for (let j=0;j<len;j++) image[j]=u[f[j]];
        }
        out.push({t,i,f:image});
      }
      z.rows=out;
      z.V=z.W=z.e=null;
    }
    return table.rows;
  }

  function next(stream,pos,A,pay) {
    if (!stream) return {h:pos+1,W:empty,p:-1};
    const {x,start}=stream, {h,W,p}=x, j=pos-start;
    if (h>3) {
      if (!j) return {h:h-1,W,p};
      if (j===1) {
        pay(2*W.size+1);
        stream.batch=rows(W,A,pay).slice(0,W.size);
        stream.cuts=[-1];
        stream.batch.forEach((r,k)=>{ if(A[r.t].W.size===k) stream.cuts.push(k); });
      }
      const i = j<=stream.cuts.length ? stream.cuts[j-1] : (!W.size && h>4 ? 0 : stream.batch.length-1);
      stream.batch.push({t:pos-1,i,f:null});
      return {h:h-1,W:{size:stream.batch.length,rows:stream.batch},p};
    }
    if (h===3) {
      if (j===1) {
        pay(W.size);
        stream.later=rows(W,A,pay).slice(0,W.size).some(live)?W:empty;
      }
      return {h:2,W:j?stream.later:W,p:j?pos-1:p};
    }
    if (h!==2) throw new RangeError("后继没有下一列");
    const width=W.size+1, k=j%width;
    if (!k) return p<0 ? one : A[p];
    const e=rows(W,A,pay)[k-1], t=A[e.t];
    if (!live(e)) return t;
    return {h:t.h,W:{size:t.W.size+W.size,V:t.W,W,e},p:j>=width?pos-width:p};
  }

  function read(a,pay) {
    if (a.length>WIDTH) limit();
    const A=[];
    let stream=null;
    for (let k=0;k<a.length;k++) {
      pay();
      const v=nat(a[k]);
      let x=next(stream,k,A,pay);
      const top=count(a,x);
      if (!v || v>top) throw new RangeError("ZW-Δ1 第 "+(k+1)+" 列只能取 1 至 "+top);
      for (let z=top; z>v; z--) {
        pay();
        stream={x,start:k};
        x=next(stream,k,A,pay);
      }
      A.push(x);
    }
    return A;
  }

  function fs(a,n,pay) {
    nat(n);
    if (a===TOP) return seed(n);
    if (a.length>WIDTH) limit();
    const b=a.slice(0,-1), c=a.at(-1);
    if (!a.length || !n || c===1) return b;
    if (n>WIDTH-b.length) limit();
    const A=read(a,pay), {h,W,p}=A.at(-1);
    if (h>2) {
      for (let j=0;j<n;j++) b.push(c-1+(h===3?j:0));
      return b;
    }
    if (n>Math.floor((WIDTH-b.length)/(1+W.size))) limit();
    const R=rows(W,A,pay), base=p<0 ? 1 : a[p];
    for (let j=1;j<=n;j++) {
      b.push(base);
      for (let k=0;k<W.size;k++) {
        const e=R[k];
        b.push(live(e)?base+j*(A[e.t].h-1):a[e.t]);
      }
    }
    return b;
  }

  const FS=(a,n)=>fs(a,n,meter());
  const label=a=>a===TOP ? "Limit of ZW-Δ1" : a.length?a.join(","):"0";
  const latex=a=>a===TOP ? "\\mathrm{Limit\\ of\\ ZW\\text{-}}\\Delta_{1}" : label(a);
  function compare(a,b) {
    if (a===b) return 0;
    if (a===TOP || b===TOP) return a===TOP?1:-1;
    for (let k=0;k<Math.min(a.length,b.length);k++)
      if (a[k]!==b[k]) return a[k]<b[k]?-1:1;
    return Math.sign(a.length-b.length);
  }

  function table(a) {
    if (a===TOP || !a.length || a.length>700) return label(a);
    const pay=meter(), A=read(a,pay);
    let out="", cells=0;
    for (const x of A) {
      if ((cells+=1+2*x.W.size)>6500) return label(a);
      const R=rows(x.W,A,pay), entries=[];
      for (let j=0;j<x.W.size;j++) {
        const {t,i,f}=R[j], m=A[t].W.size;
        if ((cells+=m)>6500) return label(a);
        const coords=Array.from({length:m},(_,r)=>f?f[r]:r);
        entries.push(t+"/"+i+"/"+(coords.join(".")||"-"));
      }
      out+="["+x.h+(x.p<0?"":"@"+x.p)+(entries.length?"|"+entries.join(";"):"")+"]";
    }
    return out;
  }

  function parse(raw) {
    if (String(raw).length>160000) limit();
    const s=String(raw).trim().replaceAll("，",",").replaceAll("；",";");
    const a=s.replace(/\s+/g,"");
    if (a==="0" || a==="[]" || a==="∅") return [];
    if (a.startsWith("[")) {
      const word=[];
      for (const match of a.matchAll(/\[(\d+)(?:@(\d+))?/g)) {
        const p=match[2]===undefined?-1:Number(match[2]);
        if (p>=word.length || word.length>700) throw new Error("基址必须指向左边");
        word.push(Number(match[1])+(p<0?0:word[p]-1));
      }
      if (!word.length || table(word)!==a) throw new Error("连线表与标准式不符");
      return word;
    }
    const pay=meter(), parts=s.split("["), head=parts.shift().trim();
    if (parts.length>2000) limit();
    let v;
    if (/^(TOP|ZW-?(Δ|Delta)1|Limit\s*of\s*ZW-?(Δ|Delta)1|∞)$/i.test(head)) v=TOP;
    else if (/^S\d+$/i.test(head)) v=seed(Number(head.slice(1)));
    else {
      const t=head.replace(/^\((.*)\)$/,"$1").trim().replace(/\s*,\s*/g,",").replace(/\s+/g,",");
      if (!/^\d+(,\d+)*$/.test(t)) throw new Error("可输入 TOP、S4[3][1] 或 1,2,3,3,3,2");
      v=t==="0"?[]:t.split(",").map(Number);
      read(v,pay);
    }
    for (const part of parts) {
      const idx=part.replace(/\s/g,"");
      if (!/^\d+\]$/.test(idx)) throw new Error("请用 [n] 取项");
      pay(1+(v?v.length:0));
      v=fs(v,Number(idx.slice(0,-1)),pay);
    }
    return v;
  }

  const notation={
    id:"zw-delta1-20261214", name:"ZW-Δ1", simple_name:"ZW-Δ1",
    description:[
      "计数按字典序比较。可输入 S4[3][1]、1,2,3,3,3,2 或 TOP[5][3][4][2][3]。指标从 0 起。",
      "每列为高度、表、基址。高 1 删尾。高 3 降到高 2 时，各份从前一份接起。若没有激活行，只有第一列保留原表。更高时按 ZW-r 生长，唯有从空表降到高 4 及以上时，除第一条外新线都切在 0。",
      "高 2 返回时，块首先写基址所指列，无基址就写 1。未激活的行照抄来源，激活的行从第二份起接到上一份同一位置。",
      "结构视图为 [高度@基址|来源/切口/下标表;…]。列号和表号从 0 开始，-1 表示无切口。过长时显示等价的计数串。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex,from_display:parse},
    display_equiv:{"连线表":{name:"连线表",plain:table,html:table,latex,from_display:parse}},
    compare,is_limit:a=>a===TOP || (a.length>0 && a.at(-1)>1),
    FS, FS_short:FS, FS_alter:FS,
    init:()=>[TOP,seed(7),seed(6),seed(5),seed(4),parse("S4[2][1]"),parse("S4[3][1]"),parse("S4[3][1][3]"),seed(3),seed(2),seed(1),[]]
  };
  if (typeof register_notation==="function") register_notation(notation);
  if (typeof module!=="undefined" && module.exports) module.exports=notation;
})();
