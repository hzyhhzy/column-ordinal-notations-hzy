/* ZW-r. The ordinary expressions are the digit arrays themselves.
 * No external files or libraries. TOP = null, zero = [].
 * The following limits are only for the interactive page.
 */
(() => {
  "use strict";
  const TOP = null, title = "Limit of ZW-r", MAX_WIDTH = 24000;
  function limit() { throw new RangeError("ZW-r 网页计算上限，请减小指标或输入长度"); }
  function nat(x) {
    if (!Number.isSafeInteger(x) || x < 0) throw new RangeError("需要自然数");
    return x;
  }
  function budget() {
    const until = Date.now() + 1200;
    let cells = 3600000, items = 1200000, ticks = 0;
    return (maps=0, lines=0) => {
      cells -= maps;
      items -= lines;
      if (cells < 0 || items < 0 || (++ticks % 128 === 0 && Date.now() > until)) limit();
    };
  }
  function seed(n) {
    if (nat(n) > MAX_WIDTH) limit();
    return Array.from({length:n}, (_,i)=>i+1);
  }

  // Immutable tables. A growth node appends a birth, a return node
  // joins two existing tables under a coordinate transport.
  const empty = {size:0};
  function flatten(V) {
    const stack=[[V,null]], result=[];
    while (stack.length) {
      const [t,path] = stack.pop();
      if (t.h) result.push({wire:t,path});
      else if (t.size) {
        stack.push([t.right,t.move ? {move:t.move,next:path} : path]);
        stack.push([t.left,path]);
      }
    }
    return result;
  }

  // Inverse coordinates at their final offsets. Across this route all
  // shifts sum to r-m. The exceptional pairs are disjoint per move.
  function image(slot,r,log) {
    const m=slot.wire.V.size, inv=new Int32Array(r), f=new Int32Array(m);
    let offset=r-m;
    for (let j=0;j<m;j++) inv[offset+j]=j+1;
    const apply=({shift,pairs})=>{
      const after=offset-shift;
      for (let j=0;j<pairs.length;j+=2) {
        const x=offset+pairs[j];
        if (x<r) {
          inv[after+pairs[j+1]]=inv[x];
          inv[x]=0;
        }
      }
      offset=after;
    };
    for (let p=slot.path;p;p=p.next) apply(p.move);
    for (let t=slot.since;t<log.length;t++) apply(log[t]);
    for (let x=0;x<r;x++) if (inv[x]) f[inv[x]-1]=x;
    return f;
  }

  function transfer(slot,r,prefix,log) {
    const {V,h,i}=slot.wire;
    if (i<0) return null;
    const pivot=prefix[i].wire;
    const f=image(slot,r,log);
    if (f[i]!==i) return null;
    const pairs=[];
    for (let j=0;j<i;j++) pairs.push(j,j);
    for (let j=i+1;j<f.length;j++) {
      if (prefix[j].wire.h<pivot.h) pairs.push(f[j],j);
    }
    return {shift:V.size,pairs};
  }

  // The ordinary numeric reader pays for a return only when changing
  // streams or reading the final digit. In these events the sum of r+1
  // is at most a.length. The optional table view also visits siblings.
  function read(a,pay,show) {
    const w=a.length;
    if (w>MAX_WIDTH) limit();
    const slots=new Array(2*w), log=[];
    let cuts=[-1], lo=w, W=empty, d=0, start=-1;
    for (let k=0;k<w;k++) {
      pay();
      const x=nat(a[k]), j=k-start-1;
      let h;
      if (!d) h=k+1;
      else if (d>1) {
        h=d;
        const wire={h,V:W,i:2*j<cuts.length ? cuts[j] : W.size-1,origin:k-1};
        cuts.push(W.size);
        slots[lo+W.size]={wire,path:null,since:log.length};
        W={size:W.size+1,left:W,right:wire};
      } else {
        const r=j%(W.size+1);
        if (r===W.size) h=1;
        else {
          const slot=slots[lo+r], V=slot.wire.V;
          h=slot.wire.h;
          const select=x<h || k+1===w;
          if (show || select) {
            pay(r+1);
            const prefix=flatten(V), move=transfer(slot,r,prefix,log);
            const t=move ? {size:V.size+W.size,left:V,right:W,move} : V;
            if (!select && x===h) {
              if (!show(x,t)) return null;
              continue;
            }
            if (move) {
              lo-=V.size;
              log.push(move);
            } else lo=w;
            W=t;
            cuts=[-1];
            for (let l=0;l<V.size;l++) {
              const row=prefix[l];
              if (row.wire.V.size===l) cuts.push(l);
              row.since=log.length;
              slots[lo+l]=row;
            }
          }
        }
      }
      if (x<1 || x>h)
        throw new RangeError("ZW-r 第 "+(k+1)+" 列只能取 1 至 "+h);
      if (show && !show(x,x===1 ? empty : W)) return null;
      if (x<h) { d=x; start=k; }
    }
    return slots.slice(lo,lo+W.size);
  }

  function fs(a,n,pay) {
    nat(n);
    if (a === TOP) return seed(n);
    if (a.length > MAX_WIDTH) limit();
    if (!a.length || n === 0 || a.at(-1) === 1) return a.slice(0,-1);
    if (n > MAX_WIDTH-a.length+1) limit();
    const h = a.at(-1);
    const block = h > 2 ? [h-1] : [1,...read(a,pay).map(s=>s.wire.h)];
    if (a.length-1 + block.length*n > MAX_WIDTH) limit();
    const b = a.slice(0,-1);
    for (let j=0;j<n;j++) for (const x of block) b.push(x);
    return b;
  }
  const FS = (a,n) => fs(a,n,budget());

  function compare(a,b) {
    if (a === b) return 0;
    if (a === TOP || b === TOP) return a === TOP ? 1 : -1;
    for (let i=0;i<Math.min(a.length,b.length);i++)
      if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
    return Math.sign(a.length-b.length);
  }

  const label = a => a === TOP ? title : a.length ? a.join(",") : "0";
  const tex = a => a === TOP ? "\\mathrm{Limit\\ of\\ ZW-r}" : label(a);

  function table(a) {
    if (a===TOP || !a.length || a.length>700) return label(a);
    const pay=budget();
    let size=0,text="";
    const ok = read(a,pay,(h,W) => {
      if (size+2*W.size>6000) return false;
      const cells=[], rows=flatten(W);
      for (let r=0;r<rows.length;r++) {
        const row=rows[r], e=row.wire;
        size+=e.V.size+2;
        if (size>6000) return false;
        row.since=0;
        const f=image(row,r,[]);
        cells.push(e.origin+"/"+e.i+"/"+(f.length ? f.join(".") : "-"));
      }
      text+="["+h+(cells.length ? "|"+cells.join(";") : "")+"]";
      return true;
    });
    return ok ? text : label(a);
  }

  function parse(input) {
    if (String(input).length > 160000) limit();
    const raw = String(input).trim().replaceAll("，",",").replaceAll("；",";");
    const s = raw.replace(/\s+/g,"");
    const pay = budget();
    if (/^(?:TOP|ZW-?r|LimitofZW-?r|∞|S\d+)(?:\[\d+\])*$/i.test(s)) {
      const [base,...indices] = s.split("[");
      let a = /^s/i.test(base) ? seed(Number(base.slice(1))) : TOP;
      if (indices.length > 2000) limit();
      for (const item of indices) {
        pay(0, a ? a.length : 0);
        a = fs(a,Number(item.slice(0,-1)),pay);
      }
      return a;
    }
    if (s === "0" || s === "∅" || s === "[]") return [];
    if (s.startsWith("[")) {
      const a = Array.from(s.matchAll(/\[(\d+)/g), m=>Number(m[1]));
      if (table(a) !== s) throw new Error("连线表与标准式不符");
      return a;
    }
    const t = raw.replace(/^\((.*)\)$/,"$1").trim().replace(/\s+/g," ").replace(/ *, */g,",").replaceAll(" ",",");
    if (!/^\d+(?:,\d+)*$/.test(t)) throw new Error("可输入 TOP、S6[2][2][3][1] 或 1,2,3");
    const a = t.split(",").map(Number);
    read(a,pay);
    return a;
  }

  const notation = {
    id:"zw-r-20261214", name:"ZW-r", simple_name:"ZW-r",
    description:[
      "计数列按字典序比较。可输入 TOP、TOP[6][2][2][3][1]、S6 或 1,2,3。",
      "S6 表示 1,2,3,4,5,6。末位为 1 就删掉，末位大于 2 时换成 n 个小一的数。",
      "末位为 2 时，重复 n 份由 1 和各条线来源列高度组成的块。批内编号 j 从 0 开始。j>0 时取生长前的第 j 个原位，若不存在就指上一行。",
      "连线表每列写成 [高度|来源/指针/下标表;…]，从 0 编号，指针 −1 表示本批第一条，短横表示空表。过长时显示等价的数字串。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex:tex,from_display:parse},
    display_equiv:{"连线表":{name:"连线表",plain:table,html:table,latex:tex,from_display:parse}},
    compare, is_limit:a=>a===TOP || a.length>0 && a.at(-1)>1,
    FS, FS_short:FS, FS_alter:FS,
    init:()=>[TOP,seed(8),seed(7),seed(6),parse("S6[2][2][3][1]"),seed(5),seed(4),seed(3),seed(2),seed(1),[]]
  };
  if (typeof register_notation === "function") register_notation(notation);
  if (typeof module !== "undefined" && module.exports) module.exports = notation;
})();
