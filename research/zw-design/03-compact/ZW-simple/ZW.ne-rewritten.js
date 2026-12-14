/* ZW. The ordinary expressions are the digit arrays themselves.
 * No external files or libraries. TOP = null, zero = [].
 * The following limits are only for the interactive page.
 */
(() => {
  "use strict";
  const TOP = null, title = "Limit of ZW", MAX_WIDTH = 24000;
  function limit() { throw new RangeError("ZW 网页计算上限，请减小指标或输入长度"); }
  function nat(x) {
    if (!Number.isSafeInteger(x) || x < 0) throw new RangeError("需要自然数");
    return x;
  }
  function budget() {
    const until = Date.now() + 1200;
    let cells = 12000000, items = 1200000, ticks = 0;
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

  // The next column is requested only as a digit is being read.
  function* rows(d, W, pay) {
    if (d > 1) {
      let V = W;
      for (let j=0;;j++) {
        const t = [d,V];
        yield t;
        pay(V.length,V.length+1);
        const r = j < W.length ? -j-1 : Math.min(j,d);
        const f = new Int32Array(V.length);
        for (let k=0;k<f.length;k++) f[k] = k;
        V = V.concat([[t,r,f]]);
      }
    }
    for (;;) {
      yield [1,[]];
      for (const [[g,V],r,f] of W) {
        const i = -r-1;
        const s = r >= 0 ? r :
          i === f[i] && i === V[i][2].length && -g <= V[i][1] && V[i][1] < 0 ? g : 0;
        if (!s) { yield [g,V]; continue; }
        pay(W.length, W.length + V.length);
        const u = new Int32Array(W.length);
        for (let x=0;x<W.length;x++) u[x] = V.length+x;
        for (let j=0;j<f.length;j++) {
          if (j < i) u[j] = j;
          else if (i < 0 || V[j][1] > V[i][1]) u[f[j]] = j;
        }
        const E = W.map(([t,q,m]) => {
          pay(m.length);
          const a = new Int32Array(m.length);
          for (let x=0;x<m.length;x++) a[x] = u[m[x]];
          return [t, Math.min(q,s-1), a];
        });
        yield [g, V.concat(E)];
      }
    }
  }

  function read(a, pay) {
    if (a.length > MAX_WIDTH) limit();
    const out = [];
    let scan = null;
    for (const d of a) {
      pay();
      const t = scan ? scan.next().value : [out.length+1,[]];
      if (nat(d) < 1 || d > t[0])
        throw new RangeError("ZW 第 " + (out.length+1) + " 列只能取 1 至 " + t[0]);
      if (d === t[0]) out.push(t);
      else {
        scan = rows(d,t[1],pay);
        out.push(scan.next().value);
      }
    }
    return out;
  }

  function fs(a,n,pay) {
    nat(n);
    if (a === TOP) return seed(n);
    if (a.length > MAX_WIDTH) limit();
    if (!a.length || n === 0 || a.at(-1) === 1) return a.slice(0,-1);
    if (n > MAX_WIDTH-a.length+1) limit();
    const h = a.at(-1);
    const block = h > 2 ? [h-1] : [1,...read(a,pay).at(-1)[1].map(e=>e[0][0])];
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
  const tex = a => a === TOP ? "\\mathrm{Limit\\ of\\ ZW}" : label(a);

  function table(a) {
    if (a === TOP || !a.length) return label(a);
    if (a.length > 700) return label(a);
    const A = read(a,budget()), col = new Map();
    let size = 0, text = "";
    for (const t of A) {
      const [h,W] = t, cells = [];
      for (const [b,r,f] of W) {
        size += f.length+2;
        if (size>6000) return label(a);
        cells.push(col.get(b)+"/"+r+"/"+(f.length ? f.join(".") : "-"));
      }
      text += "["+h+(cells.length ? "|"+cells.join(";") : "")+"]";
      col.set(t,col.size);
    }
    return text;
  }

  function parse(input) {
    if (String(input).length > 160000) limit();
    const raw = String(input).trim().replaceAll("，",",").replaceAll("；",";");
    const s = raw.replace(/\s+/g,"");
    const pay = budget();
    if (/^(?:TOP|ZW|LimitofZW|∞|S\d+)(?:\[\d+\])*$/i.test(s)) {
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
    id:"zw-short-20261214", name:"ZW", simple_name:"ZW",
    description:[
      "计数列按字典序比较。可输入 TOP、TOP[6][2][2][3][1]、S6 或 1,2,3。",
      "S6 表示 1,2,3,4,5,6。末位为 1 就删掉，末位大于 2 时换成 n 个小一的数。",
      "末位为 2 时，重复 n 份由 1 和各条线来源列高度组成的块。",
      "连线表每列写成 [高度|来源/整数/下标表;…]，从 0 编号，短横表示空表。过长时显示等价的数字串。"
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
