/* WCSω · Wired Column System
 * An expression is a list of columns [[d,r],k,b,a,M].
 * The count word is a canonical name for a reachable expression.
 * Paste the entire file into NER's custom-notation editor.
 */
(() => {
  "use strict";
  const TOP = null, TITLE = "Limit of WCSω", MAX = 4096;
  const empty = [[0,0],0,0,0,[]];
  const digit = ([h]) => h[0] + h[1] || 1;
  const lower = ([d,r], j=0) => r>1 ? [d,r-1] : d>1 ? [d-1,j+1] : [0,0];
  const limit = h => h[0] || 1;
  const above = (p,q) => p[0] > q[0] || (p[0] === q[0] && p[1] >= q[1]);
  const cmpPair = (p,q) => p[0]-q[0] || p[1]-q[1];
  const eqMark = c => c[2] === c[3];

  function budget() {
    const until = Date.now()+800;
    let work=2500000;
    return (n=1) => {
      if ((work-=n)<0 || (n>200 || (work&1023)===0) && Date.now()>until)
        throw Error("WCSω 网页计算上限，请减小指标或宽度");
    };
  }

  function integer(n) {
    if (!Number.isSafeInteger(n) || n<0 || n>Number.MAX_SAFE_INTEGER-MAX-2)
      throw Error("WCSω 需要安全范围内的自然数");
    return n;
  }
  function seed(n) {
    integer(n);
    return n>1 ? [empty,[[n-1,1],1,0,0,[]]] : n ? [empty] : [];
  }
  function compare(a,b) {
    if (a===b) return 0;
    if (a===TOP || b===TOP) return a===TOP ? 1 : -1;
    for (let i=0;i<Math.min(a.length,b.length);i++) {
      const c = digit(a[i])-digit(b[i]);
      if (c) return Math.sign(c);
    }
    return Math.sign(a.length-b.length);
  }
  function cmpTable(M,N) {
    for (let i=0;i<Math.min(M.length,N.length);i++) {
      const c=cmpPair(M[i],N[i]);
      if (c) return c;
    }
    return M.length-N.length;
  }
  function slots(a,i) {
    const result=[];
    for (;i;i=a[i][2]) result.push(i);
    return result.reverse();
  }

  // For a mark p and possible argument v at x, follow f and g backwards
  // along THE SAME raw path. Each quadruple is visited at most once per
  // column. A base link can pass a search on, but cannot finish a path.
  function* controls(a,tick) {
    const w=a.length, x=w-1, h=a[x][0], k=limit(lower(h));
    let floor=1;
    while (floor<x && !above(a[floor][0],h)) floor++;
    if (floor===x) return;
    const V=slots(a,x), Z=V.filter(p=>a[p][1]<=k);
    const pending=Array.from(a,()=>new Set()), found=new Map(), done=[];
    // Encode four addresses in base w. w^4 <= 2^48.
    const code=(p,v,f,g)=>((p*w+v)*w+f)*w+g;
    function add(t,M) {
      if (t<floor || !above(a[t][0],h)) return;
      tick(2*M.length+1);
      const m=M.filter(([u])=>a[u][1]<=k);
      if (!found.has(t)) found.set(t,new Map());
      found.get(t).set(m.join(),m);
    }
    for (const p of V) {
      const [,l,,t,M]=a[p];
      add(t,M);
      if (!eqMark(a[p])) continue;
      tick(l===1 ? 1 : V.length);
      if (l===1) pending[x].add(code(p,0,p,0));
      else for (const v of V) if (a[v][1]===l-1) pending[x].add(code(p,v,p,v));
    }
    for (let i=x;i>floor;i--) {
      const [,,b,t,M]=a[i];
      if (pending[i].size) {
        const pre=new Map([[0,[0]]]);
        if(t>=floor) for (const [u,v] of M) {
          if (!pre.has(v)) pre.set(v,[]);
          pre.get(v).push(u);
        }
        for (const key of pending[i]) {
          tick(3);
          const g=key%w, f=Math.floor(key/w)%w;
          const v=Math.floor(key/(w*w))%w, p=Math.floor(key/(w*w*w));
          if (b>floor && f!==i && g!==i) pending[b].add(key);
          if (!pre.has(f) || !pre.has(g)) continue;
          for (const e of pre.get(f)) for (const u of pre.get(g)) {
            tick(2);
            if (t>floor) pending[t].add(code(p,v,e,u));
            if (e===p && above(a[t][0],h)) {
              tick(V.length);
              const diag=[];
              for (const l of V) { if (l>=p) break; diag.push([l,l]); }
              if (v && !(u===v && u<p)) {
                diag.push([u,v]); diag.sort(cmpPair);
              }
              add(t,diag);
            }
          }
        }
        pending[i].clear();
      }
      // All paths starting at i-1 have now been seen.
      if (found.has(i-1)) {
        const group=Array.from(found.get(i-1).values()).sort(cmpTable);
        for (const m of group) {
          done.push([i-1,m]);
          yield [i-1,m,Z[0]];
        }
      }
    }
    for (let j=1;j<Z.length;j++) for (const [t,M] of done) yield [t,M,Z[j]];
  }

  // 'stop' truncates unused siblings only when reconstructing a word.
  function widen(a,n,tick,stop=Infinity) {
    if (a===TOP) return seed(n);
    if (!a.length || !n || !a.at(-1)[0][0]) return a.slice(0,-1);
    const x=a.length-1, h=a[x][0], out=a.slice();
    out[x]=[lower(h),...a[x].slice(1)];
    const stream=controls(a,tick);
    let last=x;
    function append(col) {
      if (out.length>=MAX) throw Error("WCSω 网页列数上限");
      tick(5+col[4].length);
      out.push(col);
    }
    for (let j=1;j<n && out.length<stop;j++) {
      const row=lower(h,j), L=limit(row);
      const id=slots(out,last).filter(p=>out[p][1]<=L).map(p=>[p,p]);
      append([row,Math.min(j,L),last,last,id]);
      last=out.length-1;
      if (out.length===stop) break;
      const choice=stream.next().value;
      if (choice) {
        const [t,M,z]=choice, rev=M.map(([u,v])=>[v,u]);
        rev.push([z,out.length]);
        append([a[t][0],a[z][1],t,x,rev.sort(cmpPair)]);
      }
    }
    return out;
  }
  const fs=(a,n)=>widen(a,integer(n),budget());

  // Standard-word inverse. Unchanged-width runs of [1] are one subtraction.
  function recover(c,tick) {
    if (!c.length) return [];
    if (c.length>MAX || c[0]!==1 || c.some(i=>integer(i)===0))
      throw Error("WCSω 计数序列不合法");
    if (c.length===1) return [empty];
    let a=seed(c[1]+1);
    for (let i=1;i<c.length;i++) {
      const target=c[i];
      if (digit(a[i])<target) throw Error("WCSω 非标准式，检查第 "+i+" 列");
      if (digit(a[i])>target) {
        const layer=Math.min(a[i][0][0],target);
        a=a.slice(0,i+1);
        a[i]=[[layer,target+1-layer],...a[i].slice(1)];
        a=widen(a,c.length-i,tick,c.length);
      }
    }
    return a;
  }
  const counts=a=>a===TOP ? TITLE : a.length ? a.map(digit).join(",") : "0";
  const height=([d,r])=>d ? d+"."+r : "0";
  const wires=M=>M.map(([s,t])=>s+"→"+t);
  function column(c,i) {
    if (!i) return "[]";
    const [h,k,b,t,M]=c;
    return "["+height(h)+":"+k+":"+b+(b===t ? "" : ","+t+";"+wires(M).join(","))+"]";
  }
  const list=a=>a===TOP || !a.length ? counts(a) : a.map(column).join("");
  function parse(input) {
    const s=String(input).trim().replaceAll("，",",").replaceAll("->","→");
    if (s.length>2500000) throw Error("WCSω 网页输入过长");
    if (/^(TOP|WCSω|Limit of WCSω|∞)$/i.test(s)) return TOP;
    if (s==="0" || s==="∅") return [];
    const tick=budget();
    if (/^S\d+(?:\[\d+\])*$/i.test(s)) {
      const [n,...tail]=s.match(/\d+/g).map(Number);
      if (tail.length>MAX) throw Error("WCSω 展开次数超限");
      let a=seed(n);
      for (const j of tail) { tick(a.length); a=widen(a,integer(j),tick); }
      return a;
    }
    if (s.startsWith("[]")) {
      const exact=s.replace(/\s/g,""), word=[1];
      for (const m of exact.matchAll(/\[(\d+)(?:\.(\d+))?:[^\[\]]+\]/g)) {
        word.push(m[2] ? integer(+m[1])+integer(+m[2]) : 1);
        if(word.length>MAX) throw Error("WCSω 网页列数上限");
      }
      const a=recover(word,tick);
      if (list(a)!==exact) throw Error("WCSω 列数据不符合标准式");
      return a;
    }
    if (!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s)) throw Error("输入计数序列、列表、S4 或 TOP");
    return recover(s.split(/[\s,]+/).map(Number),tick);
  }

  const mathTop="\\mathrm{Limit\\ of\\ WCS}_{\\omega}";
  function listTeX(a) {
    if (a===TOP) return mathTop;
    return list(a).replaceAll("→","\\to ").replaceAll(":","{\\colon}");
  }
  // Each matrix column shows count, height, level, base, source and wires.
  // Even identity tables are fully expanded in this view.
  function matrix(a) {
    if (a===TOP || !a.length) return counts(a);
    let s='<span style="display:inline-flex;align-items:stretch;vertical-align:middle;line-height:1.14;'+
      'font-variant-numeric:tabular-nums;white-space:nowrap">';
    function panel(values,shade,label) {
      s+='<span title="'+label+'" style="display:flex;flex-direction:column;text-align:center;'+
        'padding:.1em .32em;background:'+shade+'">';
      values.forEach((v,i)=>{
        const style=i===0?'font-weight:600;border-bottom:1px solid currentColor':
                    i===5?'opacity:.9;padding-top:.12em;font-size:.79em':'font-size:.84em';
        s+='<span style="'+style+'">'+v+'</span>';
      });
      s+="</span>";
    }
    panel(["c","H","k","b","a","M"],"transparent","计数 · 高度 · 层 · 底列 · 来源 · 配对");
    a.forEach((c,i)=>{
      const [h,k,b,t,M]=c, mark=eqMark(c);
      const color=!i?'transparent':mark?'rgba(29,153,159,.12)':'rgba(199,118,55,.14)';
      const info=i ? [digit(c),height(h),k+(mark?"*":""),b,t,wires(M).join("<br>") || "·"] :
        ["1","0","·","·","·","·"];
      panel(info,color,"第 "+i+" 列 "+column(c,i));
    });
    return s+"</span>";
  }
  function matrixTeX(a) {
    if (a===TOP || !a.length || a.length>64) return listTeX(a);
    const rows=[["c"],["H"],["k"],["b"],["a"],["M"]];
    a.forEach((c,i)=>{
      const [h,k,b,t,M]=c, mark=eqMark(c);
      const rel=M.length ? "\\begin{smallmatrix}"+
        M.map(([u,v])=>u+"\\to "+v).join("\\\\")+"\\end{smallmatrix}" : "\\cdot";
      const values=i ? [digit(c),height(h),k+(mark?"^{*}":""),b,t,rel] :
        [1,0,"\\cdot","\\cdot","\\cdot","\\cdot"];
      values.forEach((v,j)=>rows[j].push(v));
    });
    return "\\begin{bmatrix}"+rows.map(r=>r.join("&")).join("\\\\")+"\\end{bmatrix}";
  }

  // Arcs above the nodes lead to b. If a differs from b, a lower arc
  // leads to a. Keep all columns and both pointers, even on long terms.
  function diagram(a) {
    if (a===TOP || !a.length) return counts(a);
    const X=[],R=[],paths=[],nodes=[],labels=[];
    let width=0, up=0, down=0;
    const teal="#168586", copper="#c36c32";
    for (let i=0;i<a.length;i++) {
      const c=a[i], r=Math.max(8,3.8*String(c[1]).length+4);
      const half=Math.max(16,5*String(digit(c)).length+7,r+7,4*String(i).length+4);
      X.push(width+half); R.push(r); width+=2*half;
    }
    function arc(i,j,sign,color) {
      const l=X[j],r=X[i], dy=sign*(R[i]+1);
      const h=17+11*Math.log2(i-j)+1.6*(i-j);
      const peak=sign*(h+Math.max(R[j],R[i]));
      if (sign<0) up=Math.max(up,-peak); else down=Math.max(down,peak);
      const end=sign*(R[j]+2);
      const d="M"+r+" "+dy+"C"+r+" "+peak+" "+l+" "+peak+" "+l+" "+end;
      paths.push('<path d="'+d+'" stroke="'+color+'" stroke-width="1.45" opacity=".86"/>'+
        '<path d="M'+(l-2.3)+' '+(end+sign*4.5)+'l2.3 '+(-sign*4.5)+' 2.3 '+(sign*4.5)+
        '" stroke="'+color+'" stroke-width="1.4"/>');
    }
    a.forEach((c,i)=>{
      const [h,k,b,t,M]=c, mark=eqMark(c);
      if (i) {
        arc(i,b,-1,teal);
        if (t!==b) arc(i,t,1,copper);
      }
      const x=X[i], r=R[i], col=i?(mark?teal:copper):"currentColor";
      const tool=i ? "列 "+i+"　高度 "+height(h)+"　b="+b+"　a="+t+"　"+wires(M).join(" ") : "0";
      nodes.push('<g><title>'+tool+'</title><circle cx="'+x+'" cy="0" r="'+r+'" '+
        'stroke="'+col+'" stroke-width="1.4" fill="'+(mark&&i?col:"none")+'"/>'+
        '<text x="'+x+'" y="4" font-size="12" fill="'+(mark&&i?"white":col)+'">'+
        (i?k:"·")+'</text></g>');
    });
    up=Math.max(up,11); down=Math.max(down,11);
    for (let i=0;i<a.length;i++) {
      labels.push('<text x="'+X[i]+'" y="'+(-up-4)+'" font-size="16">'+digit(a[i])+'</text>'+
        '<text x="'+X[i]+'" y="'+(down+12)+'" opacity=".65" font-size="11">'+i+'</text>');
    }
    const high=up+21, tall=high+down+17;
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 -'+high+' '+width+' '+tall+
      '" width="'+width/16+'em" height="'+tall/16+'em" role="img" aria-label="'+counts(a)+
      '" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums">'+
      '<g stroke-linecap="round" fill="none">'+paths.join("")+'</g>'+
      '<g fill="currentColor" text-anchor="middle">'+nodes.join("")+labels.join("")+'</g></svg>';
  }
  const notation={
    id:"wired-column-system-omega-20261212", name:"WCSω", simple_name:"WCSω",
    description:[
      "默认只显示计数，按数字字典序比较。输入 1,4 或 S4，试试 S4[4][2][2] 和 S4[3][2][5][1]。顶端输入 TOP。",
      "列表从第 0 列起。[d.r:k:b] 是标记，a=b，省去恒等表。[d.r:k:b,a;u→v,…] 是返回。空高度用 0 表示。",
      "矩阵按列给出计数、高度、层、底列、来源和完整配对表。星号表示标记。",
      "双亲图上方是计数，圆内是层号，下方是列号。上弧指向 b，下弧在 a 不同时指向 a。悬停可查看配对表。"
    ],
    display:{name:"计数序列",plain:counts,html:counts,latex:a=>a===TOP?mathTop:counts(a),from_display:parse},
    display_equiv:{
      "列表":{name:"列表",plain:list,html:list,latex:listTeX,from_display:parse},
      "矩阵":{name:"矩阵",plain:list,html:matrix,latex:matrixTeX,from_display:parse},
      "双亲图":{name:"双亲图",plain:list,html:diagram,latex:listTeX,from_display:parse}
    },
    compare, is_limit:a=>a===TOP || !!a.at(-1)?.[0][0],
    FS:fs, FS_alter:fs, FS_short:fs,
    init:()=>[TOP,...[6,5,4,3,2,1,0].map(seed)],
    debug:{slots,controls:a=>controls(a,budget()),counts,list}
  };
  if (typeof register_notation==="function") register_notation(notation);
  if (typeof module!=="undefined" && module.exports) module.exports=notation;
})();
