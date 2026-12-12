/* WBM · Wired Bashicu Matrices
 * NER custom notation. No external scripts. Expressions use JSON data only.
 * Column [d,P,q,b,a,M]. A triple [k,u,v] pairs level k of u with level k of v.
 * Readout and the inverse use exact integers, including beyond 2^53.
 */
(() => {
  "use strict";
  const TOP=null, title="Limit of WBM", empty=[0,[],0,0,0,[]];
  const MAX_WIDTH=4096, MAX_UNITS=350000, MAX_D=1000000000;
  const marked=c=>c[3]===c[4];
  const triple=(x,y)=>x[0]-y[0] || x[1]-y[1] || x[2]-y[2];
  function lex(M,N) {
    for(let i=0;i<Math.min(M.length,N.length);++i) {
      const v=triple(M[i],N[i]);
      if(v) return v;
    }
    return M.length-N.length;
  }
  function strictSubset(M,N) {
    if(M.length>=N.length) return false;
    let i=0;
    for(const t of N) if(i<M.length && !triple(t,M[i])) ++i;
    return i===M.length;
  }
  function budget() {
    const until=Date.now()+1100;
    let work=4200000, calls=0;
    return (n=1)=>{
      work-=n;
      if(work<0 || ((++calls%1024===0 || n>500) && Date.now()>until))
        throw Error("WBM 网页计算上限，请减小指标或宽度");
    };
  }
  function integer(n) {
    if(!Number.isSafeInteger(n) || n<0) throw Error("需要自然数指标");
    return n;
  }
  function seed(n) {
    if(integer(n)>MAX_D+2) throw Error("WBM 网页层数上限");
    return n<2 ? (n ? [empty] : []) : [empty,[n-1,[0],1,0,0,[]]];
  }
  function spine(A,i) {
    const v=[];
    for(;i;i=A[i][3]) v.push(i);
    return v.reverse();
  }

  // Matrix mountain. f[i][j] counts the row-j suffix on column i.
  function towers(A) {
    const f=[];
    for (const [d,P] of A) {
      const row=new Array(P.length+1);
      row[P.length]=1n;
      for(let j=P.length-1;j>=0;j--) {
        const u=P[j];
        row[j]=row[j+1]+(A[u][0]===d ? (f[u][j]??1n) : 1n);
      }
      f.push(row);
    }
    return f;
  }
  const digit=(c,w)=>BigInt(c[0]||1)+w[0]-1n;
  function read(A) {
    const f=towers(A);
    return A.map((c,i)=>digit(c,f[i]));
  }
  const counts=A=>A===TOP ? title : A.length ? read(A).join(",") : "0";
  function compare(A,B) {
    if(A===B) return 0;
    if(A===TOP || B===TOP) return A===TOP ? 1 : -1;
    const n=Math.min(A.length,B.length);
    const a=read(A.slice(0,n)), b=read(B.slice(0,n));
    for(let i=0;i<n;i++) if(a[i]!==b[i]) return a[i]<b[i] ? -1 : 1;
    return Math.sign(A.length-B.length);
  }

  function returns(A,tick) {
    const x=A.length-1, [d,,q]=A[x];
    if(d<2 || q<2) return [];
    let lo=1;
    while(lo<x && (A[lo][0]!==d || A[lo][2]<q)) lo++;
    if(lo===x) return [];
    const V=spine(A,x), families=new Map(), cache=new Map();
    function table(i) {
      if(!marked(A[i])) return A[i][5];
      if(cache.has(i)) return cache.get(i);
      const U=spine(A,A[i][3]), M=[];
      tick(d*(U.length+1)*3);
      for(let k=1;k<=d;k++) for(const u of U) M.push([k,u,u]);
      cache.set(i,M);
      return M;
    }
    // p=0 is an original wire. For a derived wire retain its earliest mark.
    function add(t,M,p) {
      if(A[t][2]<q) return;
      tick(3*M.length+2);
      if(!families.has(t)) families.set(t,new Map());
      const group=families.get(t), key=M.join();
      if(!group.has(key) || group.get(key).p>p) group.set(key,{M,p});
    }
    for (const p of V) if(A[A[p][4]][2]>=q) add(A[p][4],table(p),0);

    // Reverse search at fixed level k. A quadruple (p,v,f,g) is packed in
    // base w (w^4 <= 2^48). Never combine walks along different raw paths.
    const w=A.length, code=(p,v,f,g)=>((p*w+v)*w+f)*w+g;
    tick(d*(w+V.length));
    for(let k=1;k<=d;k++) {
      const todo=new Map();
      function put(i,key) {
        if(i<=lo) return;
        if(!todo.has(i)) todo.set(i,new Set());
        todo.get(i).add(key);
      }
      for(const p of V) if(marked(A[p])) {
        if(k===1) put(x,code(p,0,p,0));
        else {
          tick(V.length*2);
          for(const v of V) put(x,code(p,v,p,v));
        }
      }
      for(let i=x;i>lo;i--) {
        if(!todo.has(i)) continue;
        const b=A[i][3], t=A[i][4];
        const pre=new Map(), arg=new Map([[0,[0]]]);
        if(t>=lo) {
          const M=table(i); tick(M.length+1);
          for(const [h,u,v] of M) {
            if(h!==k && h!==k-1) continue;
            const m=h===k ? pre : arg;
            if(!m.has(v)) m.set(v,[]);
            m.get(v).push(u);
          }
        }
        for(const key of todo.get(i)) {
          tick(3);
          const g=key%w, f=Math.floor(key/w)%w;
          const v=Math.floor(key/(w*w))%w, p=Math.floor(key/(w*w*w));
          if(i!==f && i!==g) put(b,key);
          if(!pre.has(f) || !arg.has(g)) continue;
          for(const e of pre.get(f)) for(const u of arg.get(g)) {
            tick(3);
            put(t,code(p,v,e,u));
            if(e===p && A[t][2]>=q) {
              let M=table(p);
              if(k>1 && !(u===v && u<p)) M=M.concat([[k-1,u,v]]).sort(triple);
              add(t,M,p);
            }
          }
        }
        todo.delete(i);
      }
    }

    const result=[];
    for(const t of Array.from(families.keys()).sort((i,j)=>i-j)) {
      const choices=Array.from(families.get(t).values()).sort((a,b)=>lex(a.M,b.M));
      for(const {M,p} of choices) {
        if(p && choices.some(b=>{
          tick(1+(b.M.length>M.length ? b.M.length : 0));
          return strictSubset(M,b.M);
        })) continue;
        let carry;
        if(p) carry=[p];
        else {
          const image=new Set(M.map(([h,,v])=>h*w+v));
          tick(d*V.length);
          carry=V.filter(z=>{
            for(let k=1;k<=d;k++) if(!image.has(k*w+z)) return true;
            return false;
          });
          if(!carry.length) carry=[x];
        }
        const inv=M.map(([h,u,v])=>[h,v,u]);
        for(const z of carry) result.push([t,inv,z]);
      }
    }
    return result;
  }

  function widen(A,n,tick,stop=Infinity) {
    if(A===TOP) return seed(n);
    if(!A.length || n===0 || !A.at(-1)[0]) return A.slice(0,-1);
    const x=A.length-1, [d,P,q,b,a,M]=A[x], p=P.at(-1), r=P.length-1;
    const base=x-p;
    if(Math.min(stop,x+n*base)>MAX_WIDTH) throw Error("WBM 网页列数上限");
    // Cropping inside the first matrix block needs no return search.
    const extra=stop<=x+base ? [] : returns(A,tick), width=base+extra.length;
    if(Math.min(stop,x+n*width)>MAX_WIDTH) throw Error("WBM 网页列数上限");
    const shift=(i,j)=>!j || i<p ? i : x+(j-1)*width+i-p;
    const parents=i=>A[i][0]===d ? A[i][1] : [];
    let last=0;
    const out=A.slice(0,x);
    let units=0;
    for(const c of out) units+=c[1].length+3*c[5].length+1;
    function push(c) {
      const u=c[1].length+3*c[5].length+1;
      tick(u); units+=u;
      if(units>MAX_UNITS) throw Error("WBM 网页表格容量上限");
      out.push(c);
    }
    for(let j=1;j<=n;j++) {
      for(let i=p;i<x;i++) {
        const T=i===p ? P.slice(0,r).map(u=>shift(u,j-1)).concat(parents(p).slice(r))
                      : parents(i).map(u=>shift(u,j));
        const y=out.length;
        if(!T.length) {
          const t=j===1 ? 0 : shift(i,j-1);
          push(d===1 ? empty : [d-1,Array(j).fill(t),j,t,t,[]]);
        } else {
          const h=Math.min(T.length,Math.max(0,q-1));
          push(y===x ? [d,T,h,b,a,M] : [d,T,h,last,last,[]]);
          last=y;
        }
        if(out.length===stop) return out;
      }
      for(const [t,inv,z] of extra) {
        tick(d+inv.length);
        const m=inv.slice();
        for(let k=1;k<=d;k++) m.push([k,z,out.length]);
        push([d,A[t][1],A[t][2],t,x,m.sort(triple)]);
        if(out.length===stop) return out;
      }
    }
    return out;
  }
  const fs=(A,n)=>widen(A,integer(n),budget());

  // Jump to a smaller digit at fixed width. A whole row can be removed
  // using its suffix weight, without simulating a possibly exponential run.
  function reduce(A,rows,target,tick) {
    if(target===1n) return empty;
    const [d,P,q,b,a,M]=A.at(-1);
    if(target<=d) return seed(Number(target))[1];
    let rem=digit(A.at(-1),rows.at(-1))-target;
    const alive=rem>=q ? 0 : q-Number(rem);
    let stack=P.slice();
    while(rem) {
      const t=stack.pop(), j=stack.length;
      const size=A[t][0]===d ? (rows[t][j]??1n) : 1n;
      tick();
      if(rem>=size) rem-=size;
      else {
        tick(A[t][1].length);
        stack=stack.concat(A[t][1].slice(j));
        rem--;
      }
    }
    return [d,stack,alive,b,a,M];
  }
  function recover(word,tick) {
    const w=word.length;
    if(w>MAX_WIDTH) throw Error("WBM 网页列数上限");
    if(!w) return [];
    if(word[0]!==1n || word.some(t=>t<1n)) throw Error("计数须由 1 开始，每列均为正整数");
    if(w===1) return [empty];
    let A=seed(1+Number(word[1]));
    for(let i=1;i<w;i++) {
      const B=A.slice(0,i+1);
      tick(B.reduce((s,c)=>s+c[1].length+1,0));
      const rows=towers(B), x=digit(B[i],rows[i]);
      if(x<word[i]) throw Error("第 "+i+" 列不属于标准式（从 0 计）");
      if(x>word[i]) {
        B[i]=reduce(B,rows,word[i]+1n,tick);
        A=widen(B,w-i,tick,w);
      }
    }
    return A;
  }
  function edges(c) {
    const [d,,,,,M]=c, groups=new Map();
    for(const [k,u,v] of M) {
      const key=u+"→"+v;
      if(!groups.has(key)) groups.set(key,[]);
      groups.get(key).push(k);
    }
    const words=[];
    for(const [key,levels] of groups)
      words.push(key+(levels.length===d ? "" : "@"+levels.join(".")));
    return words.join(",");
  }
  function column(c) {
    const [d,P,q,b,a]=c;
    if(d<=1) return "["+P.join(",")+"]";
    return "["+d+":"+P.join(",")+";"+q+";"+b+(b===a?"":","+a+";"+edges(c))+"]";
  }
  const list=A=>A===TOP || !A.length ? counts(A) : A.map(column).join("");
  function parse(input) {
    const s=String(input).trim().replaceAll("，",",").replaceAll("；",";").replaceAll("->","→");
    if(s.length>2500000) throw Error("WBM 网页输入过长");
    if(/^(TOP|WBM|Limit of WBM|∞)$/i.test(s)) return TOP;
    if(s==="0" || s==="∅") return [];
    const tick=budget();
    if(/^S\d+(?:\[\d+\])*$/i.test(s)) {
      const [n,...tail]=s.match(/\d+/g).map(Number);
      if(tail.length>MAX_WIDTH) throw Error("WBM 网页展开次数上限");
      let A=seed(n);
      for(const i of tail) {tick(A.length); A=widen(A,integer(i),tick);}
      return A;
    }
    if(s.startsWith("[]")) {
      const exact=s.replace(/\s/g,""), partial=[];
      const err=()=>{throw Error("WBM 列表不符合标准式")};
      for(const f of exact.matchAll(/\[([^\[\]]*)\]/g)) {
        const i=partial.length;
        if(i>=MAX_WIDTH) throw Error("WBM 网页列数上限");
        if(!f[1]) {partial.push(empty);continue;}
        const match=/^(?:(\d+):)?(\d+(?:,\d+)*)(?:;.*)?$/.exec(f[1]);
        if(!match) err();
        const d=integer(Number(match[1]||1)), P=match[2].split(",").map(Number);
        if(!d || d>MAX_D+1 || P.length>i || P.some(t=>t>=i)) err();
        tick(f[1].length);
        partial.push([d,P]);
      }
      const A=recover(read(partial),tick);
      if(list(A)!==exact) err();
      return A;
    }
    if(!/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(s))
      throw Error("请输入计数序列、列表、S4[3][1] 或 TOP");
    const words=s.split(/[\s,]+/);
    if(words.length>MAX_WIDTH || words.some(t=>t.length>1500)) throw Error("WBM 网页输入过长");
    return recover(words.map(t=>BigInt(t)),tick);
  }

  const mathTop="\\mathrm{Limit\\ of\\ WBM}";
  const listTeX=A=>A===TOP ? mathTop : list(A).replaceAll("→","\\to ")
    .replaceAll(":","{\\colon}").replaceAll("@","\\mathord{@}");
  // In colour 1 this is exactly the ordinary numeric Bashicu matrix.
  function mountain(A) {
    const rows=[];
    for(const [d,P] of A)
      rows.push(P.map((t,j)=>1+(A[t][0]===d ? (rows[t][j]??0) : 0)));
    return rows;
  }
  function matrix(A) {
    if(A===TOP || !A.length) return counts(A);
    const X=read(A), rows=mountain(A), high=A.some(c=>c[0]>1);
    let s='<span style="display:inline-flex;align-items:flex-end;vertical-align:middle;'+
      'white-space:nowrap;line-height:1.13;font-variant-numeric:tabular-nums">';
    function col(body,tip,color) {
      s+='<span title="'+tip+'" style="display:flex;flex-direction:column;text-align:center;'+
        'padding:.11em .3em;background:'+color+'">'+body+'</span>';
    }
    for(let i=0;i<A.length;i++) {
      const c=A[i], [d,P,q,b,a]=c, row=rows[i];
      const bg=b!==a?'rgba(206,112,48,.15)':i%2?'rgba(24,146,151,.10)':'transparent';
      let body="";
      for(let j=row.length-1;j>=0;j--) {
        const dim=high && q<=j ? 'opacity:.58;' : '';
        body+='<span style="font-size:.84em;'+dim+'">'+row[j]+'</span>';
      }
      if(!P.length) body+='<span style="font-size:.84em;opacity:.65">0</span>';
      if(high) body+='<span style="font-size:.74em;opacity:.85;padding:.18em 0">'+
        (d ? d+'<sub>'+q+'</sub>' : '·')+'</span>';
      body+='<span style="border-top:1px solid currentColor;font-weight:600;padding-top:.06em">'+X[i]+'</span>';
      col(body,'列 '+i+'　'+column(c),bg);
    }
    return s+'</span>';
  }
  function matrixTeX(A) {
    if(A===TOP || !A.length || A.length>80) return listTeX(A);
    const rows=mountain(A), lines=[], h=Math.max(1,...rows.map(r=>r.length));
    for(let j=h-1;j>=0;j--) lines.push(rows.map(r=>r[j]??(j?"":"0")));
    if(A.some(c=>c[0]>1)) lines.push(A.map(([d,,q])=>d?d+"_{"+q+"}":"\\cdot"));
    lines.push(read(A));
    return "\\begin{bmatrix}"+lines.map(r=>r.join("&")).join("\\\\")+"\\end{bmatrix}";
  }

  // Stacked matrix entries. A top dot and one edge per matrix parent.
  // Below the baseline, the b and a arcs show inherited positions and calls.
  function diagram(A) {
    if(A===TOP || !A.length) return counts(A);
    const words=read(A).map(String), rows=mountain(A), high=A.some(c=>c[0]>1);
    const X=[], groups=[], lines=[], arcs=[], labels=[];
    const teal="#16858a", amber="#cd7331";
    let width=0, depth=0;
    const H=20, h=Math.max(...rows.map(r=>r.length));
    const top=H*h+23;
    A.forEach(([d,P,q],i)=>{
      const half=Math.max(14,5*words[i].length+5,4*String(i).length+5,
        high ? 4*(String(q).length+String(d).length)+8 : 0);
      X.push(width+half); width+=2*half;
    });
    function text(i,y,s,size,fill="currentColor",other="") {
      return '<text x="'+X[i]+'" y="'+y+'" font-size="'+size+'" fill="'+fill+'" '+other+'>'+s+'</text>';
    }
    function arc(i,t,colour,delta) {
      const dy=21+delta+8*Math.log2(i-t)+1.1*(i-t);
      depth=Math.max(depth,dy);
      const sx=X[i]+delta*.33, tx=X[t]+delta*.33;
      const end=15;
      arcs.push('<path d="M'+sx+' '+end+' C'+sx+' '+(end+dy)+' '+tx+' '+(end+dy)+' '+tx+' '+end+
        '" stroke="'+colour+'" stroke-width="1.4"/><path d="M'+(tx-2.1)+' '+(end+4.4)+
        'l2.1 -4.4 2.1 4.4" stroke="'+colour+'" stroke-width="1.4"/>');
    }
    for(let i=0;i<A.length;i++) {
      const c=A[i], [d,P,q,b,a]=c, colour=a===b?teal:amber;
      let nodes="";
      for(let j=0;j<P.length;j++) {
        const t=P[j], endpoint=-H*Math.min(j,A[t][0]===d ? rows[t].length : 0);
        const y=-H*(j+1), x=X[i], w=X[t];
        const col=!high || j<q ? colour : "currentColor";
        const opacity=!high || j<q ? 1 : .6;
        const dx=x-w, dy=endpoint-y, len=Math.hypot(dx,dy), u=dx/len, v=dy/len;
        lines.push('<path d="M'+(x-7*u)+' '+(y+7*v)+'L'+(w+7*u)+' '+(endpoint-7*v)+
          '" stroke="'+col+'" stroke-width="1.1" opacity="'+(.56*opacity)+'"/>');
        nodes+=text(i,y+4,rows[i][j],13,col,'opacity="'+opacity+'"');
      }
      nodes+=text(i,-top+15,words[i],16,"currentColor",'font-weight="600"');
      if(high) {
        nodes+=text(i,5,d?d+"·"+q:"0",12,d?colour:"currentColor");
        if(d>1 && b) arc(i,b,teal,0);
        if(d>1 && b!==a) arc(i,a,amber,10);
      } else nodes+=text(i,4,"0",12,"currentColor",'opacity=".62"');
      groups.push('<g><title>列 '+i+'　'+column(c)+'</title><rect x="'+(X[i]-12)+
        '" y="'+(-top)+'" width="24" height="'+(top+11)+'" fill="transparent"/>'+nodes+'</g>');
    }
    const foot=depth ? 20+depth : 11;
    for(let i=0;i<A.length;i++) labels.push(text(i,foot+11,i,11,"currentColor",'opacity=".6"'));
    const height=top+foot+16, view="0 -"+top+" "+width+" "+height;
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="'+view+'" width="'+width/16+
      'em" height="'+height/16+'em" role="img" aria-label="'+counts(A)+
      '" style="vertical-align:middle;max-width:none;font-variant-numeric:tabular-nums">'+
      '<g fill="none" stroke-linecap="round">'+lines.join("")+arcs.join("")+'</g>'+
      '<g text-anchor="middle">'+groups.join("")+labels.join("")+'</g></svg>';
  }
  const notation={
    id:"wired-bashicu-matrices-20261212", name:"WBM", simple_name:"WBM",
    description:[
      "默认按计数序列显示和比较。输入 TOP、S3[6]、S4[3][1] 或 1,3,5,8。展开一次就能看到全部种类的列。",
      "从第 0 列起。[] 为空列，[P] 是普通矩阵列，P 为由下到上的父列号。高层写 [d:P;q;b] 或 [d:P;q;b,a;M]。",
      "d 是层数，q 是可用行数。b=a 时省略恒等表。u→v 是全层配对，u→v@1.2 表示只在第 1、2 层配对。",
      "矩阵底部是计数，高层另附带下标 q 的 d。山脉图上方是计数，斜线连向矩阵父列，高层基线写 d·q。下方青弧指向 b，橙弧指向 a。悬停看列数据。"
    ],
    display:{name:"计数序列",plain:counts,html:counts,latex:A=>A===TOP?mathTop:counts(A),from_display:parse},
    display_equiv:{
      "列表":{name:"列表",plain:list,html:list,latex:listTeX,from_display:parse},
      "矩阵":{name:"矩阵",plain:list,html:matrix,latex:matrixTeX,from_display:parse},
      "山脉图":{name:"山脉图",plain:list,html:diagram,latex:listTeX,from_display:parse}
    },
    compare,is_limit:A=>A===TOP || !!A.at(-1)?.[0],
    FS:fs,FS_alter:fs,FS_short:fs,
    init:()=>[TOP,seed(6),seed(5),seed(4),parse("1,3,5,8"),seed(3),parse("1,2,4"),seed(2),seed(1),[]],
    debug:{counts,list,mountain,returns:A=>returns(A,budget())}
  };
  if(typeof register_notation==="function") register_notation(notation);
  if(typeof module!=="undefined" && module.exports) module.exports=notation;
})();
