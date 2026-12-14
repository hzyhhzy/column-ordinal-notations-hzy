/* Fold-BM · 折行矩阵 · 2026-12-14
 * For NE-Rewritten or Node. The exact unbounded core is in fold_bm.py.
 * Expressions are count arrays, including [] for zero. The external limit is null.
 * A height is [level, word], an endpoint is a list of heights, a cell is [parent, endpoint].
 */
(() => {
  "use strict";
  const TOP=null, Z=[], O=[Z], zero=[0,Z], unit=[0,O], WIDTH=5500;
  const tag=n=>n===0?zero:n===1?unit:[n-1,Z];
  const seed=h=>[Z,[[0,[h]]]];
  const isZero=([a,H])=>!a&&!H.length;
  const label=c=>c===TOP?"Limit of Fold-BM":c.length?c.join(","):"0";
  function invalid(){throw new SyntaxError("不是折行矩阵的标准计数序列。");}
  function limit(){throw new RangeError("超出网页计算预算，请缩短式子或减小指标。");}
  function nat(n){
    if(!Number.isSafeInteger(n)||n<0)throw new RangeError("请输入非负安全整数。");
    return n;
  }
  // BigInts stay private. Large digits cross the NER / JSON boundary as decimal strings.
  const ceiling=10n**1600n;
  function digit(z){
    if(z>=ceiling||z<1n)limit();
    return z<=Number.MAX_SAFE_INTEGER?Number(z):z.toString();
  }
  function readDigit(s){
    if(s.length>1600)limit();
    return digit(BigInt(s));
  }
  function validDigit(x){
    if(typeof x==="number")return Number.isSafeInteger(x)&&x>0;
    return typeof x==="string"&&/^[1-9]\d{15,1599}$/.test(x)&&BigInt(x)>Number.MAX_SAFE_INTEGER;
  }
  const plusDigit=(x,n)=>digit(BigInt(x)+BigInt(n));
  function compare(x,y){
    if(x===y)return 0;
    if(x===TOP||y===TOP)return x===TOP?1:-1;
    if(typeof x==="string"||typeof y==="string"){
      if(typeof x!=="string")return -1;
      if(typeof y!=="string")return 1;
      if(x.length!==y.length)return Math.sign(x.length-y.length);
      return x<y?-1:1;
    }
    if(typeof x==="number")return x<y?-1:1;
    for(let i=0,k=Math.min(x.length,y.length);i<k;i++){
      const d=compare(x[i],y[i]);
      if(d)return d;
    }
    return Math.sign(x.length-y.length);
  }
  const names={
    w:[1,2],e0:[1,2,4],z0:[1,2,4,6],pw:[1,2,4,6,7],g0:[1,2,4,6,8],
    bho:[1,2,4,7],bo:[1,2,4,8],bm3:[1,2,4,8,16],bm4:[1,2,4,8,16,32],
    bms:[1,3],el:[1,3,2,4,4],bww:[1,3,8],bwexp:[1,3,9],
    t2:[1,3],t3:[1,3,10],t4:[1,3,10,42],t5:[1,3,10,42,217],
    eww:[1,3,2,4,4,5,6],eplus:[1,3,2,4,4,5,6,6],ee:[1,3,2,4,4,5,6,8],
    tbms:[1,4],et:[1,4,2,5,4]
  };
  const aliases={"ω":"w","ε0":"e0","ε₀":"e0","ζ0":"z0","ζ₀":"z0","φ(ω,0)":"pw",
    "γ0":"g0","γ₀":"g0","λ":"bms","lim(bms)":"bms","lim(tbms)":"tbms",
    "t":"tbms","ε(λ+1)":"el","ε(t+1)":"et","3bms":"bm3","4bms":"bm4","bms3":"bm3","bms4":"bm4","epsilon0":"e0","zeta0":"z0","gamma0":"g0",
    "phi(w,0)":"pw","phi(ω,0)":"pw","φ(w,0)":"pw","π¹₂-ca₀":"bm3","pi12-ca0":"bm3"};
  function engine(){
    let budget=5300000,clock=0;
    const end=Date.now()+1900;
    const pay=(n=1)=>{
      budget-=n;
      if(budget<0||(!(++clock&255)&&Date.now()>end))limit();
    };
    const downMemo=new WeakMap(),keys=new WeakMap(),intern=new Map();
    function key(x){
      if(typeof x==="number")return x;
      if(keys.has(x))return keys.get(x);
      pay(x.length+1);
      const k=x.map(key).join(",");
      if(!intern.has(k))intern.set(k,-1-intern.size);
      const y=intern.get(k);
      keys.set(x,y);
      return y;
    }
    function rise(t,h){
      pay(1+t.length);
      let i=t.length;
      while(i&&compare(t[i-1],h)<0)i--;
      const a=t.slice(0,i);
      a.push(h);
      return a;
    }
    function parts(x,i,level){
      const [a,H]=x;
      pay(2);
      if(!H.length){
        if(!a)return Z;
        pay(i*6);
        let y=tag(a);
        for(let j=1;j<i;j++)y=[a-1,seed(y)];
        return [y];
      }
      const C=H.at(-1);
      if(!C.length){
        pay(H.length+i);
        return Array(i).fill([a,H.slice(0,-1)]);
      }
      const skip=+(C.at(-1)[0]<H.length-2);
      return [[a,reduce(H,i-skip,WIDTH,level+1)]];
    }
    function down(h){
      if(isZero(h))return null;
      if(!downMemo.has(h))downMemo.set(h,parts(h,1,0)[0]);
      return downMemo.get(h);
    }
    function reduce(A,n,cap=WIDTH,level=0){
      if(nat(n)>WIDTH||level>150)limit();
      if(A===TOP)return n?seed(tag(n-1)):Z;
      const B=A.slice(0,-1), C=A.at(-1);
      if(!C?.length||!n)return B;
      const count=n*(B.length-C.at(-1)[0]);
      if(B.length+count>cap)limit();
      const feed=stream(A,level);
      for(let z=0;z<count;z++)B.push(feed.next().value);
      return B;
    }
    function* stream(A,level){
      const C=A.at(-1),[b,t]=C.at(-1),U=C.slice(0,-1),m=A.length-1-b;
      const move=(W,j)=>{
        pay(2+W.length*2);
        return W.map(([p,r])=>[p>=b?p+j*m:p,r]);
      };
      for(let i=0;;i++){
        const V=move(U,i);
        let s=U.length?U.at(-1)[1]:Z;
        for(const h of parts(t.at(-1),i+1,level)){
          s=rise(s,h);
          V.push([b+i*m,s]);
        }
        pay(A[b].length+1);
        for(const e of A[b])if(compare(e[1],s)>0)V.push(e);
        yield V;
        for(let q=b+1;q<A.length-1;q++)yield move(A[q],i+1);
      }
    }

    // Count a suffix of a fixed parent array, with an arbitrary lower endpoint.
    function counter(A){
      const memo=new Map();
      // f(i,t) only needs comparisons of t with prefixes of stored endpoints.
      // Adding one monomial preserves equivalence for this finite partition.
      const seen=new Map(),stamp=[];
      let until=0,boundaries=[];
      function change(i){
        until=Math.min(until,i);
        stamp[i]=(stamp[i]||0)+1;
      }
      function slot(i,t){
        if(i>=until){
          for(;until<=i;until++)for(const [,r] of A[until]){
            let u=r;
            while(u.length){
              pay(1+u.length);
              const id=key(u);
              if(seen.has(id))break;
              seen.set(id,u);
              u=u.slice(0,-1);
            }
          }
          boundaries=Array.from(seen.values()).sort(compare);
        }
        let a=0,b=boundaries.length;
        while(a<b){
          const m=(a+b)>>1;
          if(compare(boundaries[m],t)<=0)a=m+1;else b=m;
        }
        return a?"s"+key(boundaries[a-1]):"s0";
      }
      function cost(p,t,h){
        let w=f(p,t);
        for(let g=down(h);g;g=down(g)){
          pay();
          w+=f(p,rise(t,g));
          if(w>=ceiling)limit();
        }
        return w;
      }
      function f(i,t){
        const C=A[i];
        if(!C.length||compare(C.at(-1)[1],t)<=0)return 1n;
        const k=i+"."+(stamp[i]||0)+"/"+(memo.size<48?key(t):slot(i,t));
        if(memo.has(k))return memo.get(k);
        let total=1n;
        pay(C.length+1);
        for(const [p,r] of C)if(compare(r,t)>0){
          total+=cost(p,t,r.at(-1));
          if(total>=ceiling)limit();
          t=r;
        }
        memo.set(k,total);
        return total;
      }
      // Skip whole inherited suffixes. Return the unique earlier column
      // at digit z without iterating the intervening fundamental sequences.
      function pick(i,z){
        let C=A[i], t=Z, need=z-1n;
        const out=[];
        choose:while(need>0){
          pay(C.length+2);
          for(const [p,r] of C)if(compare(r,t)>0){
            const h=r.at(-1);
            let w=cost(p,t,h);
            if(need>=w){
              need-=w;
              out.push([p,r]);
              t=r;
              if(!need)break choose;
              continue;
            }
            for(let g=down(h);;g=down(g)){
              pay();
              const u=g?rise(t,g):t;
              w-=f(p,u);
              if(need>=w){
                if(g)out.push([p,u]);
                t=u;
                need-=w;
                C=A[p];
                continue choose;
              }
              if(!g)invalid();
            }
          }
          invalid();
        }
        return out;
      }
      return {digit:i=>f(i,Z),pick,change};
    }
    function counts(A){
      if(A===TOP)return TOP;
      const c=counter(A);
      return A.map((_,i)=>digit(c.digit(i)));
    }
    function read(c,trace,grade){
      if(c===TOP)return TOP;
      if(!Array.isArray(c))invalid();
      if(c.length>WIDTH)limit();
      if(!c.length)return Z;
      if(c[0]!==1||c.some(d=>!validDigit(d)))invalid();
      if(c.length===1)return O;
      if(c[1]>WIDTH)limit();
      let A;
      if(grade===undefined||compare(c,[1,grade+3])<=0)A=seed(tag(c[1]-1));
      else{
        // W_(a,i) are the cofinal two-column seeds of the INTERNAL domain.
        // Start strictly above c[1], even if it happens to be a seed digit.
        A=seed(tag(grade+1));
        let depth=0;
        while(counter(A).digit(1)<=c[1]){
          if(++depth>150)limit();
          A=seed([grade,A]);
        }
      }
      const ctr=counter(A);
      let feed;
      for(let j=1;j<c.length;j++){
        if(j>=A.length){
          if(!feed)invalid();
          A.push(feed.next().value);
        }
        const d=ctr.digit(j);
        const want=BigInt(c[j]);
        if(d<want)invalid();
        if(d===want)continue;
        const B=A.slice(0,j);
        B.push(ctr.pick(j,want+1n));
        const m=j-B[j].at(-1)[0];
        if(trace){trace.origin=B;trace.pos=j;trace.stride=m;}
        feed=stream(B,0);
        A[j]=feed.next().value;
        ctr.change(j);
      }
      return A.slice(0,c.length);
    }
    return {read,counts,reduce,pay,parts,rise};
  }
  function FS(c,n){
    const e=engine();
    return e.counts(e.reduce(e.read(c),n));
  }
  function series(c,n=5){
    if(nat(n)>128)limit();
    const e=engine(),A=e.read(c);
    return Array.from({length:n+1},(_,i)=>e.counts(e.reduce(A,i)));
  }
  function parents(c){
    if(!c?.length)return [];
    const e=engine(),trace={},out=[];
    e.read(c,trace);
    if(c.length===2&&c[1]>=2)out.push({u:TOP,n:c[1]-1});
    if(trace.origin){
      const n=(c.length-trace.pos)/trace.stride;
      if(Number.isInteger(n))out.push({u:e.counts(trace.origin),n});
    }
    return out;
  }
  // The parent view uses zero-based addresses. A brace contains the exponent
  // of the width of ONE segment. Only counts are used for comparison in NER.
  function makeText(e){
    const cache=new WeakMap();
    const fp=a=>a===1?"T":"T"+subscript(a-1)+"′";
    const subscript=x=>String(x).replace(/\d/g,d=>"₀₁₂₃₄₅₆₇₈₉"[d]);
    function height(x,lev=0){
      if(cache.has(x))return cache.get(x);
      const [a,H]=x;
      if(lev>35)return "…";
      e.pay(1+H.length);
      const top=a?fp(a):"";
      let s;
      if(!H.length)s=top||"0";
      else if(H.every(C=>!C.length))s=(top?top+"+":"")+H.length;
      else if(H.length===2&&!H[0].length&&H[1].length===1&&H[1][0][1].length===1){
        const code=H[1][0][1][0],u=height(code,lev+1);
        const v=u==="0"?"ω":u==="1"?"λ":code[0]&&!code[1].length?u:u==="λ"?"T3":/^T\d+$/.test(u)?"T"+(+u.slice(1)+1):"F("+u+")";
        s=top&&top===v?top+"·2":top&&code[0]===a&&code[1].length?v:(top?top+"+":"")+v;
      }else{
        const q=Array.from(H,C=>"("+C.map(([p,r])=>item(p,r,lev+1)).join(",")+")").join("");
        const famous={"()(0)(1,1)":"ε₀","()(0)(1,1)(2,1)":"ζ₀","()(0)(1,1)(2,1)(3)":"φ(ω,0)",
          "()(0)(1,1)(2,1)(3,1)":"Γ₀","()(0)(1,1)(2,2)":"BHO","()(0)(1,1)(2,2,2)":"BO"};
        s=(top?top+"+":"")+(famous[q]||"⟨"+q+"⟩");
      }
      e.pay(s.length+1);
      if(s.length>20000)limit();
      cache.set(x,s);
      return s;
    }
    function item(p,r,lev=0){
      const h=r.at(-1);
      return ""+p+(isZero(h)?"":"^{" + height(h,lev) + "}");
    }
    function axis(t){
      const v=[];
      for(let i=0;i<t.length;){
        const y=height(t[i]);
        let j=i+1;
        while(j<t.length&&!compare(t[i],t[j]))j++;
        const n=j-i;
        const u=y==="1"?"ω":y==="2"?"ω²":y==="3"?"ω³":/^(λ|ε₀|ζ₀|Γ₀|BO|BHO|T\d*|T[₀-₉]+′)$/.test(y)?y:"ω^("+y+")";
        v.push(y==="0"?String(n):u+(n===1?"":"·"+n));
        i=j;
      }
      return v.join("+");
    }
    return {height,item,axis};
  }
  function shape(c){
    if(!c?.length)return label(c);
    const e=engine(),t=makeText(e);
    const s=e.read(c).map(C=>"("+C.map(([p,r])=>t.item(p,r)).join(",")+")").join("");
    return label(c)+" | "+s;
  }
  // Optional calibration maps. None of these are called by FS.
  // chunks(k,[y1,...,yr]) = epsilon_(alpha + omega^y1 + ... + omega^yr),
  // where alpha is the seed [1,k]. Each yi is a count word.
  // Rows are supplied in Cantor normal form. Each [a,y] denotes exponent U_a+rho(y).
  // Locate B(H) by taking the first child whose last column still reaches H.
  function rows(ts){
    if(!Array.isArray(ts))invalid();
    if(!ts.length)return [1,1];
    if(ts.length>WIDTH)limit();
    const e=engine(),target=[];
    for(const pair of ts){
      if(!Array.isArray(pair)||pair.length!==2)invalid();
      const [a,c]=pair;
      if(nat(a)>WIDTH-4)limit();
      if(c===TOP)invalid();
      const g=[a,e.read(c,null,a)];
      if(target.length&&compare(g,target.at(-1))>0)
        throw new RangeError("行高的各项指数须从大到小排列，可以重复。");
      target.push(g);
    }
    let A=seed(tag(target[0][0]+2));
    while(true){
      const C=A.at(-1),[b,r]=C.at(-1),d=compare(r,target);
      if(!d)return e.counts(A);
      if(d<0||b!==A.length-2)invalid();
      const bottom=C.length>1?C.at(-2)[1]:Z;
      let i=0;
      for(;;){
        if(A.length+(++i)-1>WIDTH)limit();
        let t=bottom;
        for(const h of e.parts(r.at(-1),i,0))t=e.rise(t,h);
        if(compare(t,target)>=0)break;
      }
      A=e.reduce(A,i);
    }
  }
  function band(c){
    if(!c||c.length<2)return null;
    const e=engine(),A=e.read(c),N=A.length-1,C=A[N];
    let h=Z;
    for(let j=0;j<N;j++)if(A[j].length&&compare(A[j].at(-1)[1],h)>0)h=A[j].at(-1)[1];
    const z=C.length?C.at(-1)[1]:Z;
    const exact=(!h.length&&!z.length&&N===1)||(compare(z,h)>0&&C.every(([p])=>p===N-1));
    if(compare(z,h)>0)h=z;
    const terms=h.map(([a,Y])=>[a,e.counts(Y)]);
    return {terms,exact,lower:heightLabel(terms),upper:heightLabel([...terms,zero])};
  }
  function rowTerms(c){
    const z=band(c);
    return z?.exact?z.terms:null;
  }
  function expLabel([a,c]){
    if(a&&!c.length)return a===1?"T":"S"+(a+2);
    if(compare(c,[1,a+3])>0){
      if(!a&&c.length===2&&c[1]%3===0)return "T"+(1+c[1]/3);
      return a+"@"+label(c);
    }
    let s;
    if(c.every(v=>v===1))s=String(c.length);
    else if(!compare(c,[1,2]))s="ω";
    else if(!compare(c,[1,3]))s="λ";
    else s=Object.keys(names).find(k=>!compare(c,names[k]))?.toUpperCase()||label(c);
    return (a?a+"@":"")+s;
  }
  function heightLabel(ts){
    const s=[];
    for(let i=0;i<ts.length;){
      let j=i+1;
      while(j<ts.length&&!compare(ts[i],ts[j]))j++;
      const h=expLabel(ts[i]),n=j-i;
      s.push(h==="0"?String(n):(h==="1"?"ω":"ω^"+h)+(n>1?"·"+n:""));
      i=j;
    }
    return "B("+(s.length?s.join("+"):"0")+")";
  }
  function rowLabel(c){
    const z=band(c);
    return z?.exact?label(c)+" | "+z.lower:label(c);
  }
  function readRows(s,level){
    const input=s.replace(/\s/g,"").replace(/[wω]²/g,"ω^2").replace(/[wω]³/g,"ω^3");
    if(input==="0")return rows([]);
    const out=[];
    for(const summand of input.split("+")){
      const match=summand.match(/^(.+?)(?:[·*]([1-9]\d*))?$/);
      if(!match)invalid();
      let m=nat(Number(match[2]||1)),u=match[1],g;
      if(/^[1-9]\d*$/.test(u)){
        m=nat(m*Number(u));g=zero;
      }else{
        const z=u.match(/^[wω](?:\^(.+))?$/);
        if(z)u=z[1]||"1";
        else if(!/^(e0|ε0|ε₀|z0|ζ0|ζ₀|pw|g0|γ0|γ₀|bo|bho|bm3|bm4|bms|λ|el|et|t|tbms|t\d+|s\d+|bww|bwexp|ee|eplus|eww)$/.test(u)||/^[ts]0*[01]$/.test(u))invalid();
        const v=u.match(/^(?:(\d+)@)?([^@]+)$/);
        if(!v)invalid();
        let a=nat(Number(v[1]||0)),y;
        if(/^\d+$/.test(v[2])){
          const n=nat(Number(v[2]));if(n>WIDTH)limit();
          y=Array(n).fill(1);
        }else if(v[1]&&/^\d+(,\d+)+$/.test(v[2])){
          y=v[2].split(",").map(readDigit);
        }else if(!a&&/^t\d+$/.test(v[2])&&Number(v[2].slice(1))>=2){
          y=[1,nat((Number(v[2].slice(1))-1)*3)];
        }else{
          y=parseLevel(v[2],level+1);
          if(y===TOP)invalid();
          if(!v[1]&&y.length===2&&y[1]>=4){a=y[1]-3;y=[];}
          else if(compare(y,[1,a+3])>0){
            const e=engine();
            if(!a&&y[1]===3&&y.length>=3&&!compare(y,e.counts(e.reduce(seed(tag(2)),y.length-1))))
              y=[1,3*(y.length-1)];
            else throw new RangeError("此指数超出内外共用区，请用 a@内词计数 或 T3 等层名。");
          }
        }
        g=[a,y];
      }
      if(m+out.length>WIDTH)limit();
      for(let i=0;i<m;i++)out.push(g);
    }
    return rows(out);
  }
  function chunks(k,words){
    if(nat(k)<3||k>=WIDTH)throw new RangeError("基点第二位应至少为 3。");
    const a=[1,k],e=engine();
    if(!words.length)return a;
    const out=[1,k,2,k+1];
    let last=a;
    for(const y of words){
      if(y===TOP||compare(y,last)>0||(!compare(y,a)&&words.length!==1))
        throw new RangeError("指数须按不增次序给出且小于基点。单项也可取基点本身。");
      e.read(y);
      if(out.length+1+y.length>WIDTH)limit();
      out.push(4);
      for(const d of y)out.push(plusDigit(d,4));
      last=y;
    }
    e.read(out);
    return out;
  }
  function unchunk(c){
    if(!c||c.length<5||c[0]!==1||c[1]<3||c[2]!==2||c[3]!==c[1]+1||c[4]!==4)return null;
    const words=[];
    for(const d of c.slice(4)){
      if(d<4)return null;
      if(d===4)words.push([]);
      else words.at(-1).push(plusDigit(d,-4));
    }
    try{return !compare(chunks(c[1],words),c)?{k:c[1],words}:null;}
    catch(err){if(err instanceof RangeError)throw err;return null;}
  }
  function epsilon(k,x){
    if(nat(k)<3||k>=WIDTH)throw new RangeError("基点第二位应至少为 3。");
    if(x===TOP||compare(x,names.e0)>0)
      throw new RangeError("E 的增量须不超过 ε₀。更高位置用 L3(BO/ω/0) 等输入康托尔标准形的指数。");
    if(!x.length)return [1,k];
    if(!compare(x,names.e0))return chunks(k,[x]);
    const e=engine();
    e.read(x);
    const y=[1,k,2,k+1,...x.map(v=>plusDigit(v,3))];
    e.read(y);
    return y;
  }
  function calibration(c){
    const t=unchunk(c);
    return t?label(c)+" | L"+t.k+"("+t.words.map(label).join("/")+")":label(c);
  }
  function readCalibration(w,level){
    const k=nat(Number(w[2]||3));
    const xs=w[3].split("/").map(s=>parseLevel(s.trim(),level+1));
    if(w[1]==="l")return chunks(k,xs);
    if(xs.length!==1)invalid();
    return epsilon(k,xs[0]);
  }
  function parse(input){return parseLevel(input,0);}
  function parseLevel(input,level){
    if(level>5)limit();
    const raw=String(input).trim();
    if(raw.length>120000)limit();
    if(!raw)invalid();
    const chunks=raw.split("|");
    if(chunks.length>2)invalid();
    const str=chunks[0].trim().replace(/，/g,",").replace(/（/g,"(").replace(/）/g,")").toLowerCase();
    const head=str.split("[")[0].trim(), path=str.slice(str.indexOf("[")<0?str.length:str.indexOf("["));
    let c;
    const cal=head.match(/^([el])(\d*)\((.+)\)$/);
    if(str==="[]"||str==="∅")return Z.slice();
    if(cal)c=readCalibration(cal,level);
    else if(/^b\(.+\)$/.test(head))c=readRows(head.slice(2,-1),level);
    else if(/^(top|limit|limit of fold-bm|∞|极限)$/.test(head))c=TOP;
    else if(head==="0"||head==="∅")c=[];
    else if(/^s\d+$/.test(head)){
      const n=nat(+head.slice(1)); if(n>WIDTH)limit();
      c=n?[1,n+1]:[];
    }else if(/^t\d+$/.test(head)){
      const n=nat(+head.slice(1)); if(n>WIDTH)limit();
      c=n===0?[1]:n===1?[1,2]:FS([1,4],n-1);
    }else if(Object.prototype.hasOwnProperty.call(names,aliases[head]||head))
      c=names[aliases[head]||head].slice();
    else if(/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(head))
      c=head.split(/\s*,\s*|\s+/).map(readDigit);
    else throw new SyntaxError("请输入计数、TOP、λ、TBMS、BO、BHO、E0、EL、S4 或连续 [n]。");
    if(!/^(?:\[\s*\d+\s*\]\s*)*$/.test(path))invalid();
    const e=engine();
    let A=e.read(c);
    for(const m of path.matchAll(/\[\s*(\d+)\s*\]/g))A=e.reduce(A,+m[1]);
    if(path)c=e.counts(A);
    if(chunks.length>1&&shape(c)!==raw&&calibration(c)!==raw&&rowLabel(c)!==raw)invalid();
    return c;
  }
  // Show only the copy added at each active level, including the one-step shift.
  function seams(c,n){
    if(!c?.length||!nat(n))return [];
    if(n>WIDTH)limit();
    const e=engine(),result=[];
    let A=e.read(c),i=n,grade=null;
    while(A.at(-1)?.length){
      const C=A.at(-1),[b,r]=C.at(-1),[a,G]=r.at(-1);
      const bottom=C.length>1?C.at(-2)[1]:Z, stride=A.length-1-b;
      function inherited(k){
        if(!k)return null;
        let t=bottom;
        for(const g of e.parts(r.at(-1),k,0))t=e.rise(t,g);
        return A[b].filter(([,q])=>compare(q,t)>0).length;
      }
      const now=inherited(i),last=i>1?inherited(i-1):null;
      result.push({grade,word:grade===null?c:e.counts(A),index:i,offset:n-i,
        stride,now,last,lost:last===null?0:last-now});
      if(!i||!G.at(-1)?.length)break;
      A=G;grade=a;
      i-=+(A.at(-1).at(-1)[0]<A.length-2);
    }
    return result;
  }
  function inspect(c){
    if(!c?.length)return {rows:[],columns:[],last:null};
    const e=engine(),t=makeText(e),A=e.read(c), heights=[];
    const columns=A.map((C,j)=>C.map(([p,r])=>{
      e.pay(heights.length+1);
      if(!heights.some(a=>!compare(a,r)))heights.push(r);
      return {p,endpoint:t.axis(r),power:t.height(r.at(-1)),text:t.item(p,r)};
    }));
    if(heights.length*c.length>125000)limit();
    heights.sort(compare);
    const rows=heights.map(r=>{
      const ps=[],values=[];
      for(const C of A){
        const z=C.find(([,a])=>compare(a,r)>=0);
        ps.push(z?z[0]:null);
        values.push(z?values[z[0]]+1:0);
      }
      return {end:t.axis(r),ps,values};
    });
    const v=columns.at(-1).at(-1);
    return {columns,rows,last:v?{...v,stride:c.length-1-v.p}:null};
  }
  function diagram(c,data={}){
    if(!c?.length)return undefined;
    const M=inspect(c), elems=[], extra=[];
    const color={type:"text"},gray={type:"gray"},red={type:"red"};
    const rows=M.rows;
    if(rows.length>95||c.length>320)return undefined;
    const delta=Math.max(42,Math.max(...c.map(x=>(""+x).length))*9+16);
    const left=Math.min(240,Math.max(48,12+10*Math.max(3,...rows.map(r=>r.end.length))));
    const width=left+c.length*delta+4, height=58+rows.length*29;
    const put=(s,x,y,fill=color,size=14)=>extra.push({x,y,text:String(s),color:fill,align:"center",size});
    function line(x1,y1,x2,y2,stroke_color=gray){
      elems.push({type:"line",x1,y1,x2,y2,stroke:true,stroke_color,width:1});
    }
    const X=j=>left+delta*(j+.5),Y=k=>height-67-k*29;
    line(left,4,left,height-3);
    line(3,height-50,width,height-50);
    put("列",left/2,height-34,gray,12);put("计数",left/2,height-13);
    for(let j=0;j<c.length;j++){
      put(j,X(j),height-34,gray,12);
      put(c[j],X(j),height-13,j===c.length-1?red:color);
    }
    rows.forEach((r,k)=>{
      const y=Y(k);
      put(r.end.length>22?r.end.slice(0,20)+"…":r.end,left/2,y,color,12);
      r.ps.forEach((p,j)=>{
        const hot=j===c.length-1&&M.last&&r.end===M.last.endpoint;
        if(data.pointers&&p===null)return;
        put(data.pointers?p:r.values[j],X(j),y,hot?red:color);
      });
    });
    return {width,height,elements:elems,extra_text:extra};
  }
  const notation={
    id:"fold-bm-20261214-v2",name:"折行矩阵 Fold-BM",simple_name:"Fold-BM",
    description:[
      "纯计数。第 0 项删尾。正指标逐份复制，只有新块首列要重新接行。",
      "输入 TOP、S3、TBMS、T3、λ、BO、BHO、E0、Z0、PW、G0、BM3、EL、ET 或 1,3,2,4,4[2]。Tn 是原 TBMS 的第 n 层，T 表示其极限。EL 和 ET 是 λ 或 T 之后的第一个 ε 数。",
      "B(ω²)、B(λ)、B(ω^BO+ω·2+3) 可从行高定位。B(ω^1@λ) 的指数是 T+λ。",
      "E(1,2,3) 表示 ε_(λ+ω^ω)。E(E0) 表示 ε_(λ+ε₀)。L3(BO/ω/0) 用各个 ω 幂的指数指定增量，L4 的基点是 T。",
      "父表从 0 编号。p^{h} 表示一段指向 p，段长为 ω 的 h 次幂。F(h) 是高为 ω^h 的两列种子。图中左侧是行段上端，底部是列号和计数。"
    ],
    display:{name:"计数",plain:label,html:label,latex:c=>c===TOP?"\\mathrm{Limit\\ of\\ Fold\\text{-}BM}":label(c),from_display:parse},
    display_equiv:{"分段父表":{name:"分段父表",plain:shape,html:shape,from_display:parse},
      "行高换算":{name:"行高换算",plain:rowLabel,html:rowLabel,from_display:parse},
      "ε 下标分块":{name:"ε 下标分块",plain:calibration,html:calibration,from_display:parse}},
    compare,is_limit:c=>c===TOP||!!(c.length&&c.at(-1)>1), FS,FS_short:FS,FS_alter:FS,
    draw_diagram:{default_data:{pointers:false},settings:[{type:"boolean",name:"显示父列号",field_name:"pointers"}],draw_diagram:diagram},
    init:()=>["TOP","S5","S4","ET","TBMS","T5","T4","T3","BWEXP","BWW","EE","EPLUS","EWW","EL","λ","BM4","BM3","BO","BHO","G0","PW","Z0","E0","ω","1","0"].map(s=>parse(s)),
    fold:{parse,rows,rowTerms,rowLabel,band,seams,epsilon,chunks,unchunk,calibration,shape,series,inspect,parents,decode:c=>engine().read(c),
      counts:A=>engine().counts(A),step:(A,n)=>engine().reduce(A,n)}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
