/* Fold-P2 · 回传矩阵 · 2026-12-14
 * NER / Node / local browser. Reference implementation: fold_p2.py.
 * External value = positive count string/number array. [] = 0, null = TOP.
 * Captures and changes of coordinates are shared. No ordinal evaluator is used by FS.
 */
(() => {
  "use strict";
  const TOP=null, Z=[], UNIT=[Z], WIDTH=4600, MAXD=1600;
  const label=c=>c===TOP?"Limit of Fold-P2":c.length?c.join(","):"0";
  const root=p=>p<0?Z:[[p,UNIT]], seed=W=>[Z,[[0,[W]]]];
  const arm=(h,E,p=-1)=>[[p,UNIT,h,E]];
  const atom=C=>!!C.length&&C[0].length===4;
  const skip=W=>atom(W.at(-1))||W.at(-1).at(-1)[0]<W.length-2;
  function invalid(m){throw new SyntaxError(m||"不是 Fold-P2 的标准计数序列。");}
  function limit(m){throw new RangeError(m||"超过交互计算预算，请先减小指标或缩短路径。");}
  function nat(n){
    if(!Number.isSafeInteger(n)||n<0)throw new RangeError("指标应为非负安全整数。");
    return n;
  }
  const ceiling=10n**BigInt(MAXD);
  function digit(z){
    if(z<1n||z>=ceiling)limit();
    return z<=Number.MAX_SAFE_INTEGER?Number(z):String(z);
  }
  function asDigit(s){
    if(String(s).length>MAXD)limit();
    if(!/^[1-9]\d*$/.test(s))invalid("列计数从 1 开始。单独的 0 表示空词。");
    return digit(BigInt(s));
  }
  function validDigit(x){
    if(typeof x==="number")return Number.isSafeInteger(x)&&x>0;
    return typeof x==="string"&&/^[1-9]\d{15,1599}$/.test(x)&&BigInt(x)>Number.MAX_SAFE_INTEGER;
  }
  function compare(a,b){
    if(a===b)return 0;
    if(a===TOP||b===TOP)return a===TOP?1:-1;
    for(let i=0,m=Math.min(a.length,b.length);i<m;i++){
      if(a[i]===b[i])continue;
      const l=BigInt(a[i]),r=BigInt(b[i]);
      if(l!==r)return l<r?-1:1;
    }
    return Math.sign(a.length-b.length);
  }
  // Only two operands from the same exponent domain meet. Ties never
  // require inspecting a saved environment. This follows from strict descent.
  function raw(a,b){
    if(a===b)return 0;
    if(typeof a==="number")return a<b?-1:1;
    if(!Array.isArray(a))return 0;
    for(let i=0,m=Math.min(a.length,b.length);i<m;i++){
      const d=raw(a[i],b[i]);if(d)return d;
    }
    return Math.sign(a.length-b.length);
  }
  const qInfo=new WeakMap();
  let tick=0;
  function engine(){
    let budget=3600000,clock=0;
    const end=Date.now()+1900;
    function pay(n=1){
      if((budget-=n)<0||(!(++clock&511)&&Date.now()>end))limit();
    }
    const nil={kind:0,t:0,live:[],len:0n,counts:[],size:0n,last:null,bag:new Map()};
    // Count fields by absolute layer. Numbers of archived fields may be enormous.
    // A physical position is identified by its birth, not by expanding its history.
    function grow(g,B){
      pay(6+B.live.length);
      const t=++tick,v=g?{t,g,pos:B.len,counts:B.counts,live:true}:null;
      const rec={g,B,f:{t:B.t}};
      let counts=B.counts;
      if(g){
        if(g>WIDTH)limit();
        counts=counts.slice();counts[g]=(counts[g]||0n)+1n;
      }
      return {kind:1,t,B,rec,v,counts,len:B.len+BigInt(!!v),live:v?B.live.concat(v):B.live,
        size:B.size+1n,last:rec,bag:new Map()};
    }
    function joined(r,T){
      return {g:r.g,B:r.B,f:{t:T.t,via:T,prev:r.f,forw:new Map(),back:new Map()}};
    }
    // A map is the identity on a captured prefix followed by zero or more joins.
    function forward(f,x){
      if(!f.via)return x;
      if(f.forw.has(x))return f.forw.get(x);
      pay();
      const u=send(f.via,forward(f.prev,x));
      f.forw.set(x,u);
      return u;
    }
    function inverse(f,y){
      if(y.t>f.t)return null;
      if(!f.via)return y;
      if(f.back.has(y))return f.back.get(y);
      pay();
      const x=source(f.via,y),r=x&&inverse(f.prev,x);
      f.back.set(y,r);
      return r;
    }
    function send(T,x){
      if(x.t<T.i.t)return x;
      if(x.g<T.i.g){
        const v=inverse(T.f,x);
        if(v)return v;
      }
      if(!T.shadow.has(x)){
        pay(2);
        T.shadow.set(x,{t:T.t,g:x.g,live:false,from:x});
      }
      return T.shadow.get(x);
    }
    function source(T,y){
      if(y.t<T.i.t)return y;
      if(y.t===T.t)return y.from;
      return y.g<T.i.g?forward(T.f,y):null;
    }
    function join(E,i,r){
      const {B,f,g}=r,t=++tick;
      pay(8+Math.max(E.counts.length,B.counts.length));
      const counts=[];
      let len=0n;
      for(let a=1;a<Math.max(E.counts.length,B.counts.length);a++){
        // Below the cut layer every slot in B is paired. Above it only the prefix is.
        counts[a]=(E.counts[a]||0n)+(a<i.g?0n:(B.counts[a]||0n)-(i.counts[a]||0n));
        len+=counts[a];
      }
      const V={kind:2,t,B,f,i,old:E,live:B.live,counts,len,size:E.size+B.size,
        last:E.last,bag:new Map(),shadow:new Map()};
      return {g,B:V};
    }
    const empty={size:0n};
    function single(r){return {size:1n,last:r,leaf:true};}
    function cat(a,b,T){
      if(!b.size)return a;
      if(!a.size&&!T)return b;
      pay(2);
      return {size:a.size+b.size,last:T?joined(b.last,T):b.last,a,b,T};
    }
    // All records in E with a source live slot whose image is x, even if x
    // itself is dormant. This last point is necessary for higher type arguments.
    function bucket(E,x){
      if(!E.kind||x.t>E.t||E.v===x)return empty;
      if(E.bag.has(x))return E.bag.get(x);
      pay(3);
      let a=bucket(E.B,x);
      if(E.kind===1){
        if(x.live)a=cat(a,single(E.rec),null);
      }else{
        const y=source(E,x);
        if(y)a=cat(a,bucket(E.old,y),E);
      }
      E.bag.set(x,a);
      return a;
    }
    function* records(a){
      if(!a.size)return;
      if(a.leaf){yield a.last;return;}
      yield*records(a.a);
      for(const r of records(a.b)){
        pay();yield a.T?joined(r,a.T):r;
      }
    }
    function gate(E){
      if(E.gate)return E.gate;
      for(let j=E.live.length-1;j>=0;j--){
        const i=E.live[j],bag=bucket(E,i);
        if(bag.size)return E.gate={i,bag};
      }
      return E.gate={i:null,bag:empty};
    }
    function focus(E){
      if(E.focus)return E.focus;
      let r={g:0,B:E},steps=0;
      const route=[];
      while(!r.g){
        const {i,bag}=gate(r.B);
        if(!i)break;
        if(route.length<64)route.push(String(i.pos));
        r=join(r.B,i,bag.last);
        if(++steps>22000)limit();
      }
      return E.focus={g:r.g,B:r.B,steps,route};
    }
    function* choices(E){
      const {i,bag}=gate(E);
      if(i){for(const r of records(bag))yield join(E,i,r);}
      else if(E.last)yield E.last;
    }
    function returns(E){
      const {i,bag}=gate(E);
      return i?bag.size:BigInt(!!E.last);
    }
    function initialQ(E){
      if(E.Q)return E.Q;
      const d=returns(E);
      if(d>BigInt(WIDTH*2))limit("内层并列返回过多。外层配对的计数仍可由公式取得。");
      const Q=[Z,root(0)];
      for(const {g,B} of choices(E))Q.push(arm(g||-1,g?B:{g,B},0));
      Q.push(root(1),[[0,UNIT],[0,[Z,Z]]]);
      qInfo.set(Q,5n+(d||1n));E.Q=Q;
      return Q;
    }
    function rise(t,w){
      pay(1+t.length);
      let j=t.length;
      while(j&&raw(t[j-1],w)<0)j--;
      const a=t.slice(0,j);a.push(w);return a;
    }
    function split(w,n,level){
      if(!w.length)return Z;
      if(!w.at(-1).length){
        pay(w.length+n);return Array(n).fill(w.slice(0,-1));
      }
      return [reduce(w,n-Number(skip(w)),level+1)];
    }
    function* feed(A,level=0){
      if(level>220)limit();
      const C=A.at(-1);
      if(atom(C)){
        const [[p,,h,B]]=C;
        if(h<0){
          const {g,B:V}=B;
          if(!g&&gate(V).i){
            yield root(p);
            if(returns(V)>BigInt(WIDTH))limit("私有位置的同层返回太多。");
            const D=Array.from(choices(V)).reverse();
            for(let j=1;;j++){
              for(const t of D){
                pay(2);yield arm(h===-1?-j-1:h,t,p);
              }
            }
          }
          if(h===-1){
            const T=A.slice(0,-1);T.push(arm(g,V,p));
            yield*feed(T,level+1);return;
          }
          yield root(p);
          const j=-1-h;
          let start=A.length;
          for(;;){
            const T=new Array(start);T.push(arm(g,V,p));
            const r=amount(T,j);
            if(start+r>WIDTH)limit();
            const iter=feed(T,level+1);
            for(let i=0;i<r;i++)yield iter.next().value;
            start+=r;
          }
        }
        const t=h===0?focus(B):{g:Math.max(0,h),B};
        if(t.g){
          if(!h)yield root(p);
          let E=t.B;
          for(;;){
            pay(2);
            yield arm(t.g-1,E,p);
            E=grow(t.g-1,E);
          }
        }
        const l=A.length-1;
        let Q;
        for(let j=0;;j++){
          pay(3);
          yield root(j?l+2*j-1:p);
          if(!j)Q=initialQ(t.B);
          else{
            const next=seed(Q);
            qInfo.set(next,qInfo.get(Q)+3n);Q=next;
          }
          yield [[l+2*j,[Q]]];
        }
      }
      const [b,t]=C.at(-1),U=C.slice(0,-1),m=A.length-1-b;
      function move(F,j){
        pay(2+F.length*2);
        return F.map(([p,...r])=>[p>=b?p+j*m:p,...r]);
      }
      for(let j=0;;j++){
        const V=move(U,j);
        let s=U.length?U.at(-1)[1]:Z;
        for(const q of split(t.at(-1),j+1,level)){
          s=rise(s,q);
          V.push([b+j*m,s]);
        }
        pay(1+A[b].length);
        for(const e of A[b])if(raw(e[1],s)>0)V.push(e);
        yield V;
        for(let k=b+1;k<A.length-1;k++)yield move(A[k],j+1);
      }
    }
    function amount(A,n){
      if(!n)return 0;
      const C=A.at(-1);
      if(!C?.length)return 0;
      if(!atom(C))return n*(A.length-1-C.at(-1)[0]);
      const [[,,h,E]]=C;
      if(h<0){
        const {g,B}=E;
        const m=g?0n:gate(B).bag.size;
        if(m>BigInt(WIDTH))limit();
        if(m)return 1+n*Number(m);
        if(h===-1)return n*(g?1:2);
        return 1+n*(-1-h)*(g?1:2);
      }
      if(h>0)return n;
      return h===0&&focus(E).g?n+1:2*n;
    }
    function reduce(A,n,level=0){
      if(nat(n)>WIDTH||level>220)limit();
      if(A===TOP)return n>1?[arm(n-2,nil)]:n?[Z]:Z;
      const B=A.slice(0,-1),k=amount(A,n);
      if(B.length+k>WIDTH)limit();
      if(k){
        const stream=feed(A,level);
        for(let j=0;j<k;j++)B.push(stream.next().value);
      }
      return B;
    }
    const lower=new WeakMap(),keys=new WeakMap(),intern=new Map();
    function down(w){
      if(!w.length)return null;
      if(!lower.has(w)){
        pay(1+w.length);
        lower.set(w,!w.at(-1).length||skip(w)?w.slice(0,-1):reduce(w,1));
      }
      return lower.get(w);
    }
    function key(x){
      if(typeof x==="number")return "n"+x;
      if(!Array.isArray(x))return "_";
      if(keys.has(x))return keys.get(x);
      pay(x.length+1);
      const s=x.map(key).join(",");
      if(!intern.has(s))intern.set(s,"a"+intern.size);
      const v=intern.get(s);
      keys.set(x,v);return v;
    }
    function counter(A){
      const memo=new Map(),stamp=[],used=new Map();
      let bounds=[],until=0;
      // A finite run of unit segments has integer cuts. Fill each suffix
      // once, including the case where a parent ends below the requested cut.
      const plain=[];
      function unitTable(i){
        for(let j=plain.length;j<=i;j++){
          const C=A[j];
          if((j&&!plain[j-1])||atom(C)||C.some(([,r],u)=>r.length!==u+1||r.at(-1).length)){
            plain.push(null);continue;
          }
          pay(C.length+1);
          const table=Array(C.length+1);
          table[C.length]=1n;
          for(let k=C.length-1;k>=0;k--){
            table[k]=table[k+1]+(plain[C[k][0]][k]||1n);
            if(table[k]>=ceiling)limit();
          }
          plain.push(table);
        }
        return plain[i];
      }
      function change(i){
        if(plain.length>i)plain.length=i;
        until=Math.min(until,i);
        stamp[i]=(stamp[i]||0)+1;
      }
      function slot(i,t){
        if(i>=until){
          let changed=false;
          for(;until<=i;until++){
            if(atom(A[until]))continue;
            for(const [,r] of A[until]){
              let u=r;
              while(u.length){
                pay(u.length+1);
                const id=key(u);
                if(used.has(id))break;
                used.set(id,u);changed=true;
                u=u.slice(0,-1);
              }
            }
          }
          if(changed)bounds=Array.from(used.values()).sort(raw);
        }
        let a=0,b=bounds.length;
        while(a<b){
          const m=(a+b)>>1;
          if(raw(bounds[m],t)<=0)a=m+1;else b=m;
        }
        return a?"s"+key(bounds[a-1]):"s";
      }
      function cost(p,t,w){
        let c=f(p,t);
        if(qInfo.has(w)&&(!A[p].length||raw(A[p].at(-1)[1],UNIT)<=0))
          return c+qInfo.get(w);
        for(let v=down(w);v;v=down(v)){
          pay();
          c+=f(p,rise(t,v));
          if(c>=ceiling)limit();
        }
        return c;
      }
      function f(i,t=Z){
        const C=A[i];
        if(!C.length)return 1n;
        if(atom(C)){
          const [[p,,h]]=C;
          return BigInt(Math.max(h,0))+2n+(p<0?0n:f(p));
        }
        const a=unitTable(i);
        if(a)return t[0]?.length?1n:a[t.length]||1n;
        if(raw(C.at(-1)[1],t)<=0)return 1n;
        const k=i+"."+(stamp[i]||0)+"/"+(memo.size<48?key(t):slot(i,t));
        if(memo.has(k))return memo.get(k);
        pay(C.length+1);
        let sum=1n;
        for(const [p,r] of C)if(raw(r,t)>0){
          sum+=cost(p,t,r.at(-1));
          if(sum>=ceiling)limit();
          t=r;
        }
        memo.set(k,sum);
        return sum;
      }
      function pick(i,z){
        let C=A[i],t=Z,need=z-1n;
        if(atom(C)){
          const [[p,,h,E]]=C,base=2n+(p<0?0n:f(p));
          if(z>=base)return h<0?C:arm(Number(z-base),E,p);
          C=root(p);
        }
        const out=[];
        choose:while(need>0n){
          pay(C.length+2);
          for(const [p,r] of C)if(raw(r,t)>0){
            const w=r.at(-1);
            let v=cost(p,t,w);
            if(need>=v){
              need-=v;t=r;out.push([p,r]);
              if(!need)break choose;
              continue;
            }
            for(let q=down(w);;q=down(q)){
              pay();
              const s=q?rise(t,q):t;
              v-=f(p,s);
              if(need>=v){
                if(q)out.push([p,s]);
                need-=v;t=s;C=A[p];continue choose;
              }
              if(!q)invalid();
            }
          }
          invalid();
        }
        return out;
      }
      return {f,pick,change};
    }
    function counts(A){
      if(A===TOP)return TOP;
      const ctr=counter(A);
      return A.map((_,i)=>digit(ctr.f(i)));
    }
    function read(c){
      if(c===TOP)return TOP;
      if(!Array.isArray(c)||c.some(x=>!validDigit(x)))invalid();
      if(c.length>WIDTH||c[0]>WIDTH)limit();
      if(!c.length)return Z;
      const A=reduce(TOP,Number(c[0])+Number(c.length>1)),ctr=counter(A);
      let stream;
      for(let j=0;j<c.length;j++){
        if(j>=A.length){
          if(!stream)invalid();
          A.push(stream.next().value);
        }
        const d=ctr.f(j),want=BigInt(c[j]);
        if(d<want)invalid("第 "+(j+1)+" 位在此前缀下最大为 "+String(d)+"。");
        if(d===want)continue;
        const B=A.slice(0,j);
        B.push(ctr.pick(j,want+1n));
        stream=feed(B);
        A[j]=stream.next().value;
        ctr.change(j);
      }
      return A;
    }
    // Closed form for a ground step. This also works when the actual list
    // of equivalent-height choices is too large to unfold on screen.
    function expand(A,c,n){
      if(nat(n)>WIDTH)limit();
      const C=A?.at(-1);
      if(C&&atom(C)&&C[0][2]<=0){
        if(!n)return c.slice(0,-1);
        const [[p,,h,B]]=C;
        if(h<0)return counts(reduce(A,n));
        const t=focus(B);
        if(t.g)return counts(reduce(A,n));
        if(c.length-1+2*n>WIDTH)limit();
        const E=t.B,d=returns(E),y=c.slice(0,-1);
        const base=p<0?0n:BigInt(c[p]),lin=7n+(d||1n);
        let v=base;
        for(let j=0;j<n;j++){
          y.push(digit(v+1n));
          v+=lin+3n*BigInt(j);y.push(digit(v));
        }
        return y;
      }
      return counts(reduce(A,n));
    }
    return {read,counts,reduce,expand,pay,gate,gateFor:bucket,focus,choices,returns,grow,join,forward,inverse,nil};
  }
  // An optional evaluator of the U index on the one-layer family. It is
  // independent of stepping and follows the projection lemma in growth.md.
  const one=[[Z,1n]],omega=[[one,1n]];
  function cmpCNF(a,b){
    if(a===b)return 0;
    for(let j=0;j<Math.min(a.length,b.length);j++){
      const d=cmpCNF(a[j][0],b[j][0]);if(d)return d;
      if(a[j][1]!==b[j][1])return a[j][1]<b[j][1]?-1:1;
    }
    return Math.sign(a.length-b.length);
  }
  function plusCNF(a,b){
    if(!a.length||!b.length)return a.length?a:b;
    let j=a.length;
    const [w,n]=b[0];
    while(j&&cmpCNF(a[j-1][0],w)<0)j--;
    if(j&&!cmpCNF(a[j-1][0],w))
      return a.slice(0,j-1).concat([[w,a[j-1][1]+n]],b.slice(1));
    return a.slice(0,j).concat(b);
  }
  function shiftCNF(a){
    const q=[];let r=0n;
    for(const [w,n] of a){
      if(!w.length){r=n;break;}
      if(!w[0][0].length){
        const m=w[0][1]-1n;
        q.push([m?[[Z,m]]:Z,n]);
      }else q.push([w,n]);
    }
    return (q.length?[[q,1n]]:[]).concat(r?[[Z,r]]:[]);
  }
  function rank(e,g,E,s=0){
    if(g>1||E.counts.length>2||E.live.length>180)limit("行号赋值仅适用于单层参数。");
    if(!E.ranks)E.ranks=new Map();
    const k=s*2+g;
    if(E.ranks.has(k))return E.ranks.get(k);
    e.pay(2);
    const t=s?e.gateFor(E,E.live[s-1]).last:E.last;
    const base=t?rank(e,t.g,t.B,s):Z;
    const part=s===E.live.length?(g?omega:one):shiftCNF(rank(e,g,E,s+1));
    const r=plusCNF(base,part);
    E.ranks.set(k,r);return r;
  }
  function cnfText(a){
    if(!a.length)return "0";
    return a.map(([w,n])=>{
      if(!w.length)return String(n);
      const q=cnfText(w),v=q==="1"?"ω":q==="2"?"ω²":q==="3"?"ω³":
        "ω^"+(w.length>1||w[0][0].length?"("+q+")":q);
      return v+(n===1n?"":"·"+n);
    }).join(" + ");
  }
  const names={
    w:[1,2],e0:[1,2,4],z0:[1,2,4,6],pw:[1,2,4,6,7],g0:[1,2,4,6,8],
    bho:[1,2,4,7],bo:[1,2,4,8],bm3:[1,2,4,8,16],bm4:[1,2,4,8,16,32],
    bms:[1,3],el:[1,3,2,4,4],eww:[1,3,2,4,4,5,6],ee:[1,3,2,4,4,5,6,8],
    bw2:[1,4],bww:[1,5],bww2:[1,6],bwww:[1,7],be:[1,8],
    tbms:[2],et:[2,1,6,2,7,4],fold:[3],eg:[3,1,6,2,7,4],
    g5:[3,3,3,3],ue:[4],ul:[5],z2:[1,3]
  };
  const aliases={"ω":"w","ε0":"e0","ε₀":"e0","ζ0":"z0","ζ₀":"z0","φ(ω,0)":"pw",
    "γ0":"g0","γ₀":"g0","λ":"bms","lim(bms)":"bms","lim(tbms)":"tbms",
    "t":"tbms","ε(λ+1)":"el","ε(t+1)":"et","3bms":"bm3","4bms":"bm4",
    "bms3":"bm3","bms4":"bm4","epsilon0":"e0","zeta0":"z0","gamma0":"g0",
    "phi(w,0)":"pw","phi(ω,0)":"pw","φ(w,0)":"pw",
    "fold-bm":"fold","g":"fold","g(5)":"g5","uω":"fold","uε0":"ue","uλ":"ul",
    "b(ω²)":"bw2","b(ω^2)":"bw2","b(ω^ω)":"bww","b(ε0)":"be","b(ε₀)":"be"};
  const shortNames=new Map([
    ["0","0"],["1","1"],["1,2","ω"],["1,2,4","ε₀"],["1,2,4,6","ζ₀"],
    ["1,2,4,6,7","φ(ω,0)"],["1,2,4,6,8","Γ₀"],["1,2,4,7","BHO"],["1,2,4,8","BO"],
    ["1,2,4,8,16","三行 BMS"],["1,2,4,8,16,32","四行 BMS"],
    ["1,3","λ = lim BMS"],["1,3,2,4,4","ε_(λ+1)"],["1,3,2,4,4,5,6","ε_(λ+ω^ω)"],
    ["1,3,2,4,4,5,6,8","ε_(λ+ε₀)"],["1,4","B(ω²)"],["1,5","B(ω^ω)"],
    ["1,6","B(ω^(ω²))"],["1,7","B(ω^(ω^ω))"],["1,8","B(ε₀)"],
    ["2","U(1) = lim TBMS"],["2,1,6,2,7,4","ε_(T+1)"],["3","U(ω) = lim Fold-BM"],
    ["3,1,6,2,7,4","ε_(U(ω)+1)"],["4","U(ε₀)"],["5","U(λ)"]
  ]);
  function tb(n){
    if(nat(n)>WIDTH/2)limit();
    if(n===0)return [1];
    if(n===1)return [1,2];
    const a=[];
    let c=0;
    for(let j=0;j<n-1;j++){a.push(c+1);c+=8+3*j;a.push(c);}
    a[a.length-1]-=5;return a;
  }
  function rankText(e,A,c,prior=false){
    if(A===TOP)return "‖Zω‖";
    if(!A.length)return "0";
    const text=label(c);
    if(shortNames.has(text))return shortNames.get(text);
    if(c.length===1&&c[0]>=6)return "‖Z"+(c[0]-3)+"‖";
    if(c.length===6&&c[0]>=4&&!compare(c.slice(1),[1,6,2,7,4])){
      const a=c[0]===4?"U(ε₀)":c[0]===5?"U(λ)":"‖Z"+(c[0]-3)+"‖";
      return "ε_("+a+"+1)";
    }
    if(c.length%2===0&&c[0]===1&&c[1]===8){
      const k=c.length/2;
      if(!compare(c,tb(k+1)))return "T"+(k+1)+" = B(T"+k+")";
      const v=tb(k+1);v[v.length-1]+=5;
      if(!compare(c,v))return "B^∘"+k+"(ε₀)";
    }
    if(c.length>5&&!compare(c.slice(-5),[1,6,2,7,4])&&c.slice(0,-5).every(x=>x===2))
      return "ε_(U("+(c.length-5)+")+1)";
    if(c.every(x=>x===1))return String(c.length);
    if(c[0]===1&&c.every((d,i)=>BigInt(d)===(1n<<BigInt(i))))return (c.length-2)+" 行 BMS";
    if(c[0]===1&&c.every((d,i)=>d===i+1))return "ω 塔 · "+(c.length-1)+" 层";
    if(c.every(x=>x===2))return "U("+c.length+")";
    // Clean two-level family, derived in ../Fold-P/two.md and normalization.md. No branch of FS reads these formulas.
    if(c.length>1&&c[0]===4){
      const m=c.length-1,a=c.slice(2),j=a.indexOf(1);
      const times=t=>t===1?"ω":"ω·"+t;
      const r=t=>!prior?t:t*(t-1)/2+1;
      const spill=t=>!prior?0:t*t+t*(t-1)*(t-2)/3;
      if(c.slice(1).every(v=>v===2))return "U(ε₀ + "+r(m)+")";
      if(c[1]===3){
        if(!a.length)return "U(ε₀ + ω)";
        if(a.length===1&&a[0]===3)return "U(ε₀ + ω²)";
        if(a.every(v=>v===2))return "U(ε₀ + "+times(m)+")";
        if(j!==-1&&j<a.length-1&&a.every((v,i)=>v===(i===j?1:2)))
          return "U(ε₀ + "+times(j+1)+" + "+(spill(j)+r(a.length-1-j))+")";
      }
    }
    const C=A.at(-1);
    if(atom(C)&&C[0][2]<2&&C[0][3].counts.length<=2&&C[0][3].live.length<=180){
      const [[,,h,E]]=C;
      const t=h===0?e.focus(E):{g:Math.max(0,h),B:E};
      let alpha=rank(e,t.g,t.B);
      if(!t.g&&!prior){
        let m=1n,Y=E;
        while(Y.kind===1&&!Y.rec.g){e.pay();m++;Y=Y.B;}
        if(alpha.length&&!alpha.at(-1)[0].length)alpha=alpha.slice(0,-1);
        alpha=alpha.concat([[Z,m]]);
      }
      return "U("+cnfText(alpha)+")";
    }
    return "";
  }
  function FS(c,n){
    if(c?.length&&c[0]>1){
      try{const t=compact(c,false);if(t)return t.next(n);}
      catch(err){if(!(err instanceof RangeError))throw err;}
    }
    const e=engine(),A=e.read(c);
    return e.expand(A,c,n);
  }
  function parse(input){
    const raw=String(input).trim();
    if(raw.length>120000)limit();
    const [part,info,...other]=raw.split("|");
    if(other.length)invalid();
    const s=part.trim().replace(/，/g,",").replace(/（/g,"(").replace(/）/g,")").replace(/【/g,"[").replace(/】/g,"]").toLowerCase();
    if(s==="[]")return [];
    const j=s.indexOf("["),head=(j<0?s:s.slice(0,j)).trim();
    const tail=j<0?"":s.slice(j).replace(/\s+/g,"");
    const h=Object.hasOwn(aliases,head)?aliases[head]:head;
    let c;
    if(/^(top|limit|limit of fold-p2?|∞|极限|zω|zw)$/.test(h))c=TOP;
    else if(/^(0|∅)$/.test(h))c=[];
    else if(Object.hasOwn(names,h))c=names[h].slice();
    else if(/^t\d+$/.test(h))c=tb(+h.slice(1));
    else if(/^e\((?:[2-9]|[1-9]\d+)\+1\)$/.test(h))c=[nat(+h.slice(2,-3)),1,6,2,7,4];
    else if(/^u[1-9]\d*$/.test(h)){
      const n=nat(+h.slice(1));if(n>WIDTH)limit();c=Array(n).fill(2);
    }else if(/^z[1-9]\d*$/.test(h)&&Number(h.slice(1))>=3)c=[nat(+h.slice(1))+3];
    else if(/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(h))c=h.split(/\s*,\s*|\s+/).map(asDigit);
    else invalid("可输入计数、TOP、E0、BHO、BO、λ、EL、T3、T、G、U3、Z3 或连续 [n]。");
    if(info!==undefined&&raw!==shape(c)&&raw!==calibrate(c))invalid();
    if(!/^(?:\[\d+\])*$/.test(tail))invalid("请按 [n] 逐步给出非负整数指标。");
    const p=Array.from(tail.matchAll(/\[(\d+)\]/g),x=>nat(+x[1]));
    if(p.length>256)limit();
    const e=engine();
    let phase=0;
    if(c===TOP&&p.length)c=e.expand(TOP,TOP,p[phase++]);
    while(c?.length&&c[0]>1){
      let w;
      try{w=compact(c,false,e.pay);}catch(err){if(err instanceof RangeError)break;throw err;}
      if(!w)break;
      if(phase===p.length)return c;
      c=w.next(p[phase++]);
      if(phase===p.length)return c;
    }
    let A=e.read(c);
    for(let k=phase;k<p.length;k++){
      if(k===p.length-1)return e.expand(A,c,p[k]);
      A=e.reduce(A,p[k]);c=e.counts(A);
    }
    return c;
  }
  // Alternative reader for the exterior parameter part. See cells.py and ../Fold-P/cells.md.
  // A cell is mutable. Its instruction and suffix list are persistent.
  // At a single save: same level = copy old code, lower level = share cell.
  function compact(c,detail=true,pay=engine().pay){
    if(c===TOP)return null;
    if(!Array.isArray(c)||c.some(x=>!validDigit(x)))invalid();
    if(c.length>WIDTH||c[0]>WIDTH)limit();
    const live=[],info=[];
    const none={h:0,n:0n,p:0n,c:0n,z:0n};
    let epoch=1;
    function save(g){
      pay(1+24*live.length);
      let all=null,part=null,last=-1;
      for(let i=live.length-1;i>=0;i--){
        const x=live[i];
        if(last!==x.a)part=all;
        part={v:x.code,next:part};
        all={ref:x,next:all};
        x.code={g,body:part};
        last=x.a;
      }
      if(g)live.push({a:g,code:null});
      epoch++;
    }
    function cat(u,v){
      if(!detail)return u.h?u:v;
      if(u===none)return v;
      if(v===none)return u;
      const w={h:u.h||v.h,n:u.n+v.n,p:u.p+v.p,c:u.c+v.c,z:u.h?u.z:u.n+v.z};
      if(w.n>=ceiling||w.c>=ceiling)limit();
      return w;
    }
    const look=t=>t.ref?t.ref.code:t.v;
    // Non-recursive evaluation in dependency order. A zero-starting instruction
    // reads older copies at its own level, and cells only at lower levels.
    function at(root){
      if(!root)return none;
      if(root.e===epoch)return root.w;
      const todo=[root];
      while(todo.length){
        pay(2);
        const t=todo.at(-1);
        if(t.e===epoch){todo.pop();continue;}
        const op=t.g!==undefined;
        const a=op?t.body:t.next,b=op?null:look(t);
        if(a&&a.e!==epoch){todo.push(a);continue;}
        if(b&&b.e!==epoch){todo.push(b);continue;}
        const r=a?a.w:none;
        if(op){
          const g=t.g;
          t.w=cat({h:g,n:1n,z:1n,p:BigInt(!!g),c:g?BigInt(g+1):0n},r);
        }else t.w=cat(r,b?b.w:none);
        t.e=epoch;todo.pop();
      }
      return root.w;
    }
    function word(){
      let u=none;
      for(let i=live.length-1;i>=0;i--){
        pay();u=cat(u,at(live[i].code));
        if(!detail&&u.h)break;
      }
      return u;
    }
    function focus(){
      let j=live.length-1;
      while(j>=0&&!at(live[j].code).h)j--;
      if(j<0){live.length=0;return 0;}
      let {a,code}=live[j];live.length=j;
      for(;;){
        pay();
        let t=code.body;
        while(t){
          pay();
          if(!code.g&&!at(t.next).h&&at(look(t)).h)break;
          live.push(t.ref||{a,code:t.v});t=t.next;
        }
        if(code.g)return code.g;
        if(!t)throw Error("缺少正高度来源。");
        if(t.ref)a=t.ref.a;
        code=look(t);
      }
    }
    let total=0n,tail=0n,joins=0n,resumed=0n,hi=c[0],target=0;
    for(let j=0;j<c.length;j++){
      const v=c[j],more=j+1<c.length;
      if(v>hi)return null;
      const u=detail||(!more&&v===2)?word():none;
      if(detail){
        tail=v===1?1n:BigInt(v+8)+u.c;
        total+=tail;
        if(v!==1){joins+=u.n;resumed+=u.p;}
        if(total>=ceiling||joins>=ceiling)limit();
        info.push(v===1?{j,digit:1,kind:"root"}:{j,digit:v,kind:"arm",h:v-2,
          levels:live.map(x=>x.a),steps:v===2?String(u.z):"0",target:v===2?u.h:v-2});
      }
      if(more){
        if(v===1)hi=1+focus();
        else{save(v-2);hi=v;}
      }else if(v===2)target=u.h;
    }
    function next(n){
      if(nat(n)>WIDTH)limit();
      const v=c.at(-1),b=c.slice(0,-1);
      if(!n||!v||v===1)return b;
      const q=v>2?v-2:target;
      if(b.length+(q?n+Number(v===2):2*n)>WIDTH)limit();
      if(q)return b.concat(v===2?[1]:[],Array(n).fill(q+1));
      let z=0;
      for(let j=0;j<n;j++){b.push(z+1);z+=8+3*j;b.push(z);}
      return b;
    }
    const ones=detail?{total:String(total),tail:String(tail),joins:String(joins),resumed:String(resumed)}:null;
    return {next,ones,columns:info};
  }
  // Count a complete [1] descent above the ordinary part by substituting
  // words of lower layers. Includes the final pairs that each arm generates.
  // This is an observer. Neither FS nor the reader relies on it.
  function descent(e,A){
    if(A===TOP)return null;
    const memo=new WeakMap(),sub=new WeakMap();
    function get(cache,E,x,run){
      if(!cache.has(E))cache.set(E,new Map());
      const a=cache.get(E);
      if(a.has(x))return a.get(x);
      e.pay();
      const v=run();
      a.set(x,v);return v;
    }
    function check(y){if(y>=ceiling)limit();return y;}
    function template(E,x){return get(memo,E,x,()=>{
      const r=e.gateFor(E,x).last;
      const t={cost:0n,steps:0n,positive:0n,vars:new Map()};
      if(!r)return t;
      const y=e.inverse(r.f,x);
      t.cost=r.g?BigInt(r.g+1):0n;t.steps=1n;t.positive=BigInt(!!r.g);
      function add(v,c){
        e.pay();
        const u=e.forward(r.f,v);
        t.vars.set(u,check((t.vars.get(u)||0n)+c));
      }
      for(const v of r.B.live){
        e.pay();
        if(v.pos<y.pos)continue;
        if(v.g<x.g)add(v,1n);
        else{
          const w=template(r.B,v);
          t.cost+=w.cost;t.steps+=w.steps;t.positive+=w.positive;
          for(const [p,k] of w.vars)add(p,k);
        }
      }
      check(t.steps);check(t.cost);return t;
    });}
    function closed(E,x){return get(sub,E,x,()=>{
      const t=template(E,x);
      let {cost,steps,positive}=t;
      for(const [v,c] of t.vars){
        const w=closed(E,v);
        e.pay();
        cost+=c*w.cost;steps+=c*w.steps;positive+=c*w.positive;
      }
      check(steps);check(cost);
      return {cost,steps,positive};
    });}
    let total=0n,joins=0n,resumed=0n,tail=0n;
    for(const C of A){
      if(!C.length){total++;tail=1n;continue;}
      if(!atom(C)||C[0][0]>=0||C[0][2]<0)return null;
      const [[,,h,E]]=C;
      tail=BigInt(h+10);
      for(const x of E.live){
        const w=closed(E,x);
        tail+=w.cost;joins+=w.steps;resumed+=w.positive;
      }
      total+=tail;check(total);check(joins);
    }
    return {total:String(total),tail:String(tail),joins:String(joins),resumed:String(resumed)};
  }
  function ones(c){
    try{const v=compact(c);if(v)return v.ones;}catch(err){if(!(err instanceof RangeError))throw err;}
    return tableOnes(c);
  }
  function tableOnes(c){
    const e=engine();
    return descent(e,e.read(c));
  }

  // Readers below never change a digit. Matrix column numbers and cuts start at 0.
  function rowText(e,word,level=0){
    if(!word.length)return "0";
    if(word.every(C=>!C.length))return String(word.length);
    if(level>5||word.length>50)return "⟨"+word.length+"列⟩";
    const parts=word.map(C=>atom(C)?"X"+C[0][2]:"("+C.map(([p,r])=>{
      const w=r.at(-1);
      e.pay(1+w.length);
      return w.length?p+"^{"+rowText(e,w,level+1)+"}":String(p);
    }).join(",")+")");
    const s=parts.join("");
    return s.length>140?s.slice(0,132)+"…":s;
  }
  function formatColumn(e,C){
    if(!C.length)return "()";
    if(!atom(C))return rowText(e,[C]).replace(/^1$/,"()");
    const [[p,,h,E]]=C;
    return (p>=0?"@"+p:"")+"X"+h+"{"+E.live.map(x=>x.g).join(".")+";"+E.size+"}";
  }
  function safeRank(e,A,c){
    try{return rankText(e,A,c);}catch(err){if(err instanceof RangeError)return "";throw err;}
  }
  function previous(c){
    if(!c?.length||c[0]<3)return "";
    const e=engine(),A=e.read(c);
    if(!atom(A.at(-1)))return "";
    return rankText(e,A,c,true);
  }
  function calibrate(c){
    const e=engine(),A=e.read(c),v=safeRank(e,A,c);
    return label(c)+(v?" | "+v:"");
  }
  function shape(c){
    if(!c?.length)return label(c);
    const e=engine();
    return label(c)+" | "+e.read(c).map(C=>formatColumn(e,C)).join(" ");
  }
  function describe(e,A,c,details){
    const r={count:c,value:safeRank(e,A,c),columns:[]};
    if(A===TOP){r.kind="top";return r;}
    if(!A.length){r.kind="zero";return r;}
    const last=A.length-1;
    r.columns=A.map((C,j)=>{
      const v={j,digit:c[j],label:formatColumn(e,C)};
      if(!C.length)return {...v,kind:"root"};
      if(!atom(C)){
        const parents=C.map(x=>x[0]);
        return {...v,kind:"matrix",parents,exponents:C.map(x=>rowText(e,x[1].at(-1))),
          stride:j-parents.at(-1)};
      }
      const [[p,,h,E]]=C;
      const q={...v,kind:"arm",p,h,levels:E.live.map(x=>x.g),slots:String(E.len),saved:String(E.size)};
      if(details||j===last){
        const {i,bag}=e.gate(E);
        q.cut=i?String(i.pos):null;
        q.candidates=String(bag.size);
        q.choices=String(e.returns(E));
        q.live=E.live.map(x=>({i:String(x.pos),layer:x.g,active:String(e.gateFor(E,x).size)}));
        const t=h===0?e.focus(E):{g:Math.max(0,h),B:E};
        if(h===0){
          q.target=t.g;q.steps=t.steps;q.route=t.route;q.targetSaved=String(t.B.size);q.targetSlots=String(t.B.len);
          q.targetLive=t.B.live.map(x=>x.g);q.targetChoices=String(e.returns(t.B));
        }
        if(t.B.counts.length<=2&&t.g<2&&t.B.live.length<120)
          q.nu=cnfText(rank(e,t.g,t.B));
      }
      return q;
    });
    r.last=r.columns.at(-1);
    r.kind=r.last.kind==="root"?"successor":r.last.kind;
    return r;
  }
  function inspect(c,details=true){
    const e=engine(),A=e.read(c);
    return describe(e,A,c,details);
  }
  function trace(c,n=5){
    if(nat(n)>120)limit();
    const e=engine(),A=e.read(c),base=describe(e,A,c,false),C=A?.at(-1);
    const terms=[];
    let E=C&&atom(C)?C[0][3]:null;
    const src=E?(C[0][2]===0?e.focus(E):{g:Math.max(C[0][2],0),B:E}):null;
    if(src)E=src.B;
    for(let j=0;j<=n;j++){
      const digits=e.expand(A,c,j);
      const v={n:j,count:digits};
      if(E&&j>0){
        const h=src.g;
        if(h){
          const t=h===1?e.focus(E):{g:h-1,B:E,steps:0,route:[]};
          v.steps=t.steps;v.route=t.route;v.h=t.g;
          v.slots=String(t.B.len);v.saved=String(t.B.size);v.live=t.B.live.map(x=>x.g);
          E=e.grow(h-1,E);
        }else{
          v.choices=String(e.returns(E));
          v.increment=String(7n+(e.returns(E)||1n)+3n*BigInt(j-1));
        }
      }
      if(A===TOP||!E||src.g||e.returns(E)<=BigInt(WIDTH*2)){
        try{
          const B=e.reduce(A,j);
          v.value=safeRank(e,B,digits);
        }catch(err){if(!(err instanceof RangeError))throw err;}
      }
      terms.push(v);
    }
    return {...base,terms};
  }
  function series(c,n=5){
    if(nat(n)>120)limit();
    const e=engine(),A=e.read(c);
    return Array.from({length:n+1},(_,i)=>e.expand(A,c,i));
  }
  function diagram(c,data={}){
    if(!c?.length||c.length>200)return undefined;
    const M=inspect(c),u=M.columns;
    const lines=Math.max(1,...u.map(t=>t.kind==="arm"?t.levels.length:(t.parents||Z).length));
    if(lines>80)return undefined;
    const elems=[],extra=[],base={type:"text"},gray={type:"gray"},red={type:"red"};
    const d=Math.max(58,...c.map(x=>String(x).length*9+10));
    const width=74+d*c.length,height=lines*25+87;
    const put=(s,x,y,color=base,size=13)=>extra.push({x,y,text:String(s),color,size,align:"center"});
    function line(x1,y1,x2,y2){elems.push({type:"line",x1,y1,x2,y2,stroke:true,stroke_color:gray,width:1});}
    line(68,3,68,height-3);line(2,height-75,width-2,height-75);
    put("列",34,height-37,gray);put("计数",34,height-13);
    put("种类",34,height-61);put("父 / 层",34,height-88,gray,12);
    for(const a of u){
      let x=68+(a.j+.5)*d;
      put(a.j,x,height-37,gray);put(a.digit,x,height-13,a.j===c.length-1?red:base);
      put(a.kind==="arm"?"X"+a.h:a.kind==="root"?"()":"行段",x,height-61);
      const arr=a.kind==="arm"?a.levels:(a.parents||Z);
      arr.forEach((v,k)=>{
        const hot=a.kind==="arm"?a.cut===a.live[k].i:a.j===c.length-1&&k===arr.length-1;
        put(a.kind==="arm"&&data.active?a.live[k].active:v,x,height-88-k*25,hot?red:base);
      });
    }
    return {width,height,elements:elems,extra_text:extra};
  }
  const notation={
    id:"fold-p2-20261214",name:"回传矩阵 Fold-P2",simple_name:"Fold-P2",
    description:[
      "Fold-P2 消去普通行入口的有限偏移。纯计数。0 是空词，TOP 是外部极限。取 [0] 删尾，非零极限的正项按前缀嵌套。",
      "输入 4[4][5]、6[5][5][5][5]，也可输入 E0、Z0、PW、G0、BHO、BO、BM3、λ、EL、T3、T、ET、G、U3 或 Z3。",
      "T = 2 是 TBMS 极限。G = 3 是前一版 Fold-BM 极限。U(j) 枚举行高不动点，U(1)=T。Z3、Z4 等按纸面定标，尚未形式化。",
      "Xh{正位置各层;记录数} 表示参数列。普通列括号内是从 0 起算的父号，其右上字段为段长的 ω 指数。图中参数列显示层，普通列显示父号。",
      "6[3] 和 6[8] 分别给出 Π²₁-CA₀ 的非严格下界和上界。可输入 E(6+1) 等查看高不动点的下一个 ε 数。",
      "数值计算采用共享记录。遇到很长的内部展开会报告交互预算限制。"
    ],
    display:{name:"计数",plain:label,html:label,latex:c=>c===TOP?"\\mathrm{Limit\\ of\\ Fold\\text{-}P2}":label(c),from_display:parse},
    display_equiv:{"定标":{name:"定标",plain:calibrate,html:calibrate,from_display:parse},
      "父与参数":{name:"父与参数",plain:shape,html:shape,from_display:parse}},
    compare,is_limit:c=>c===TOP||!!(c.length&&c.at(-1)>1),FS,FS_short:FS,FS_alter:FS,
    draw_diagram:{default_data:{active:false},settings:[{type:"boolean",name:"参数列显示各正位置的可用记录数",field_name:"active"}],draw_diagram:diagram},
    init:()=>["TOP","7","6","5","4","4[5]","4[4]","4[3]","4[2]","3","3[5]","U2","ET","T",
      "T[3]","T4","T[2]","T3","T[1]","BWWW","BWW2","BWW","BW2","EL","λ","BM4","BM3","BO","BHO","G0","PW","Z0","E0","ω","1","0"].map(parse),
    fold:{parse,inspect,shape,calibrate,series,trace,tb,ones,previous,tableOnes,compact:c=>compact(c),decode:c=>engine().read(c),
      counts:A=>engine().counts(A),step:(A,n)=>engine().reduce(A,n)}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
