/* Π‑BMS VII · native count arrays, TOP = null. For NE-Rewritten and Node.
 * No network, persistence or dynamic evaluation. The mathematical core is rule.py.
 * A table contains columns. Each column lists [endOfBand, parentColumn].
 * Row endpoints are compared with a terminal +infinity, except zero = [].
 */
(() => {
  "use strict";
  const TOP=null, W=10000, empty=[];
  const last=a=>a[a.length-1], tag=h=>h.join(".");
  const seed=g=>[empty,[[[g],0]]];
  function limit(){
    throw new RangeError("已到网页计算上限。请缩短计数或减小指标，完整规则见 rule.py。");
  }
  function natural(n){
    if(!Number.isSafeInteger(n)||n<0)throw new RangeError("指标须为非负的安全整数。");
    return n;
  }
  const exact=v=>Number.isSafeInteger(v)?v:limit();
  function meter(){
    const end=Date.now()+1800;
    let calls=0,budget=8200000;
    function pay(n=1){
      budget-=n;
      if(budget<0||((++calls&511)===0&&Date.now()>end))limit();
    }
    return {pay,depths:new WeakMap(),factors:new WeakMap(),bare:new Map(),nodes:new WeakMap(),back:new WeakMap(),sections:new WeakMap(),costs:new WeakMap(),growth:new WeakMap()};
  }
  function cmp(a,b){
    if(a===b)return 0;
    if(!a.length||!b.length)return Math.sign(a.length-b.length);
    for(let k=0;k<Math.min(a.length,b.length);k++){
      if(a[k]!==b[k])return Math.sign(a[k]-b[k]);
    }
    return Math.sign(b.length-a.length);
  }
  function child(h,i){return h.length===1&&h[0]>0&&!i?[h[0]-1]:h.concat(i);}
  function prev(h){
    let k=h.length-1;
    while(k>0&&!h[k])k--;
    return k?child(h.slice(0,k),h[k]-1):empty;
  }
  function first(h,a){
    if(!a.length)return 0;
    // Only preceding siblings that end at or below a are skipped.
    if(h.length===1&&h[0]>0&&a[0]<h[0])return cmp([h[0]-1],a)<=0?1:0;
    for(let j=0;j<h.length;j++)if(h[j]!==a[j])return 0;
    const k=a[h.length];
    return k===undefined?0:k+(a.length===h.length+1?1:0);
  }
  const rec=(g,V=empty,F=empty)=>({g,V,F});
  function growth(x,i,m){
    let T=m.growth.get(x);
    if(!T){T=[rec(x.g-1,x.V,x.F)];m.growth.set(x,T);}
    for(let j=T.length-1;j<i;j++){
      const y=T[j];
      m.pay(4+x.V.length+x.F.length+y.V.length);
      const f=Array.from(y.V,(_,k)=>k);
      T.push(rec(x.g-1,x.V.concat(1,2),x.F.concat([{y,s:3,f}])));
    }
    return T;
  }
  // Direct results y and the ordered residual C. Empty and absent stay distinct.
  function returns(x,m){
    if(m.back.has(x))return m.back.get(x);
    const {V,F}=x, A=[],B=[];
    let y=null,more=false;
    const pad=V.map(v=>-Math.abs(v));
    m.pay(V.length+F.length+1);
    for(let l=F.length-1;l>=0;l--){
      const {y:t,s,f}=F[l], P=t.V;
      function restore(a,M){
        if(!y){y=t;return;}
        more=true;
        if(t.g===2||a===1&&!P.some(v=>v>0))return;
        m.pay(1+M.length+P.length+V.length+t.F.length+F.length);
        const u=new Map();
        M.forEach((v,j)=>{if(v>=0)u.set(v,j);});
        const incoming=F.map(q=>{
          m.pay(q.f.length+1);
          return {y:q.y,s:Math.min(q.s,a-1),f:q.f.map(b=>u.get(b)??(P.length+b))};
        });
        (a>1?B:A).push(rec(t.g,P.concat(pad),t.F.concat(incoming)));
      }
      if(s)restore(s,f);
      if(s===3||t.g===2)continue;
      for(let j=0;j<P.length;j++){
        const k=P[j];
        m.pay();
        if(k>0&&V[f[j]]>0)restore(3,P.map((v,t)=>t<j?t:Math.abs(v)<k?f[t]:-1));
      }
    }
    const T={y,C:more?A.concat(B.length?B:[y]):empty,start:B.length?0:1};
    m.back.set(x,T);
    return T;
  }
  function indexStep(S,i,inset,m){
    m.pay(1+S.length+i);
    for(let k=S.length-1;k>=0;k--){
      const x=S[k];
      if(Array.isArray(x)){
        const T=S.slice(0,k);
        for(let j=0;j<=i;j++){
          const Q=indexStep(x,j,true,m);
          if(!Q)break;
          T.push(Q);
        }
        return T;
      }
      if(x.g>2){
        const j=i+Number(inset&&!x.F.length);
        return S.slice(0,k).concat(growth(x,j,m)[j]);
      }
      const {y,C,start}=returns(x,m);
      if(!y)continue;
      const T=S.slice(0,k).concat(y);
      if(C.length)for(let j=start;j<i+start;j++){
        const Q=indexStep(C,j,false,m);
        if(!Q)break;
        T.push(Q);
      }
      return T;
    }
    return null;
  }
  function indexStack(h,m){
    if(h[0]<2)return null;
    const roots=m.idx??(m.idx=new Map());
    if(!roots.has(h[0]))roots.set(h[0],{S:[rec(h[0])],edges:new Map()});
    let v=roots.get(h[0]);
    for(let k=1;k<h.length;k++){
      m.pay();
      if(!v.S)return null;
      const j=h[k];
      if(!v.edges.has(j))v.edges.set(j,{S:indexStep(v.S,j,false,m),edges:new Map()});
      v=v.edges.get(j);
    }
    return v.S;
  }
  function shadow(S,inset,m){
    const cache=inset?(m.sh1??(m.sh1=new WeakMap())):(m.sh0??(m.sh0=new WeakMap()));
    if(cache.has(S))return cache.get(S);
    let d=0;
    for(const x of S){
      m.pay();
      if(Array.isArray(x)){d=exact(d+1+shadow(x,true,m));continue;}
      if(!cache.has(x)){
        let a=x.g-2;
        if(!x.F.length){
          if(inset)a=exact(a+exact((x.g-1)*(x.g-2)/2));
        }else for(let j=x.F.length-1;j>=0;j--){
          const {y,s,f}=x.F[j];m.pay(y.V.length+1);
          if(s||y.g>2&&y.V.some((v,l)=>v>0&&x.V[f[l]]>0)){
            a=exact(a+1+shadow([y],inset,m));break;
          }
        }
        cache.set(x,a);
      }
      d=exact(d+cache.get(x));
    }
    cache.set(S,d);return d;
  }
  function indexZero(h,m){
    if(h[0]<2)return -1;
    let k=h.length;
    while(k>1&&!h[k-1])k--;
    const S=indexStack(k===h.length?h:h.slice(0,k),m);
    return !S?-1:shadow(S,false,m)-(h.length-k);
  }
  function fixedDepth(h,m){
    let d=0;
    while(h.length>1){
      m.pay(h.length);
      d=exact(d+1+indexZero(h,m));
      h=prev(h);
    }
    return exact(d+h[0]);
  }
  const matrix=(A,T)=>({A,T});
  const box=T=>matrix(null,T);
  function tower(T,n,m){
    m.pay(n+1);
    if(T===empty){
      const a=m.towers??(m.towers=[empty]);
      while(a.length<=n)a.push([matrix(seed(-1),last(a))]);
      return a[n];
    }
    for(let j=0;j<n;j++)T=[matrix(seed(-1),T)];
    return T;
  }
  function branch(D,i,m){
    m.pay(D.length+i+1);
    const X=last(D), L=D.slice(0,-1);
    if(!Array.isArray(X)){
      const {A,T}=X;
      const Y=cut(A||seed(-1),i+Number(!!A),T,m);
      if(Y.length>1)L.push(matrix(Y,T));
      return L;
    }
    if(X[0]===1)return L;
    if(indexZero(X,m)>0){L.push(child(X,i));return L;}
    if(X.length===1){L.push(tower(empty,i+1,m)[0]);return L;}
    const p=prev(X);
    L.push(p);
    let T=[p,p];
    for(let j=0;j<i;j++){
      L.push(box(T));
      T=[matrix(seed(-1),T)];
    }
    return L;
  }
  function state(h,T,m){
    if(!h[0])return empty;
    m.pay(h.length);
    let D=T;
    if(h[0]>=0){
      if(!m.bare.has(h[0]))m.bare.set(h[0],[[h[0]]]);
      D=m.bare.get(h[0]);
    }
    for(let k=1;k<h.length;k++){
      let next=m.nodes.get(D);
      if(!next){next=new Map();m.nodes.set(D,next);}
      if(!next.has(h[k]))next.set(h[k],branch(D,h[k],m));
      D=next.get(h[k]);
    }
    return D;
  }
  function factorDepth(x,m){
    if(m.factors.has(x))return m.factors.get(x);
    let d=0;
    if(!Array.isArray(x)){
      if(!x.A)d=1;
      else for(const Y of x.A){
        let a=empty;
        for(const [u] of Y){d=exact(d+zeroCost(u,x.T,m,a));a=u;}
      }
    }else d=fixedDepth(x,m);
    m.factors.set(x,d);
    return d;
  }
  function distance(h,T,m){
    let k=h.length;
    while(k>1&&!h[k-1])k--;
    const stateKey=k===h.length?h:h.slice(0,k), D=state(stateKey,T,m);
    let d=m.depths.get(D);
    if(d===undefined){
      d=0;
      for(const x of D){m.pay();d=exact(d+factorDepth(x,m));}
      m.depths.set(D,d);
    }
    return d-(h.length-k);
  }
  function zeroCost(h,T,m,lo=empty){
    let z=0;
    while(cmp(h,lo)>0){
      m.pay(1+h.length+lo.length);
      const r=prev(h);
      if(cmp(r,lo)>=0){
        z=exact(z+exact(1+distance(h,T,m)));
        h=r;
      }else{
        h=child(h,first(h,lo));z=exact(z+1);
      }
    }
    return z;
  }
  function leaf(h,T,m){
    if(h.length===1)return h[0]<0?!T.length:!h[0];
    return h.length>18?distance(h,T,m)===0:!state(h,T,m).length;
  }
  function cut(A,n,T,m){
    natural(n);
    if(A===TOP)return n>W?limit():n?seed(n-1):empty;
    if(A.length>W)limit();
    m.pay(A.length+1);
    const B=A.slice(0,-1), x=last(A);
    if(!n||!x?.length)return B;
    const [h,p]=last(x), C=x.slice(0,-1);
    if(!leaf(h,T,m)){
      const j=first(h,C.length?last(C)[0]:empty);
      if(h[0]<0){B.push(C.concat([[child(h,exact(j+(n-1))),p]]));return B;}
      if(n>W-B.length)limit();
      m.pay(n*(1+h.length+C.length));
      for(let k=0;k<n;k++)B.push(C.concat([[child(h,j+k),p]]));
      return B;
    }
    const r=prev(h), w=B.length-p;
    if(h[0]<0&&!r.length&&!p)return B;
    if(r.length&&(!C.length||cmp(last(C)[0],r)!==0))C.push([r,p]);
    const U=B[p].filter(e=>cmp(e[0],r)>0);
    if(h[0]<0){
      if(n===1){if(C.length)B.push(C);return B;}
      if(w>1||U.length)n--;
    }
    if(n>Math.floor((W-B.length)/w))limit();
    function move(Y,i){
      m.pay(Y.length+1);
      return Y.map(([a,q])=>[a,q>=p?q+i*w:q]);
    }
    for(let i=0;i<n;i++){
      m.pay(U.length+1);
      B.push(move(C,i).concat(U));
      for(let k=p+1;k<A.length-1;k++)B.push(move(A[k],i+1));
    }
    return B;
  }
  // D-fixed point indices. Internal form of a CNF term: epsilon level, exponent, coefficient.
  const tok=a=>typeof a==="number"||!!a?.U;
  const uAddr=a=>typeof a==="number"?(a?[3,1,a-1]:[2]):a.U;
  function uAt(h){
    if(h[0]===2&&h.length===1)return 0;
    return h.length===3&&h[0]===3&&h[1]===1?h[2]+1:{U:h};
  }
  function uChecked(h,m){
    if(h[0]<2||!h.length||h.length>1200||h.length>1&&(h[0]===2||!h[1])||
        h.some(v=>!Number.isSafeInteger(v)||v<0||v>W)||indexZero(h,m)<0)
      throw new SyntaxError("无效的下标地址。F@ 后写以 2 起的裸根及其各分枝号，不能越过下标叶。");
    return uAt(h);
  }
  function uCode(a,m){
    let h=uAddr(a);const A=[];
    while(h.length){
      m.pay(h.length+1);
      if(A.length>=W-1)limit();
      A.push([[h,0]]);
      h=prev(h);
    }
    return [empty,...A.reverse()];
  }
  function uNext(h){
    return h.length===1?[h[0]+1,1]:h.slice(0,-1).concat(last(h)+1);
  }
  function uZeros(h,k,m){
    if(k<0||k>60000||h.length+k>66000)limit();
    m.pay(k+1);return h.concat(Array(k).fill(0));
  }
  function uMore(a,what,m){
    const h=uAddr(a),v=uNext(h);
    if(what==="successor")return uAt(uZeros(v,indexZero(v,m),m));
    const d=indexZero(v,m)-indexZero(h,m);
    if(what==="block")return uAt(uZeros(v,d,m));
    if(what!=="power")throw new SyntaxError("未知操作。");
    if(!d)return uAt(h.slice(0,-1));
    const y=uZeros(v,d-1,m),z=y.concat(1),j=indexZero(z,m)-indexZero(h,m);
    return uAt(!j?y:uZeros(z,j-1,m));
  }
  const radix=1000000, epsEnd=radix*radix+1;
  const un=n=>n?[[0,empty,n]]:empty;
  const ue=(a=0,b=0)=>[[a*radix+b+1,empty,1]];
  const uis=A=>A.length===1&&A[0][0]&&!A[0][1].length&&A[0][2]===1;
  const up=A=>uis(A)?A:[[A.length?A[0][0]:0,A,1]];
  const u1=un(1),uw=up(u1),uww=up(uw),uhigh=[[epsEnd,empty,1]];
  const uBase=(a,b)=>a[0]-b[0]||uCmp(a[1],b[1]);
  function uCmp(A,B){
    if(A===B)return 0;
    for(let i=0;i<Math.min(A.length,B.length);i++){
      const d=uBase(A[i],B[i])||A[i][2]-B[i][2];
      if(d)return d;
    }
    return A.length-B.length;
  }
  function uTimes(A,n){
    if(A.length!==1)throw new SyntaxError("只给单项写有限系数。");
    return n?[[A[0][0],A[0][1],exact(A[0][2]*n)]]:empty;
  }
  function uPlus(A,B){
    if(!A.length)return B;
    if(!B.length)return A;
    let k=A.length;
    while(k&&uBase(A[k-1],B[0])<0)k--;
    if(k&&!uBase(A[k-1],B[0]))
      return A.slice(0,k-1).concat([[B[0][0],B[0][1],exact(B[0][2]+A[k-1][2])]],B.slice(1));
    return A.slice(0,k).concat(B);
  }
  function uEnv(X,s){
    const t=X.length?X[0][0]:0;
    if(s===3)return uhigh;
    if(s===2)return ue((t?Math.floor((t-1)/radix):0)+1);
    return [[t+1,empty,1]];
  }
  function uRank(S,m){
    const cache=m.ur??(m.ur=new WeakMap());
    function R(x){
      m.pay();
      if(cache.has(x))return cache.get(x);
      let v;
      if(Array.isArray(x))v=up(sum(x));
      else{
        let s=0,Y=null;
        for(const t of x.F){
          if(t.y.g===3)s=t.s;
          else if(t.y.g===2&&t.s)Y=t.y;
        }
        const p=Y?R(Y):empty;
        if(x.g===3)v=s?uEnv(p,s):uw;
        else if(!s)v=Y?uPlus(p,u1):empty;
        else if(!Y)v=uPlus(uw,u1);
        else v=s>1?uEnv(p,s-1):uPlus(p,up(p));
      }
      cache.set(x,v);return v;
    }
    function sum(T){let n=empty;for(const t of T)n=uPlus(n,R(t));return n;}
    return sum(S);
  }
  function uCNF(h,m){
    if(h.length===1&&h[0]===2)return empty;
    if(h.length===1&&h[0]===3)return uww;
    if(h[0]===3){
      const j=h[1];if(h.length===2)return up(un(j));
      if(j===1)return un(h[2]+1);
      let z=up(un(j-1));
      for(let k=2;k<h.length;k++)if(h[k])z=uPlus(z,uTimes(up(un(j-k+1)),h[k]));
      return uPlus(z,up(un(j-h.length+2)));
    }
    if(cmp(h,[4,1])>0)throw new RangeError("该点请用 F@ 地址。");
    if(h.length>255||h.slice(1).reduce((s,k)=>s+k,0)>64)limit();
    const cache=m.uc??(m.uc=new Map()),k=tag(h);
    if(!cache.has(k)){
      let x=uww;
      for(let i=2;i<h.length;i++)for(let j=0;j<h[i];j++){
        m.pay(i);
        x=uPlus(x,up(uRank(indexStack(h.slice(0,i).concat(j),m),m)));
      }
      cache.set(k,uPlus(x,up(uRank(indexStack(h,m),m))));
    }
    return cache.get(k);
  }
  function uFromCNF(X,m){
    if(!X.length)return 0;
    let h=[4,1];
    if(uCmp(X,uhigh)>0)throw new RangeError("超出直接换算范围，请用 F@ 地址。");
    if(!uCmp(X,uhigh))return uAt(h);
    if(!uCmp(X,uww))return uAt([3]);
    if(uCmp(X,uww)<0){
      const val=p=>p.length?p[0][2]:0;
      const b=val(X[0][1]),c=X[0][2];
      if(c>W-2||b>W-3)limit();
      if(!b)return c;
      if(c===1&&X.length===1)return uAt([3,b]);
      const p=Array(1+b-val(last(X)[1])).fill(0);
      for(const [,e,n] of X)p[b-val(e)]=n;
      p[0]--;p[p.length-1]--;
      return uChecked([3,b+1,...p],m);
    }
    for(;;){
      m.pay(1+h.length);
      if(!indexZero(h,m))throw new SyntaxError("未找到指定下标。");
      for(let i=0;;i++){
        if(i>48)limit();
        const v=h.concat(i),d=uCmp(uCNF(v,m),X);
        if(!d)return uAt(v);
        if(d>0){h=v;break;}
      }
    }
  }

  function uCnfText(X){
    function part([t,p,n]){
      if(!p.length&&!t)return String(n);
      let z;
      if(!p.length){
        const a=Math.floor((t-1)/radix),b=(t-1)%radix;
        z=t===epsEnd?"e(w^2)":!a?"e"+b:"e(w"+(a>1?"*"+a:"")+(b?"+"+b:"")+")";
      }else if(!uCmp(p,u1))z="w";
      else{
        const sub=uCnfText(p);
        const short=uis(p)||!uCmp(p,uw)||p.length===1&&!p[0][0]&&!p[0][1].length;
        z="w^"+(short?sub:"("+sub+")");
      }
      return z+(n===1?"":"*"+n);
    }
    return X.length?X.map(part).join("+"):"0";
  }
  function uText(a,expand=false,m){
    if(typeof a==="number")return "F"+a;
    const h=a.U;
    if(h[0]===3||!cmp(h,[4,1])||expand&&cmp(h,[4,1])<0){
      const z=uCnfText(uCNF(h,m??meter()));
      return /^w(?:\+\d+)?$/.test(z)?"F"+z:"F{"+z+"}";
    }
    return "F@"+tag(h);
  }
  function uRead(s,m){
    if(s==="0")return empty;
    if(!s.length||s.length>4096)limit();
    let k=0;
    const peek=()=>s[k]||"";
    const bad=()=>{throw new SyntaxError("请用降序的康托尔标准形，例如 F{w^(w+2)}、F{e0} 或 F{e(w*2+1)}。");};
    const take=v=>{if(peek()!==v)bad();k++;};
    function num(){
      const p=k;
      while(/\d/.test(peek()))k++;
      if(k===p)bad();
      const n=natural(Number(s.slice(p,k)));
      if(n>W)limit();
      return n;
    }
    function atom(d){
      if(d>150)limit();
      if(peek()==="w"){
        k++;
        if(peek()==="^"){k++;return up(atom(d+1));}
        return uw;
      }
      if(peek()==="e"){
        k++;
        if(peek()!=="(")return ue(0,num());
        k++;
        if(peek()!=="w"){const j=num();take(")");return ue(0,j);}
        k++;
        if(peek()==="^"){k++;take("2");take(")");return uhigh;}
        let a=1,b=0;
        if(peek()==="*"){k++;a=num();}
        if(peek()==="+"){k++;b=num();}
        take(")");return ue(a,b);
      }
      if(peek()==="("){k++;const x=expr(d+1);take(")");return x;}
      return un(num());
    }
    function expr(d){
      let x=empty;
      for(;;){
        m.pay(1+x.length);
        let z=atom(d);
        if(peek()==="*"){k++;z=uTimes(z,num());}
        if(!z.length||x.length&&uBase(last(x),z[0])<=0)bad();
        x=x.concat(z);
        if(peek()!=="+")break;
        k++;
      }
      return x;
    }
    const z=expr(0);if(k!==s.length)bad();return z;
  }
  function uInput(s,m){
    s=s.replace(/\s/g,"").toLowerCase().replaceAll("ω","w").replaceAll("ε","e").replaceAll("·","*").replace(/^f_/,"f");
    if(/^f@\d+(?:\.\d+)*$/.test(s))return uChecked(s.slice(2).split(".").map(Number),m);
    if(/^f\d+$/.test(s)){
      const n=natural(Number(s.slice(1)));
      return n>W-2?limit():n;
    }
    if(s.startsWith("f{")&&s.endsWith("}"))return uFromCNF(uRead(s.slice(2,-1),m),m);
    if(/^f[we]/.test(s))return uFromCNF(uRead(s.slice(1),m),m);
    throw new SyntaxError("F 后可写自然数、{标准形} 或 @下标地址。");
  }
  function uCensus(a,m=meter()){
    const M=toQ(a,m),i=fixedIndex(M);
    if(i===-1)return null;
    const h=uAddr(i),z=indexZero(h,m),value=uText(i,true,m);
    const show=k=>({name:uText(k,true,m),address:uAddr(k),counts:counts(uCode(k,m),m)});
    const add=kind=>show(uMore(i,kind,m));
    const out={h,index:value,formal:uText(i),branch:z>0,zero:z,next:add("successor"),block:add("block"),power:add("power")};
    if(z>0){
      out.items=[];
      for(let j=0;j<5;j++)out.items.push(show(uAt(child(h,j))));
    }
    return out;
  }

  function fixedInfo(a,m=meter()){
    if(!a||a.length<2||a[1]<4||a.length>200)return null;
    const A=read(a,m);
    for(let k=A.length;k>=2;k--){
      const col=A[k-1];
      if(col.length!==1||col[0][1]!==0)continue;
      const h=col[0][0];
      if(h[0]<2||h.slice(1).reduce((n,v)=>n+v,2)!==k)continue;
      const z=indexZero(h,m);
      if(z<0||project(A.slice(0,k)).table.length!==2)continue;
      const idx=uAt(h);
      function name(h){
        if(h[0]===1)return "w";
        if(h[0]===0)return "1";
        return uText(uAt(h),true,m);
      }
      const p=!z&&idx!==0?prev(h):null;
      function zero(n){
        let v=h;
        while(n--){
          m.pay(v.length);
          v=v[0]<2||indexZero(v,m)>0||v[0]===2?child(v,0):prev(v);
        }
        return name(v);
      }
      return {h,k,z,d:fixedDepth(h,m),first:idx===0,value:name(h),prev:p&&name(p),
              child:j=>name(child(h,j)),zero};
    }
    return null;
  }


  // Clear the rows down to a fixed lower endpoint. Calls only visit earlier parents.
  function section(A,p,h,a,m){
    const owner=A[p];
    let cache=m.sections.get(owner);
    if(!cache){cache=new Map();m.sections.set(owner,cache);}
    const prefix=tag(a)+"/", path=[];
    let value=0;
    while(cmp(h,a)>0){
      m.pay(1+h.length+a.length);
      const id=prefix+tag(h);
      if(cache.has(id)){value=cache.get(id);break;}
      let fee=1;
      const r=prev(h);
      if(cmp(r,a)>=0){
        fee=exact(1+distance(h,empty,m)+cost(A,p,r,m));
        h=r;
      }else h=child(h,first(h,a));
      path.push([id,fee]);
    }
    for(let k=path.length-1;k>=0;k--){
      const [id,fee]=path[k];
      value=exact(value+fee);
      cache.set(id,value);
    }
    return value;
  }
  function cost(A,i,a,m){
    const x=A[i];
    if(!x?.length||cmp(last(x)[0],a)<=0)return 0;
    let cache=m.costs.get(x);
    if(!cache){cache=new Map();m.costs.set(x,cache);}
    const id=tag(a);
    if(cache.has(id))return cache.get(id);
    let lo=a,c=0;
    m.pay(x.length+1);
    for(const [h,p] of x){
      if(cmp(h,lo)<=0)continue;
      c=exact(c+section(A,p,h,lo,m));
      lo=h;
    }
    cache.set(id,c);
    return c;
  }
  const digit=(A,i,m)=>exact(1+cost(A,i,empty,m));
  const counts=(A,m=meter())=>A===TOP?TOP:A.map((x,i)=>digit(A,i,m));
  const label=c=>c===TOP?"Limit of Π-BMS":c.length?c.join(","):"0";
  function compare(a,b){
    if(a===b)return 0;
    if(a===TOP||b===TOP)return a===TOP?1:-1;
    for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return Math.sign(a[i]-b[i]);
    return Math.sign(a.length-b.length);
  }
  // Lower just the old last column. A complete donor interval can be skipped.
  function lower(A,t,m){
    let Y=last(A);
    while(t){
      const [h,p]=last(Y), C=Y.slice(0,-1), lo=C.length?last(C)[0]:empty;
      const r=prev(h);
      m.pay(Y.length+h.length+1);
      if(cmp(r,lo)<0){
        Y=C.concat([[child(h,first(h,lo)),p]]);
        t--;
        continue;
      }
      const d=distance(h,empty,m);
      if(t<=d){
        if(t>120000)limit();
        m.pay(t);
        const a=h.length===1?[h[0]-t]:h.concat(Array(t).fill(0));
        Y=C.concat([[a,p]]);
        break;
      }
      t-=d+1;
      Y=cmp(r,lo)?C.concat([[r,p]]):C;
      const b=cost(A,p,r,m);
      if(t>=b)t-=b;
      else{
        m.pay(A[p].length+1);
        Y=Y.concat(A[p].filter(([u])=>cmp(u,r)>0));
      }
    }
    return A.slice(0,-1).concat([Y]);
  }
  function read(C,m=meter(),trace){
    if(C===TOP)return TOP;
    if(!Array.isArray(C))throw new SyntaxError("请给出整数计数列。");
    if(!C.length)return empty;
    if(C.length>W)limit();
    if(C[0]!==1||C.some(n=>!Number.isSafeInteger(n)||n<=0))
      throw new SyntaxError("标准式以 1 开始，每位须为正的安全整数。");
    if(C.length===1)return [empty];
    if(C[1]>W+1)limit();
    let A=seed(C[1]-1);
    for(let j=1;j<C.length;j++){
      if(j>=A.length)throw new SyntaxError("第 "+(j+1)+" 位没有合法续写。");
      const c=digit(A,j,m);
      if(c<C[j])throw new SyntaxError("第 "+(j+1)+" 位至多为 "+c+"。");
      if(c>C[j]){
        m.pay(j+1);
        const old=lower(A.slice(0,j+1),c-C[j]-1,m);
        const [h,p]=last(last(old));
        const stride=leaf(h,empty,m)?j-p:1;
        const n=Math.ceil((C.length-j)/stride);
        if(trace){trace.source=old;trace.stride=stride;trace.pos=j;}
        A=cut(old,n,empty,m);
      }
    }
    return A.slice(0,C.length);
  }
  function FS(a,n){
    const m=meter();
    return counts(cut(read(a,m),n,empty,m),m);
  }
  function series(a,j,k){
    natural(j);natural(k);
    if(k<j)return [];
    if(k-j>800)limit();
    const m=meter(), out=[], A=read(a,m);
    if(A===TOP){
      for(let i=j;i<=k;i++)out.push(counts(cut(A,i,empty,m),m));
    }else{
      const C=counts(cut(A,k,empty,m),m), prefix=Math.max(0,A.length-1);
      const stride=k?(C.length-prefix)/k:0;
      for(let i=j;i<=k;i++){
        m.pay(prefix+i*stride+1);
        out.push(C.slice(0,prefix+i*stride));
      }
    }
    return out;
  }
  // Numeric row levels and references are separate from GWC records.
  function inspect(a,m=meter()){
    const A=read(a,m);
    if(!A)return [];
    const ids=new Map();
    return A.map((Y,i)=>{
      const bands=Y.map(([h,p])=>{
        const id=tag(h), fresh=!ids.has(id);
        let code=[];
        if(fresh){
          if(h.length===1)code=[h[0]];
          else{
            let j=h.length-1;
            while(j>0&&!h[j])j--;
            const q=child(h.slice(0,j),h[j]-1);
            if(!ids.has(tag(q)))throw new Error("缺少左兄弟端点。");
            code=[ids.get(tag(q)),h.length-1-j];
          }
          ids.set(id,i);
        }
        return {h:h.slice(),p,row:ids.get(id),code,leaf:leaf(h,empty,m)};
      });
      return {digit:a[i],i,bands};
    });
  }
  function describe(a){
    if(a===TOP)return {kind:"top",width:0};
    if(!a.length)return {kind:"zero",width:0};
    if(last(a)===1)return {kind:"successor",width:a.length};
    const m=meter(),A=read(a,m), Y=last(A),[h,p]=last(Y), lo=Y.length>1?Y[Y.length-2][0]:empty;
    return leaf(h,empty,m)
      ?{kind:"copy",h,p,r:prev(h),stride:A.length-1-p,width:A.length}
      :{kind:"row",h,p,lo,j:first(h,lo),stride:1,width:A.length};
  }
  function shape(a){
    if(!a?.length)return label(a);
    const C=inspect(a);
    return label(a)+" | "+C.map(x=>"["+x.bands.map(v=>{
      const f=v.code.length===1?"g"+v.code[0]:v.code.length?"#"+v.code[0]+"+"+v.code[1]:"#"+v.row;
      return f+"→"+v.p;
    }).join(" ")+"]").join("");
  }
  function parents(a){
    if(!a?.length)return [];
    const m=meter(),T={},found=[];
    read(a,m,T);
    if(a.length===2&&a[1]>1)found.push({a:TOP,n:a[1]-1});
    if(T.source){
      const n=(a.length-T.pos)/T.stride;
      if(Number.isSafeInteger(n)&&n>0)found.push({a:counts(T.source,m),n});
    }
    return found;
  }
  function route(a,y,cap=2000){
    if(compare(a,y)<0)throw new RangeError("目标较大，无法向下到达。");
    natural(cap);
    const m=meter(),path=[];
    read(y,m);
    let A=read(a,m),c=a;
    while(compare(c,y)>0){
      if(path.length>=cap)limit();
      let n=0;
      if(A===TOP){
        if(y.length)n=y.length<2?1:y.length===2&&y[1]>1?y[1]-1:y[1];
      }else if(compare(c.slice(0,-1),y)<0){
        const [h,p]=last(last(A)),j=A.length-1;
        const stride=leaf(h,empty,m)?j-p:1;
        const N=Math.ceil((y.length-j)/stride);
        const big=cut(A,N,empty,m);
        let k=j;
        while(k<y.length&&digit(big,k,m)===y[k])k++;
        n=Math.ceil((Math.min(y.length,k+1)-j)/stride);
      }
      A=cut(A,n,empty,m);
      c=counts(A,m);
      if(compare(c,y)<0)throw new Error("下降路径出错。");
      path.push(n);
    }
    return path;
  }
  function shorten(a,m=meter()){
    const A=read(a,m);
    if(!A)return {table:TOP,keep:[]};
    const refs=new Set(), keep=[];
    for(const x of A)for(const [,p] of x)refs.add(p);
    for(let i=A.length-1;i>=0;i--){
      const x=A[i],y=A[last(keep)];
      if(x.length&&!refs.has(i)&&y?.length===x.length&&
        x.every(([h,p],k)=>y[k][1]===p&&(k+1===x.length?cmp(h,y[k][0])<0:!cmp(h,y[k][0]))))continue;
      keep.push(i);
    }
    keep.reverse();
    const id=new Map(keep.map((p,i)=>[p,i]));
    return {table:keep.map(i=>A[i].map(([h,p])=>[h,id.get(p)])),keep};
  }

  function single(a,m=meter()){return project(read(a,m));}
  function project(A){
    if(!A)return {table:TOP,keep:[]};
    const used=new Set(),k=[];
    for(const x of A)for(const [,p] of x)used.add(p);
    for(let i=A.length-1;i>=0;i--){
      const x=A[i],j=last(k),y=A[j];
      if(y&&!used.has(i)&&x.length<=y.length){
        const compatible=x.every(([h,p],r)=>p===y[r][1]&&
          (r===x.length-1?cmp(h,y[r][0])<=0:cmp(h,y[r][0])===0));
        if(compatible&&(x.length<y.length||x.length&&cmp(last(x)[0],last(y)[0])<0||used.has(j)))continue;
      }
      k.push(i);
    }
    k.reverse();
    const id=new Map(k.map((v,i)=>[v,i]));
    return {keep:k,table:k.map(i=>A[i].map(([h,p])=>[h,id.get(p)]))};
  }

  // Standard ordinary BMS <-> Pi-BMS below 1,3. See bridge.zh-CN.md.
  function bmText(M){
    return M.length?M.map(x=>"("+(x.length?x.join(","):"0")+")").join(""):"∅";
  }
  function nearest(extra,i){
    const x=extra[i];
    for(let j=0;j<x.length;j++)if(x[j]!==i-1)return j;
    return x.length&&extra[i+1]?.[0]!==i?x.length-1:x.length;
  }
  function bmProjection(a,m=meter()){
    if(a===TOP||compare(a,[1,3])>=0)throw new RangeError("完整普通 BMS 对照只用于 1,3 以下的标准式。");
    const A=read(a,m).map(col=>{
      const x=[];
      for(const [h,p] of col){
        const height=h.length===1?1:h[1]+1;
        m.pay(height);
        while(x.length<height)x.push(p);
      }
      return x;
    });
    const used=new Set(),keep=[];
    for(const x of A)for(const p of x)used.add(p);
    for(let i=A.length-1;i>=0;i--){
      const j=last(keep),x=A[i],y=A[j];
      if(y&&!used.has(i)&&(x.length<y.length||x.length===y.length&&used.has(j))&&
          x.every((p,t)=>p===y[t]))continue;
      keep.push(i);
    }
    keep.reverse();
    const ids=Array(A.length);
    keep.forEach((j,i)=>{ids[j]=i;});
    const B=keep.map(j=>A[j].map(p=>ids[p])),M=[];
    for(const x of B)M.push(x.map((p,t)=>1+(M[p][t]??0)));
    const y=last(B)??empty, p=last(y),r=y.length-1;
    const w=y.length?B.length-1-p:0;
    const t=y.length?nearest(B,B.length-1):0;
    const next=w===1&&(r===0?B[p].length>0&&B[p].every(v=>v===p-1):r===t&&B[p].length<=r);
    const relation=next?"next":t?"between":"same";
    const s=bmText(M);
    return {keep,parents:B,matrix:M,s,w,t,relation};
  }
  function fromBM(input,m=meter()){
    let M=input;
    const bad=()=>{throw new SyntaxError("请用 BM(0)(1,1)(2,1) 或 BM:0 11 21 输入普通 BMS 标准式。");};
    if(typeof M==="string"){
      if(M.length>240000)limit();
      const s=M.trim().replace(/^bms?\s*[:：]?\s*/i,"").replaceAll("，",",");
      if(!s||s==="∅")return [];
      if(/^\d+(\s+\d+)*$/.test(s)){
        M=s.split(/\s+/).map(x=>Array.from(x,Number));
      }else{
        const v=s.replace(/\s+/g,"");
        if(!/^(?:\((?:\d+(?:,\d+)*)?\))+$/.test(v))bad();
        M=v.slice(1,-1).split(")(").map(x=>x?x.split(",").map(Number):[]);
      }
    }
    if(!Array.isArray(M))bad();
    if(M.length>W)limit();
    const B=[],D=[],a=[];
    M=M.map(x=>{
      if(!Array.isArray(x)||x.some(v=>!Number.isSafeInteger(v)||v<0))bad();
      let n=x.length;while(n&&!x[n-1])n--;
      if(n>W)limit();
      return x.slice(0,n);
    });
    M.forEach((x,i)=>{
      m.pay(x.length+1);
      let q=i-1;
      const row=[];
      x.forEach((d,t)=>{
        if(!d)bad();
        while(q>=0&&(M[q][t]??0)>=d){
          q=t?B[q][t-1]:q-1;m.pay();
        }
        if(q<0||(M[q][t]??0)!==d-1)bad();
        row.push(q);
      });
      B.push(row);
      const c=Array(x.length+1).fill(0);
      for(let t=x.length-1;t>=0;t--)c[t]=exact(1+c[t+1]+(D[row[t]][t]??0));
      D.push(c);
    });
    B.forEach((x,i)=>{
      const k=nearest(B,i);
      if(a.length+k+1>W)limit();
      for(let t=1;t<=k;t++)a.push(exact(1+(D[i][0]-D[i][t])));
      a.push(exact(1+D[i][0]));
    });
    if(bmProjection(a,m).s!==bmText(M))throw new SyntaxError("该普通矩阵不在标准域内。");
    return a;
  }

  // Inverting the single-column projection. All positions of a possible
  // inserted truncation are determined by the actual row addresses.
  function sameTable(A,B){
    return A===B||A&&B&&A.length===B.length&&A.every((x,i)=>
      x.length===B[i].length&&x.every(([h,p],j)=>p===B[i][j][1]&&!cmp(h,B[i][j][0])));
  }
  function cuts(x,m){
    if(!x.length)return [empty];
    const out=[];
    let lo=empty;
    for(let j=0;j<x.length;j++){
      const [h,p]=x[j];
      for(let r=1;r<h.length;r++){
        m.pay(1+h[r]*(1+j+r));
        for(let k=0;k<h[r];k++){
          const t=child(h.slice(0,r),k);
          if(cmp(t,lo)>0)out.push(x.slice(0,j).concat([[t,p]]));
        }
      }
      m.pay(j+1);
      out.push(x.slice(0,j+1));
      lo=h;
    }
    return out;
  }
  function restore(B,m=meter()){
    if(B===TOP)return TOP;
    const A=[],C=[],idx=[];
    for(let i=0;i<B.length;i++){
      const y=B[i];
      if(y.some(([,p])=>!Number.isSafeInteger(p)||p<0||p>=i))throw new SyntaxError("父列号超出前缀。");
      let start=0,again=false;
      for(;;){
        if(A.length>=W)limit();
        const x=y.map(([h,p])=>[h,idx[p]]), options=cuts(x,m);
        let a=options.length-1;
        for(;a>=start;a--){
          A.push(options[a]);
          C.push(digit(A,A.length-1,m));
          let ok=false;
          try{ok=sameTable(read(C,m),A);}
          catch(e){if(!(e instanceof SyntaxError))throw e;}
          if(ok)break;
          A.pop();C.pop();
        }
        if(a>=start){
          if(a<options.length-1){start=a+1;continue;}
          idx.push(A.length-1);break;
        }
        if(start||again||!x.length||!last(A)?.length||y[0][1]!==i-1)
          throw new SyntaxError("所给矩阵没有合法的计数前缀。");
        again=true;
        A.push(last(A));C.push(last(C));
        if(!sameTable(read(C,m),A))throw new SyntaxError("重写列不合法。");
        idx[i-1]=A.length-1;
      }
    }
    if(!sameTable(project(A).table,B))throw new SyntaxError("单列投影不同。");
    return C;
  }
  // Default native Transfinite Bashicu matrix. A positive atom is one tree.
  const UNIT=[empty], OMEGA=[empty,[[1,UNIT]]];
  const unit=u=>u.length===1&&!u[0].length;
  function tbCmp(P,Q){
    if(P===Q)return 0;
    if(tok(P)&&tok(Q))return cmp(uAddr(P),uAddr(Q));
    P=opened(P);Q=opened(Q);
    for(let j=0;j<Math.min(P.length,Q.length);j++){
      const a=P[j],b=Q[j];
      if(a===b)continue;
      for(let r=0;r<Math.min(a.length,b.length);r++){
        const d=a[r][0]-b[r][0];
        if(d)return Math.sign(d);
        const c=tbCmp(a[r][1],b[r][1]);
        if(c)return c;
      }
      if(a.length!==b.length)return Math.sign(a.length-b.length);
    }
    return Math.sign(P.length-Q.length);
  }
  function tbase(i,m){
    if(i>150)limit();
    if(!m.ts)m.ts=[UNIT,OMEGA];
    while(m.ts.length<=i)m.ts.push([empty,[[1,last(m.ts)]]]);
    return m.ts[i];
  }
  function atoms(A){
    const x=[];let j=0;
    for(let i=1;i<A.length;i++)if(!A[i].length){x.push(A.slice(j,i));j=i;}
    if(A.length)x.push(A.slice(j));
    return x;
  }
  function tbAdd(A,B,m){
    if(!A.length||!B.length)return A.length?A:B;
    m.pay(A.length+B.length);
    const a=atoms(A),f=atoms(B)[0];
    while(a.length&&tbCmp(last(a),f)<0)a.pop();
    return a.flat().concat(B);
  }
  function diff(A,B){
    const a=atoms(A),b=atoms(B);
    let j=0;
    while(j<a.length&&j<b.length&&!tbCmp(a[j],b[j]))j++;
    return b.slice(j);
  }
  function encodeCol(v,E,m){
    const col=[];
    for(let j=0;j<v.length&&v[j]>0;){
      let k=j+1;
      while(k<v.length&&v[k]===v[j])k++;
      m.pay(E[j].length+E[k].length+1);
      for(const t of diff(E[j],E[k]))col.push([v[j],t]);
      j=k;
    }
    return col;
  }
  function tbEncode(B,height,m){
    const ends=new Map();
    for(const x of B)for(const [h] of x)ends.set(tag(h),h);
    const H=Array.from(ends.values()).sort(cmp), idx=new Map();
    const E=[empty],V=[],M=[];
    H.forEach((h,i)=>{
      const value=height(h);
      if(tbCmp(last(E),value)>=0)throw new SyntaxError("高度次序有误。");
      idx.set(tag(h),i+1);E.push(value);
    });
    m.pay((1+H.length)*B.length);
    for(const x of B){
      const v=[];
      for(const [h,p] of x){
        const r=idx.get(tag(h));
        while(v.length<r)v.push(1+(V[p][v.length]??0));
      }
      V.push(v);
      M.push(encodeCol(v,E,m));
    }
    return M;
  }
  function relative(i,path,m){
    if(!path.length)return tbase(i+1,m);
    if(i===0){
      if(path.length!==1)throw new SyntaxError("有限行端点不合法。");
      m.pay(1+path[0]);return Array(1+path[0]).fill(empty);
    }
    if(!m.rel){m.rel=new Map();}
    const id=i+"/"+tag(path);
    if(m.rel.has(id))return m.rel.get(id);
    const T=tower(empty,i,m),value=P=>tbEncode(P,h=>relative(i-1,h.slice(1),m),m);
    let A=seed(-1), offset=empty;
    for(const j of path){
      if(A.length<2)throw new SyntaxError("叶端点后还有子树。");
      const [h,p]=last(last(A)), independent=!p&&!prev(h).length&&leaf(h,T,m);
      if(j){
        const v=independent?value(A.slice(0,-1)):value(cut(A,j,T,m));
        m.pay(independent?j*v.length:1);
        offset=tbAdd(offset,independent?Array(j).fill(v).flat():v,m);
      }
      A=cut(A,j+1,T,m);
    }
    const x=tbAdd(offset,value(A),m);
    m.rel.set(id,x);return x;
  }
  function height(h,m){
    if(!h.length)return empty;
    if(h[0]===0&&h.length===1)return UNIT;
    if(h[0]===1){
      if(h.length===1)return OMEGA;
      if(h.length===2&&h[1]>0){m.pay(h[1]+1);return Array(h[1]+1).fill(empty);}
    }
    if(h[0]===2&&h.length>1&&h[1]>0){
      const i=h[1];
      return tbAdd(tbase(i,m),relative(i,h.slice(2),m),m);
    }
    throw new RangeError("端点达到原生 TBMS 的上界。");
  }
  function toTB(a,m=meter()){
    if(a===TOP||compare(a,[1,4])>=0)throw new RangeError("原生 TBMS 换算用于 1,4 严格以下的标准式。");
    return tbEncode(single(a,m).table,h=>height(h,m),m);
  }
  function tbText(M,expand=false){
    let left=150000;
    function render(A,depth){
      if(depth>155)limit();
      const i=fixedIndex(A);if(i!==-1)return uText(i,expand);
      return A.map(x=>{
        left-=2+2*x.length;if(left<0)limit();
        return "("+x.map(([v,h])=>v+(unit(h)?"":!tbCmp(h,OMEGA)?"^ω":"^"+render(h,depth+1))).join(",")+")";
      }).join("");
    }
    return M.length?render(M,0):"0";
  }
  function parseTB(text,m=meter(),extra=false){
    let s=String(text).replace(/\s/g,"").replaceAll("，",",").replaceAll("ω","w").replace(/^tb(?:ms|m)?[:：]?/i,"");
    const ft=/^f_?(?:@\d+(?:\.\d+)*|\{[^}]+\}|w(?:\+\d+)?|[eε]\d+|\d+)/i;
    if(extra){
      s=s.replace(/^q[:：]/i,"");
      if(s==="w")return OMEGA;
      if(/^f/i.test(s))return fixed(uInput(s,m));
    }
    if(!s||s==="0"||s==="∅")return empty;
    if(s.length>150000)limit();
    let pos=0;
    const peek=()=>s[pos]||"";
    function bad(){throw new SyntaxError((extra?"递归矩阵":"原生 TBMS")+" 第 "+(pos+1)+" 个字符附近有误。可输入 "+(extra?"Q:()(1^F0,1)":"TB:()(1^w)")+"。");}
    function need(c){if(peek()!==c)bad();pos++;}
    function expr(depth){
      if(depth>150)limit();
      const A=[];
      while(peek()==="("){
        if(A.length>=W)limit();
        pos++;
        const col=[];
        while(peek()!==")"){
          if(col.length)need(",");
          const k=pos;
          while(/\d/.test(peek()))pos++;
          if(k===pos)bad();
          const d=Number(s.slice(k,pos));
          if(!Number.isSafeInteger(d)||d<=0)bad();
          let h=UNIT;
          if(peek()==="^"){
            pos++;
            const a=extra&&ft.exec(s.slice(pos));
            if(a){pos+=a[0].length;h=fixed(uInput(a[0],m));}
            else if(peek()==="w"){pos++;h=OMEGA;}
            else h=expr(depth+1);
            if(!h.length)bad();
          }
          col.push([d,h]);m.pay();
        }
        need(")");A.push(col);
      }
      return A;
    }
    const A=expr(0);
    if(pos!==s.length)bad();
    return A;
  }
  function tbParents(M,m){
    const C=[],ends=[];
    for(const x of M){
      let a=empty;
      const y=[];
      for(const [d,tag0] of x){
        const v=opened(tag0);
        if(!Number.isSafeInteger(d)||d<1||!v.length||v[0].length||v.slice(1).some(t=>!t.length))
          throw new SyntaxError("末段长度须是非零原子。");
        if(y.length&&(d>last(y)[1]||d===last(y)[1]&&tbCmp(v,last(y)[2])>0))
          throw new SyntaxError("同一段内的数值或长度次序不合法。");
        a=tbAdd(a,v,m);ends.push(a);
        y.push([a,d,v]);
      }
      C.push(y);
    }
    m.pay(ends.length+M.length);
    ends.sort(tbCmp);
    const H=ends.filter((h,i)=>!i||tbCmp(ends[i-1],h));
    if(H.length*M.length>360000)limit();
    m.pay(H.length*M.length);
    const V=C.map(x=>{
      let j=0;
      return H.map(h=>{
        while(j<x.length&&tbCmp(x[j][0],h)<0)j++;
        return j<x.length?x[j][1]:0;
      });
    });
    const B=[];
    V.forEach((v,i)=>{
      const y=[];
      for(let j=0;j<v.length&&v[j];j++){
        let p=j?last(y):i-1;
        while(p>=0&&V[p][j]>=v[j]){p=j?B[p][j-1]:p-1;m.pay();}
        if(!Number.isInteger(p)||p<0||V[p][j]!==v[j]-1)throw new SyntaxError("找不到深度正好少 1 的父列。");
        y.push(p);
      }
      B.push(y);
    });
    return {H,V,B};
  }
  function locate(H,m){
    if(!H.length)return empty;
    const v=tbCmp(H,OMEGA);
    if(!v)return [1];
    if(v<0){
      if(H.some(z=>z.length))throw new SyntaxError("有限行高不规范。");
      return H.length===1?[0]:[1,H.length-1];
    }
    if(!m.loc)m.loc=new Map();
    const code=tbText(H);
    if(m.loc.has(code))return m.loc.get(code);
    let i=1;
    while(tbCmp(H,tbase(i+1,m))>0)i++;
    let h=[2,i];
    while(tbCmp(height(h,m),H)){
      m.pay(h.length);
      if(h.length>1200||tbCmp(height(h,m),H)<0)limit();
      let lo=-1,hi=0;
      while(tbCmp(height(h.concat(hi),m),H)<0){
        lo=hi;hi=2*hi+1;
        if(hi>4095)limit();
      }
      while(hi>lo+1){
        const k=(lo+hi)>>1;
        if(tbCmp(height(h.concat(k),m),H)>=0)hi=k;
        else lo=k;
      }
      h=h.concat(hi);
    }
    m.loc.set(code,h);return h;
  }
  function fromTB(input,m=meter()){
    const M=typeof input==="string"?parseTB(input,m):input;
    const {H,B}=tbParents(M,m);
    const Q=B.map(x=>{
      const y=[];
      for(let i=0;i<x.length;i++)if(i===x.length-1||x[i]!==x[i+1])y.push([locate(H[i],m),x[i]]);
      return y;
    });
    if(tbCmp(tbEncode(Q,h=>height(h,m),m),M))throw new SyntaxError("这不是规范的原生矩阵。");
    return restore(Q,m);
  }
  function tbFS(M,n,m=meter()){
    natural(n);
    if(!M.length||!last(M).length)return M.slice(0,-1);
    if(M.length>=2&&!M.at(-2).length){
      const j=fixedIndex(M.slice(-2));
      if(j!==-1)return M.slice(0,-2).concat(fixedStep(j,n,m));
    }
    const [d,h]=last(last(M)),A=M.slice(0,-1);
    if(!unit(h)){
      const x=last(M).slice(0,-1);
      for(const z of atoms(tbFS(opened(h),n,m))){x.push([d,z]);m.pay();}
      A.push(x);return A;
    }
    if(!n)return A;
    const {H,V,B}=tbParents(M,m),E=[empty].concat(H);
    const r=last(B).length-1,p=last(last(B)),w=A.length-p;
    if(n>(W-A.length)/w)limit();
    m.pay(n*w*(H.length+1));
    function above(j,t){
      while(j>p&&t<B[j].length){j=B[j][t];m.pay();}
      return j===p;
    }
    const delta=last(V).slice(0,r).map((u,t)=>u-V[p][t]);
    for(let i=1;i<=n;i++){
      for(let j=p;j<M.length-1;j++){
        const v=V[j].map((u,t)=>t<r&&above(j,t)?exact(u+exact(i*delta[t])):u);
        A.push(encodeCol(v,E,m));
      }
    }
    return A;
  }
  // Certified offsets. See tbms.zh-CN.md and alignment.zh-CN.md.
  function tbStudy(a,k=5,extended=false){
    const m=meter(),M=extended?toQ(a,m):toTB(a,m), A=read(a,m), N=new Map(),Y=new Map();
    if(a.length>35||natural(k)>20)limit();
    function nat(j){if(!N.has(j))N.set(j,tbFS(M,j,m));return N.get(j);}
    function pi(j){
      if(!Y.has(j))Y.set(j,tbEncode(project(cut(A,j,empty,m)).table,h=>extended?qHeight(h,m):height(h,m),m));
      return Y.get(j);
    }
    function locateItem(n){
      const X=pi(n);
      let lo=-1,hi=n+(extended?2*a.length+2:Math.max(0,a.length-1));
      if(tbCmp(nat(hi),X)<0)throw new Error("超出理论夹逼区间。");
      while(hi-lo>1){
        const j=(lo+hi)>>1;
        if(tbCmp(nat(j),X)>=0)hi=j;else lo=j;
      }
      const eq=!tbCmp(nat(hi),X);
      return {n,eq,index:eq?hi:lo,word:tbText(X),same:tbText(nat(n))};
    }
    if(!A.length||!last(A).length)return {word:tbText(M),items:[]};
    const base=leaf(last(last(A))[0],empty,m)?1:extended?a.length+3:Math.max(1,a.length-1), anchor=locateItem(base);
    return {word:tbText(M),base,delta:anchor.index-base,eq:anchor.eq,items:Array.from({length:k+1},(_,i)=>locateItem(i))};
  }
  // F indices occupy a height slot. Open one layer to compare with an ordinary matrix.
  const fixed=i=>[empty,[[1,i]]];
  const opened=h=>tok(h)?fixed(h):h;
  function fixedIndex(M){
    for(let k=0;k<250;k++){
      if(tok(M))return M;
      if(M.length!==2||M[0].length||M[1].length!==1||M[1][0][0]!==1)return -1;
      M=M[1][0][1];
    }
    limit();
  }
  function qSplit(a,m){
    m.pay(a.length+1);
    const link=x=>x.length===1&&x[0][0]===1&&unit(x[0][1]);
    const j=a.findIndex(link);
    if(j<0)return [a,empty];
    const y=a.slice(j).map(x=>{
      if(link(x))return empty;
      if(!x.length||!unit(x[0][1])||x[0][0]<2)throw new SyntaxError("跨过了核的边界。");
      const d=x[0][0]-1, t=x.slice(1);
      if(!t.length||t[0][0]!==d||unit(t[0][1]))t.unshift([d,UNIT]);
      return t;
    });
    return [a.slice(0,j),y];
  }
  function qLift(p,Y,m){
    m.pay(p.length+Y.length);
    return p.concat(Y.map(x=>{
      if(!x.length)return [[1,UNIT]];
      const [d,h]=x[0];
      return [[d+1,UNIT],...x.slice(unit(h)?1:0)];
    }));
  }
  function qLog(a,m){
    const [p,y]=qSplit(a,m);
    return unit(p)?y:tbAdd(p,y,m);
  }
  function qPower(x,m){
    if(!x.length)return UNIT;
    const [p]=qSplit(atoms(x)[0],m);
    return qLift(p,unit(p)?x:diff(p,x).flat(),m);
  }
  function qMul(a,b,m){
    if(!a.length||!b.length)return empty;
    if(unit(a))return b;
    if(unit(b))return a;
    return qPower(tbAdd(qLog(a,m),qLog(b,m),m),m);
  }
  function fixedStep(i,n,m){
    if(n>150)limit();
    const h=uAddr(i);
    if(indexZero(h,m)>0)return fixed(uAt(child(h,n)));
    const p=i===0?UNIT:fixed(uAt(prev(h)));
    let x=qMul(p,p,m);
    for(let j=0;j<n;j++){m.pay(x.length);x=[empty,atoms(x).map(z=>[1,z])];}
    return x;
  }
  function qWidth(D,m){
    const saved=m.qWidths??(m.qWidths=new WeakMap());
    if(saved.has(D))return saved.get(D);
    let w=UNIT;
    for(const x of D){
      m.pay();
      let v;
      if(Array.isArray(x)){
        v=x[0]===1?OMEGA:fixed(uAt(x));
      }else{
        v=tbEncode(x.A||seed(-1),h=>qAlong(x.T,h.slice(1),m),m);
      }
      w=qMul(w,v,m);
    }
    saved.set(D,w);
    return w;
  }
  function qAlong(D,path,m){
    let off=empty;
    function go(A,j){
      const cache=m.qEdges??(m.qEdges=new WeakMap());
      if(!cache.has(A))cache.set(A,new Map());
      const T=cache.get(A);
      if(!T.has(j))T.set(j,branch(A,j,m));
      return T.get(j);
    }
    for(const j of path){
      m.pay(j+1);
      if(!D.length)throw new SyntaxError("叶端点没有孩子。");
      if(j){
        const x=last(D);
        let equal;
        if(Array.isArray(x))equal=x[0]===1;
        else if(!x.A)equal=!x.T.length;
        else{
          const [h,p]=last(last(x.A));
          equal=!p&&!prev(h).length&&leaf(h,x.T,m);
        }
        const v=qWidth(go(D,j-1),m);
        if(equal)m.pay(j*v.length);
        off=tbAdd(off,equal?Array(j).fill(v).flat():v,m);
      }
      D=go(D,j);
    }
    return tbAdd(off,qWidth(D,m),m);
  }
  function qHeight(h,m){
    if(!h.length||h[0]<2)return height(h,m);
    if(indexZero(h,m)>=0)return fixed(uAt(h));
    if(h[0]===2)return height(h,m);
    const cache=m.qH??(m.qH=new Map()),s=tag(h);
    if(!cache.has(s)){
      const roots=m.qRoots??(m.qRoots=new Map());
      if(!roots.has(h[0]))roots.set(h[0],[[h[0]]]);
      cache.set(s,qAlong(roots.get(h[0]),h.slice(1),m));
    }
    return cache.get(s);
  }
  function toQ(a,m=meter()){
    if(a===TOP)throw new RangeError("外顶端不对应单个递归矩阵。");
    return tbEncode(single(a,m).table,h=>qHeight(h,m),m);
  }
  function qLargest(H,m){
    let found=null;
    function visit(T){
      m.pay();
      if(tok(T)){
        const h=uAddr(T);
        if(!found||cmp(found,h)<0)found=h;
      }else for(const x of T)for(const [,h] of x)visit(h);
    }
    visit(H);return found;
  }
  function qLocate(H,m){
    const i=fixedIndex(H);
    if(i!==-1)return uAddr(i);
    if(tbCmp(H,fixed(0))<0)return locate(H,m);
    const cache=m.qL??(m.qL=new WeakMap());
    if(cache.has(H))return cache.get(H);
    const big=qLargest(H,m);
    if(!big)throw new SyntaxError("行高缺少不动点常量。");
    let h=uAddr(uMore(uAt(big),"successor",m));
    for(;;){
      m.pay(h.length);
      if(h.length>1000)limit();
      let lo=-1,hi=0;
      while(tbCmp(qHeight(child(h,hi),m),H)<0){
        lo=hi;hi=hi*2+1;
        if(hi>2047)limit();
      }
      while(lo+1<hi){
        const k=(lo+hi)>>1;
        if(tbCmp(qHeight(child(h,k),m),H)<0)lo=k;else hi=k;
      }
      h=child(h,hi);
      if(!tbCmp(qHeight(h,m),H)){cache.set(H,h);return h;}
      if(leaf(h,empty,m))throw new SyntaxError("无法定位行高。");
    }
  }
  function fromQ(input,m=meter()){
    const M=typeof input==="string"?parseTB(input,m,true):input;
    const {H,B}=tbParents(M,m);
    const X=B.map(x=>{
      const y=[];
      for(let i=0;i<x.length;i++)if(i===x.length-1||x[i]!==x[i+1])y.push([qLocate(H[i],m),x[i]]);
      return y;
    });
    const z=restore(X,m);
    if(tbCmp(toQ(z,m),M))throw new SyntaxError("这不是规范的递归矩阵。");
    return z;
  }
  function qStudy(a,k=5){return tbStudy(a,k,true);}

  function qMeasure(M,m=meter()){
    const cache=new WeakMap();
    function size(M){
      if(cache.has(M))return cache.get(M);
      const pieces=atoms(M);
      let w=pieces.length,high=-1;
      for(const b of pieces){
        const letter=fixedIndex(b);
        if(letter!==-1){
          const h=uAddr(letter);
          for(let j=1;j<h.length;j++)w=Math.max(w,2+h[j]);
          w=Math.max(w,2);high=Math.max(high,h[0]);continue;
        }
        const [head,y]=qSplit(b,m);
        w=Math.max(w,head.length,1+y.length);
        const {H,B}=tbParents(b,m);
        for(const x of B)for(let i=0;i<x.length;i++){
          if(i+1<x.length&&x[i]===x[i+1])continue;
          const sub=size(H[i]);
          w=Math.max(w,1+sub.w);high=Math.max(high,sub.high);
        }
      }
      const v={w,high,global:Math.max(3,w,high+2)};
      cache.set(M,v);
      return v;
    }
    return size(M);
  }

  const names=Object.create(null);
  function name(keys,a){for(const k of keys.split("/"))names[k]=a;}
  name("top/∞/pi-bms/pibms/π-bms/limit of π-bms",TOP);
  name("0/∅",[]);name("w/ω",[1,2]);
  name("e0/ε0/ε₀",[1,2,3]);name("e1/ε1/ε₁",[1,2,3,3]);
  name("ew/εω",[1,2,3,3,4]);name("ee0",[1,2,3,3,4,4,5,6]);
  name("z0/ζ0/ζ₀",[1,2,3,3,4,5]);
  const G=[1,2,3,3,4,5,6,7];
  name("g0/γ0/γ₀",G);name("g1/γ1/γ₁",G.concat(3,4,5,6,7));
  name("gw/γω",G.concat(4));name("g*/fixg",G.concat(5));
  name("λ/bms/lambda/lim(bms)",[1,3]);
  name("μ/tbms/mu/lim(tbms)",[1,4]);
  name("el1/e(λ+1)",[1,3,2,3]);name("el2/e(λ·2)",[1,3,2,3,3,4,4,6]);
  name("eww",[1,3,2,3,3,4,4,5]);
  name("d(ω+1)",[1,3,4]);name("d(λ)",[1,3,6]);
  name("d(μ+1)",[1,4,5]);name("d(μ·2)",[1,4,7]);name("d(μ·ω)",[1,4,7,10,14]);
  name("d(μ·λ)",[1,4,7,10,15]);name("d(μ²)/d(μ^2)",[1,4,7,10,16]);
  name("fw/fω/f_ω/f_w",[1,4,9]);
  function parse(txt){
    let s=String(txt).trim().replaceAll("，",",");
    if(s==="[]")return empty;
    if(s.length>240000)limit();
    const pieces=s.split("|");
    if(pieces.length>2)throw new SyntaxError("结构简码不完整。");
    const list=pieces[0].split("[");
    if(list.length>2000)limit();
    let key=list.shift().trim().toLowerCase(), a;
    if(/^q\s*[:：]/i.test(key)||key.startsWith("()")&&/\^\s*f/i.test(key))a=fromQ(key);
    else if(/^(?:tb(?:ms|m)?\s*[:：(]|\(\))/i.test(key))a=fromTB(key);
    else if(/^bms?\s*[:：(]/i.test(key))a=fromBM(key);
    else if(Object.hasOwn(names,key))a=names[key]?.slice()??TOP;
    else if(/^f/i.test(key)){
      const m=meter();
      a=counts(uCode(uInput(key,m),m),m);
    }
    else if(/^s\d+$/.test(key))a=[1,natural(Number(key.slice(1)))+2];
    else if(/^d\(\d+\)$/.test(key)){
      const r=natural(Number(key.slice(2,-1)));
      if(r+1>W)limit();
      a=Array.from({length:r+1},(_,i)=>i+1);
    }else if(/^e+0$/.test(key)){
      if(key.length>80)limit();
      a=[1,2,3];
      for(let i=2;i<key.length;i++)a=[1,2,3,3,4].concat(a.map(t=>t+3));
    }else{
      const raw=key.replace(/^\((.*)\)$/,"$1").trim().replace(/\s*,\s*/g,",").replace(/\s+/g,",");
      if(!/^\d+(,\d+)*$/.test(raw))throw new SyntaxError("可输入 1,3,6、TOP[4]、G1、BMS、TBMS 或 D(3)。");
      a=raw.split(",").map(Number);
    }
    const m=meter();
    let A=read(a,m);
    for(const token of list){
      const r=token.trim().match(/^(\d+)\s*\]$/);
      if(!r)throw new SyntaxError("请用 [n] 取项，n 为非负整数。");
      A=cut(A,natural(Number(r[1])),empty,m);
    }
    const c=counts(A,m);
    if(pieces.length===2&&shape(c)!==s)throw new SyntaxError("结构简码和计数不匹配。");
    return c;
  }
  // Draw the actual sparse columns. Each horizontal band has constant parents.
  function grid(a){
    const rows=inspect(a), H=new Map();
    for(const x of rows)for(const b of x.bands)H.set(tag(b.h),b.h);
    if(H.size*rows.length>60000)limit();
    const bounds=Array.from(H.values()).sort(cmp);
    const lines=bounds.map(h=>{
      const cells=[];
      for(const x of rows){
        const b=x.bands.find(b=>cmp(b.h,h)>=0);
        cells.push(b?{p:b.p,d:1+cells[b.p].d}:{p:null,d:0});
      }
      const id=rows.findIndex(x=>x.bands.some(b=>cmp(b.h,h)===0));
      return {h,id,cells};
    });
    return {rows,lines};
  }
  function diagram(a,data={}){
    if(!a?.length||a.length>130)return;
    const {rows,lines}=grid(a);
    const gap=Math.max(36,12+9*Math.max(...a.map(v=>String(v).length))),left=76,unit=26;
    const width=left+gap*rows.length+14,height=92+unit*lines.length, elements=[];
    const text=(x,y,s,size=14,color="text")=>elements.push({type:"text",x,y,text:String(s),fill:true,fill_color:{type:color},size,align:"center"});
    const line=(x1,y1,x2,y2)=>elements.push({type:"line",x1,y1,x2,y2,stroke:true,stroke_color:{type:"gray"},width:0.65});
    const cx=i=>left+(i+0.5)*gap;
    text(37,17,"计数");
    rows.forEach(x=>text(cx(x.i),17,x.digit,15));
    line(6,33,width-8,33);
    const base=height-54;
    lines.forEach(({id,cells},i)=>{
      const y=base-unit*i;
      text(36,y,"#"+id,12,"gray");
      cells.forEach(({p,d},j)=>text(cx(j),y,data.depth?d:p===null?"·":p,14,p===null?"gray":"text"));
    });
    line(6,base+15,width-8,base+15);
    text(36,height-19,"列号",12,"gray");
    rows.forEach(x=>text(cx(x.i),height-19,x.i,12,"gray"));
    return {width,height,elements,extra_text:[]};
  }
  const notation={
    id:"pi-bms-vii-20261215",name:"Π-BMS VII",simple_name:"Π-BMS VII",
    description:[
      "输入 1,3,6、TOP[4][2]、E0、G0、G1、BMS、TBMS、F2、Fω、F{w^w}、F{e1}[5][5]、F@4.1 或 EL1。普通 BMS 输入 BM(0)(1,1)(2,1) 或 BM:0 11 21。原生 TBMS 可用 TB:()(1^w) 或 ()(1^()(1^w))。递归矩阵可用 Q:()(1^F0,1)。Sg 的计数是 1,g+2。",
      "第 0 项删末列。图中 #k 表示首次在第 k 列出现的行端点，由下往上。格内为父列号，点表示无父。列从 0 数。",
      "结构简码中 g 是裸根，#k+d 是第 k 列新端点的下一个兄弟再走 d 个零，#k 直接引用。箭头后为父列号。"
    ],
    display:{name:"计数序列",plain:label,html:label,from_display:parse,latex:a=>a===TOP?"\\mathrm{Limit\\ of\\ }\\Pi\\text{-}\\mathrm{BMS}":label(a)},
    display_equiv:{"结构简码":{name:"结构简码",plain:shape,html:shape,from_display:parse}},
    is_limit:a=>a===TOP||!!(a.length&&last(a)>1),compare,FS,FS_short:FS,FS_alter:FS,
    draw_diagram:{default_data:{depth:false},settings:[{type:"boolean",name:"显示父链长度",field_name:"depth"}],draw_diagram:diagram},
    init:()=>["TOP","1,6","F@4.1","F{e(w)}","F{e1}","F{e0}","1,5","F{w^2}","Fω","F2","F1","D(μ·ω)","TBMS","1,3,6","D(ω+1)","EL2","EL1","BMS","D(3)","G1","G0","Z0","EE0","E0","1,2","0"].map(parse),
    debug:{parse,fixedInfo,uCensus,uInput:(s)=>uInput(s,meter()),uText,uAddress:uAddr,uZero:h=>indexZero(h,meter()),uFixed:h=>counts(uCode(uChecked(h,meter()),meter())),bmProjection,fromBM,toTB,fromTB,tbFS,tbText,tbCmp,tbStudy,parseTB,toQ,fromQ,qStudy,qFS:tbFS,qText:tbText,restore,qMeasure,series,parents,route,inspect,shorten,single,describe,grid,shape,decode:a=>read(a),counts:A=>counts(A)}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
