/* Π‑BMS · native count arrays, TOP = null. For NE-Rewritten and Node.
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
    let calls=0,budget=5200000;
    function pay(n=1){
      budget-=n;
      if(budget<0||((++calls&511)===0&&Date.now()>end))limit();
    }
    return {pay,bare:new Map(),nodes:new WeakMap(),back:new WeakMap(),sections:new WeakMap(),costs:new WeakMap(),growth:new WeakMap()};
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
  function returns(x,m){
    if(m.back.has(x))return m.back.get(x);
    const {V,F}=x, T=[];
    m.back.set(x,T);
    const pad=V.map(v=>-Math.abs(v));
    m.pay(V.length+F.length+1);
    for(let l=F.length-1;l>=0;l--){
      const {y,s,f}=F[l], P=y.V;
      // The last full link is restored literally. Other links can still carry all inputs.
      if(l===F.length-1&&s===3){T.push(y);continue;}
      function restore(a,M){
        m.pay(1+M.length+P.length+V.length+y.F.length+F.length);
        const u=new Map();
        M.forEach((v,j)=>{if(v>=0)u.set(v,j);});
        const incoming=F.map(t=>{
          m.pay(t.f.length+1);
          return {y:t.y,s:Math.min(t.s,a-1),f:t.f.map(b=>u.get(b)??(P.length+b))};
        });
        T.push(rec(y.g,P.concat(pad),y.F.concat(incoming)));
      }
      if(s)restore(s,f);
      if(s===3)continue;
      let k=0;
      for(let j=P.length-1;j>=0;j--){
        if(P[j]>k&&V[f[j]]>0){
          k=P[j];
          restore(3,P.map((v,t)=>t<j?t:Math.abs(v)<k?f[t]:-1));
        }
      }
    }
    return T;
  }
  const matrix=(A,T)=>({A,T});
  const box=T=>matrix(seed(-1),T);
  function branch(D,i,m){
    m.pay(D.length+i+1);
    const X=last(D), L=D.slice(0,-1);
    if(!Array.isArray(X)){
      const {A,T}=X;
      let Y=cut(A,i,T,m);
      if(i&&!Y[A.length-1].length)Y=A.slice(0,-1);
      if(Y.length>1)L.push(matrix(Y,T));
      return L;
    }
    const low=X.map(x=>x.g===1?returns(x,m):null);
    let count=i+1;
    if(X.length===1){
      const x=X[0];
      if(x.g>1){L.push([growth(x,i,m)[i]]);return L;}
      const T=low[0];
      if(T.length<2){L.push(box(T.length?[T]:empty));return branch(L,i+1,m);}
      if(last(x.F).s===3){L.push([T[0]]);count--;}
    }
    for(let j=0;j<count;j++){
      const B=[];
      for(let k=0;k<X.length;k++){
        const group=low[k]||growth(X[k],j,m), take=low[k]?group.length:j+1;
        m.pay(take+1);
        for(let q=0;q<take;q++)B.push(group[q]);
      }
      m.pay(j+1);
      L.push(box(B.length?Array(j+1).fill(B):empty));
    }
    return L;
  }
  function leaf(h,T,m){
    if(h.length===1)return h[0]<0?!T.length:!h[0];
    m.pay(h.length);
    let D=T;
    if(h[0]>=0){
      if(!m.bare.has(h[0]))m.bare.set(h[0],[[rec(h[0])]]);
      D=m.bare.get(h[0]);
    }
    for(let k=1;k<h.length;k++){
      let next=m.nodes.get(D);
      if(!next){next=new Map();m.nodes.set(D,next);}
      if(!next.has(h[k]))next.set(h[k],branch(D,h[k],m));
      D=next.get(h[k]);
    }
    return !D.length;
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
      if(n>W-B.length)limit();
      m.pay(n*(1+h.length+C.length));
      for(let k=0;k<n;k++)B.push(C.concat([[child(h,j+k),p]]));
      return B;
    }
    const r=prev(h), w=B.length-p;
    if(n>Math.floor((W-B.length)/w))limit();
    if(r.length&&(!C.length||cmp(last(C)[0],r)!==0))C.push([r,p]);
    const U=B[p].filter(e=>cmp(e[0],r)>0);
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
      if(leaf(h,empty,m)){
        h=prev(h);
        fee+=cost(A,p,h,m);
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
      for(let t=c-C[j];t>0;t--){
        m.pay(j+1);
        const old=A.slice(0,j+1);
        let n=1;
        if(t===1){
          const [h,p]=last(A[j]);
          const stride=leaf(h,empty,m)?j-p:1;
          n=Math.ceil((C.length-j)/stride);
          if(trace){trace.source=old;trace.stride=stride;trace.pos=j;}
        }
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

  function single(a,m=meter()){
    const A=read(a,m);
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
  name("d(μ+1)",[1,4,5]);name("d(μ·2)",[1,4,7]);name("d(μ·ω)",[1,4,7,10,13,16,20]);
  function parse(txt){
    let s=String(txt).trim().replaceAll("，",",");
    if(s==="[]")return empty;
    if(s.length>240000)limit();
    const pieces=s.split("|");
    if(pieces.length>2)throw new SyntaxError("结构简码不完整。");
    const list=pieces[0].split("[");
    if(list.length>2000)limit();
    let key=list.shift().trim().toLowerCase(), a;
    if(/^bms?\s*[:：(]/i.test(key))a=fromBM(key);
    else if(Object.hasOwn(names,key))a=names[key]?.slice()??TOP;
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
    id:"pi-bms-20261214",name:"Π-BMS",simple_name:"Π-BMS",
    description:[
      "输入 1,3,6、TOP[4][2]、E0、G0、G1、BMS、TBMS、EL1 或 EL2。普通 BMS 输入 BM(0)(1,1)(2,1) 或 BM:0 11 21。Sg 的计数是 1,g+2。",
      "第 0 项删末列。图中 #k 表示首次在第 k 列出现的行端点，由下往上。格内为父列号，点表示无父。列从 0 数。",
      "结构简码中 g 是裸根，#k+d 是第 k 列新端点的下一个兄弟再走 d 个零，#k 直接引用。箭头后为父列号。"
    ],
    display:{name:"计数序列",plain:label,html:label,from_display:parse,latex:a=>a===TOP?"\\mathrm{Limit\\ of\\ }\\Pi\\text{-}\\mathrm{BMS}":label(a)},
    display_equiv:{"结构简码":{name:"结构简码",plain:shape,html:shape,from_display:parse}},
    is_limit:a=>a===TOP||!!(a.length&&last(a)>1),compare,FS,FS_short:FS,FS_alter:FS,
    draw_diagram:{default_data:{depth:false},settings:[{type:"boolean",name:"显示父链长度",field_name:"depth"}],draw_diagram:diagram},
    init:()=>["TOP","1,6","1,5","1,4,8","D(μ·ω)","TBMS","1,3,6","D(ω+1)","EL2","EL1","BMS","D(3)","G1","G0","Z0","EE0","E0","1,2","0"].map(parse),
    debug:{parse,bmProjection,fromBM,series,parents,route,inspect,shorten,single,describe,grid,shape,decode:a=>read(a),counts:A=>counts(A)}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
