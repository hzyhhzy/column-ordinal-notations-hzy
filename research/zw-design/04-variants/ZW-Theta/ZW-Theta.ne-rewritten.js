/* ZW-Theta  •  60-line Python rule in zw_theta.py
 * For NE-Rewritten or Node. Pure count arrays, TOP = null.
 * Persistent index stacks, immutable birth arrays. No network or storage.
 */
(() => {
  "use strict";
  const TOP=null, WIDTH=12000, empty=[], unit={h:0,t:null};
  const one=[unit], omega=[unit,{h:1,t:null}];
  const isOne=x=>x.length===1 && x[0].h===0 && !x[0].t;
  const succ=x=>!!x.length && !x[x.length-1].h && !x[x.length-1].t;
  const node=(d,r,B,K)=>({d,r,B,K});
  const push=(K,S)=>({prev:K,S,k:1+(K?K.k:0)});
  const T=(d,r,A)=>node(d,r,empty,A?push(null,push(null,isOne(A)?[]:[{A,V:empty,W:empty}])):null);
  const solo=t=>[{h:0,t}];
  function limit(){throw new RangeError("ZW-Θ 网页计算上限，请缩短字或减小指标。");}
  function nat(n){
    if (!Number.isSafeInteger(n)||n<0) throw new RangeError("指标应为非负整数。");
    return n;
  }
  function meter(){
    let space=2900000,tick=0;
    const end=Date.now()+1600;
    return (k=1)=>{
      space-=k;
      if(space<0||((++tick&255)===0&&Date.now()>end)) limit();
    };
  }
  const invalid=()=>new SyntaxError("该计数不是标准字。");
  const label=a=>a===TOP?"Limit of ZW-Θ":a.length?a.join(","):"0";
  const seed=m=>nat(m)>WIDTH?limit():m?[1,2*m+1]:[];
  const digit=({h,t})=>t?h+2+t.B.length+(t.K?t.K.k:0)+2*(t.d+t.r-2):h+1;
  const counts=A=>A===TOP?TOP:A.map(digit);
  function compare(x,y) {
    if(x===y)return 0;
    if(x===TOP||y===TOP)return x===TOP?1:-1;
    for(let i=0;i<Math.min(x.length,y.length);i++)
      if(x[i]!==y[i])return x[i]<y[i]?-1:1;
    return Math.sign(x.length-y.length);
  }

  const two=a=>a.length===2&&a.every(x=>!x.t&&!x.h);
  const available=(V,W)=>W.some(({s,P,f})=>s||P.some((v,i)=>v>0&&V[f[i]]>0));
  function calls(R,V,W,pay){
    const out=[];
    for(let j=W.length-1;j>=0;j--){
      const {A,P,L,s,f}=W[j];
      pay(P.length+3);
      if(!out.length&&s===R || W.length===1&&
          (s||P.some((v,i)=>v>0&&V[f[i]]>0))){
        out.push({A,V:P,W:L});continue;
      }
      let high=s===R?P.length:0;
      function option(a,M){
        pay(5+P.length+V.length*2+L.length+W.length);
        const u=new Map();
        for(let i=0;i<M.length;i++)if(M[i]>=0)u.set(M[i],i);
        const wires=L.slice();
        for(const e of W)if(e.P!==P){
          pay(6+e.f.length);
          wires.push({A:e.A,P:e.P,L:e.L,s:Math.min(e.s,a-1),
            f:e.f.map(i=>u.get(i)??P.length+i)});
        }
        out.push({A,V:P.concat(V.map(i=>-Math.abs(i))),W:wires});
      }
      if(s)option(s,f);
      for(let k=P.length-1;k>=0;k--){
        if(P[k]<=high||V[f[k]]<=0)continue;
        high=P[k];
        pay(P.length);
        option(R,P.map((v,i)=>i<k?i:Math.abs(v)<high?f[i]:-1));
      }
    }
    return out;
  }
  // Build successive prefixes of the last exponent. Empty S is a single unit.
  function powers(M,d,r,n,pay,level){
    const {S,prev:U}=M;
    if(!S.length)return Array(n).fill(U);
    pay(n+1+S.length);
    pay((n+1)*S.length);
    const G=Array.from({length:n+1},()=>S.slice(0,-1));
    {
      const {A,V,W}=S.at(-1);
      pay(n+1);
      if(two(A)){
        const ys=calls(r+2,V,W,pay);
        pay(ys.length*(n+1));
        for(const row of G)for(const y of ys)row.push(y);
      }else if(!succ(A)){
        for(let i=0;i<=n;i++){
          const X=reduce(A,i,pay,level+1);
          if(isOne(X)){
            for(const y of calls(r+2,V,W,pay))G[i].push(y);
          }else G[i].push({A:X,V,W});
        }
      }else{
        pay(3*d+V.length*2+A.length+1);
        const P=V.concat(Array.from({length:d},(_,i)=>i+1)), f=P.map((_,i)=>i);
        const X=A.slice(0,-1);
        const rise=two(X)&&available(V,W);
        let L=W;
        for(let i=0;i<G.length;i++){
          pay(4+W.length);
          const V0=i?P:V.slice();
          G[i].push({A:X,V:V0,W:L});
          L=W.concat([{A:X,P:V0,L,s:r+2,f:i?f:f.slice(0,V0.length)}]);
          // L freezes the raw row before eliminating the finite tail in the visible group.
          if(i&&rise)while(two(G[i].at(-1).A)){
            const z=G[i].pop();
            for(const y of calls(r+2,z.V,z.W,pay))G[i].push(y);
          }
        }
      }
    }
    let Q=U;
    return G.map(C=>Q=push(Q,C));
  }
  function step(t,n,pay,level){
    const {d,r,B,K}=t, out=[];
    pay((n+3)*8+B.length);
    if(B.length&&!succ(B)){
      for(let i=0;i<=n;i++)out.push(node(d,r,reduce(B,i,pay,level+1),K));
      return out;
    }
    if(B.length)out.push(node(d,r,B.slice(0,-1),K));
    let b=B.length?solo(out[0]).concat(one):empty;
    if(K&&K.S){
      const G=powers(K.S,d,r,n,pay,level);
      let J=K.prev;
      out.push(node(d,r,b,J));
      for(const C of G){
        J=push(J,C);
        out.push(node(d,r,b,J));
      }
    }else if(K){
      if(!B.length)out.push(node(d,r,empty,K.prev));
      for(let i=0;i<n+Number(!!B.length);i++){
        out.push(node(d,r,b.length?b:solo(out.at(-1)),K.prev));
        b=empty;
      }
    }else if(d===1&&r===1){
      const v=out[0]||null;
      for(let i=0;i<n;i++)out.push(v);
    }else{
      for(let i=0;i<n+Number(r>1);i++){
        const a=omega.concat(b);
        out.push(r>1?T(d,r-1,a):T(d-1,i+1,a));
        if(r>1)b=solo(out.at(-1));
      }
    }
    return out;
  }
  function reduce(A,n,pay,level=0){
    if(level>160||nat(n)>WIDTH)limit();
    if(A===TOP)return n?[unit,{h:1,t:T(n,1)}]:[];
    pay(A.length+1);
    const P=A.slice(0,-1);
    if(!n||!A.length||succ(A))return P;
    const {h,t}=A.at(-1);
    if(P.length+n>WIDTH)limit();
    if(t){
      const ys=step(t,n,pay,level);
      if(P.length+ys.length>WIDTH)limit();
      ys.forEach((v,i)=>P.push({h:h+i,t:v}));
    }else{
      let j=P.length-1;
      while(P[j].h!==h-1)j--;
      const block=[{h:h-1,t:null}];
      if(P[j].t)block.push({h,t:P[j].t});
      for(let k=j+1;k<P.length;k++)block.push(P[k]);
      if(P.length+n*block.length>WIDTH)limit();
      pay(n*block.length);
      for(let i=0;i<n;i++)for(const x of block)P.push(x);
    }
    return P;
  }
  function read(C,pay,trace){
    if(C===TOP)return TOP;
    if(!Array.isArray(C))throw invalid();
    if(C.length>WIDTH)limit();
    if(!C.length)return [];
    if(C[0]!==1||C.some(k=>!Number.isSafeInteger(k)||k<=0))throw invalid();
    if(C.length===1)return one;
    let A=reduce(TOP,Math.floor(C[1]/2)+1,pay), origin=null, size=0;
    for(let i=1;i<C.length;i++){
      if(i>=A.length){
        if(origin===null)throw invalid();
        size=Math.min(2*size,C.length-origin.length+1);
        A=reduce(origin,size,pay);
      }
      if(i>=A.length||digit(A[i])<C[i])throw invalid();
      while(digit(A[i])>C[i]){
        origin=A.slice(0,i+1);
        size=1;
        A=reduce(origin,1,pay);
      }
    }
    if(trace)trace.origin=origin;
    return A.slice(0,C.length);
  }
  function FS(a,n){
    const pay=meter();
    return counts(reduce(read(a,pay),n,pay));
  }
  function kind(x,pay){
    if(!x.t)return x.h?"tree":"one";
    const {B,K,d,r}=x.t;
    if(B.length&&!succ(B))return "arg";
    if(K){
      if(!K.S)return "successor";
      const rows=K.S.S;
      if(!rows.length)return "repeat";
      const {A,V,W}=rows.at(-1);
      if(two(A)){
        const y=calls(r+2,V,W,pay).length;
        if(y)return y===1?"single":"packet";
        return rows.length>1?"pop":"omega";
      }
      if(A.length===3&&succ(A)&&two(A.slice(0,2))&&available(V,W))return "rise";
      return succ(A)?"grow":"label";
    }
    return d===1&&r===1?"eps":r>1?"iterate":"diagonal";
  }
  const Ee=[1,5,6,7,8,9,10,11,10,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,31,33,34,35,37,39];
  const names={e1:Ee.slice(0,23),ee:Ee,ew:Ee.slice(0,-1).concat(38,40),eww:Ee.slice(0,-1).concat(38,40,42),
    ez:Ee.slice(0,-1).concat(38,40,42,43,45),lambda:[1,5],"λ":[1,5]};
  function series(a,n=5){
    const pay=meter();
    if(nat(n)>100)limit();
    const A=read(a,pay);
    return Array.from({length:n+1},(_,i)=>counts(reduce(A,i,pay)));
  }
  function descent(a,b,pay,visit){
    if(b===TOP&&a!==TOP)throw new RangeError("目标高于当前式。");
    if(compare(a,b)<0)throw new RangeError("目标高于当前式。");
    const path=[];
    if(a===TOP){
      if(b===TOP)return path;
      const d=!b.length?0:b.length===1?1:Math.max(1,Math.floor((b[1]+Number(b.length>2))/2));
      path.push(d);
      a=seed(d);
    }
    let X=read(a,pay);
    while(compare(counts(X),b)>0){
      if(path.length>16000)limit();
      pay(X.length+1);
      let n=0;
      if(compare(counts(X.slice(0,-1)),b)<0){
        if(succ(X))throw invalid();
        const m=reduce(X,1,pay).length;
        const stride=reduce(X,2,pay).length-m;
        let lo=1,hi=1+Math.max(0,Math.ceil((b.length-m)/stride));
        while(lo<hi){
          const i=Math.floor((lo+hi)/2);
          if(compare(counts(reduce(X,i,pay)),b)<0)lo=i+1;
          else hi=i;
        }
        n=lo;
      }
      path.push(n);
      X=reduce(X,n,pay);
      if(visit)visit(n);
    }
    if(compare(counts(X),b))throw invalid();
    return path;
  }
  function route(a,b){
    const pay=meter();
    read(b,pay);
    return descent(a,b,pay);
  }
  function lift(c){
    const pay=meter();
    if(!c?.length||compare(c,[1,3])>0)throw new RangeError("ξ 须在 1 到 ε₀ 之间。");
    read(c,pay);
    if(c.length===1)return names.e1.slice();
    let Y=read(Ee,pay);
    descent([1,3],c,pay,n=>{
      const m=Y.length;
      Y=reduce(Y,n||1,pay);
      if(!n)Y=Y.slice(0,m);
    });
    return counts(Y);
  }
  function unlift(a){
    if(!compare(a,names.e1))return [1];
    if(!a||a.length<Ee.length||compare(a.slice(0,34),Ee.slice(0,34)))return null;
    const t=read(a,meter()).at(-1).t;
    if(!t||t.K||t.d!==1||t.r!==1||t.B.length<2)return null;
    const c=counts(t.B.slice(1));
    if(compare(c,[1])<=0||compare(c,[1,3])>0)return null;
    try{return !compare(lift(c),a)?c:null;}catch(e){if(e instanceof SyntaxError)return null;throw e;}
  }
  function shape(a){
    if(a===TOP||!a.length||a.length>120)return label(a);
    const A=read(a,meter());
    const rows=A.map(({h,t})=>!t?String(h):h+"@"+t.d+"."+t.r+"/"+t.B.length+"/"+(t.K?t.K.k:0));
    return label(a)+" | "+rows.join(" ");
  }
  function parse(raw){
    const s=String(raw).trim().replaceAll("，",",");
    if(s.length>160000)limit();
    const pay=meter(), v=s.split("|"), parts=v[0].split("[");
    if(parts.length>1800)limit();
    const key=parts.shift().trim().toLowerCase();
    let a;
    if(/^(top|∞|zw-?(θ|theta)|limit\s+of\s+zw-?(θ|theta))$/i.test(key))a=TOP;
    else if(Object.hasOwn(names,key))a=names[key].slice();
    else if(/^e\([\d,\s]+\)$/.test(key))a=lift(parse(key.slice(2,-1)));
    else if(/^x[1-9]\d*$/.test(key)){
      const k=nat(Number(key.slice(1)));
      if(k+16>WIDTH)limit();
      a=[1,3,5,7,9,10,12,13,15,16,17,18,19,20,
         ...Array.from({length:k},(_,i)=>22+2*i),21+2*k,23+2*k];
    }
    else if(/^s\d+$/.test(key))a=seed(Number(key.slice(1)));
    else if(/^p[1-9]\d*\.[1-9]\d*$/.test(key)){
      const [d,r]=key.slice(1).split(".").map(Number);
      a=counts(reduce(reduce(TOP,d+1,pay),r,pay));
    }else{
      const c=key.replace(/^\((.*)\)$/,"$1").trim().replace(/\s*,\s*/g,",").replace(/\s+/g,",");
      if(c==="0"||c==="∅"||s==="[]")a=[];
      else if(/^\d+(,\d+)*$/.test(c))a=c.split(",").map(Number);
      else throw new SyntaxError("可输入 1,3,4,6、S3[1]、P2.1、Ee[2] 或 TOP。");
    }
    let A=read(a,pay);
    if(s!=="[]")for(const part of parts){
      const k=part.trim().match(/^\s*(\d+)\s*\]$/);
      if(!k)throw new SyntaxError("请用 [n] 取项。");
      A=reduce(A,Number(k[1]),pay);
    }
    a=counts(A);
    if(v.length>1&&shape(a)!==s)throw new SyntaxError("结构简码与计数不符。");
    return a;
  }
  function parents(a){
    if(!a?.length)return [];
    const pay=meter(), trace={}, found=[];
    read(a,pay,trace);
    if(a.length===2&&a[1]>1&&a[1]%2)found.push({u:TOP,n:(a[1]-1)/2});
    // Only the final decrease can be the parent. Every later digit is maximal.
    const A=trace.origin;
    if(!A)return found;
    const m=reduce(A,1,pay).length;
    if(m>a.length)return found;
    const k=reduce(A,2,pay).length-m;
    const n=1+(a.length-m)/k;
    if(Number.isInteger(n)&&!compare(a,counts(reduce(A,n,pay))))found.push({u:counts(A),n});
    return found;
  }
  const latex=a=>a===TOP?"\\mathrm{Limit\\ of\\ ZW\\text{-}}\\Theta":label(a);
  const notation={
    id:"zw-theta-20261214-rise",name:"ZW-Θ",simple_name:"ZW-Θ",
    description:[
      "纯计数按字典序比较，第 0 项删尾。可输入 TOP、S3、P2.1、1,3,4,6 及连续的 [n]。",
      "结构简码为深度@族.级/自变量列数/下标栈长度，普通节点只给深度。λ 是 S2。Ee 表示 ε_(λ+ε₀)，Eww 是它的第 2 项。E(1,2,3,3) 把 ξ=1,2,3,3 代入 ε_(λ+ξ)。",
      "从末行展开。标号 3 有可用线时，正份继续返回到下一个极限。X10 是切换对照例的新版计数。极限下标分两层积累前缀。末幂的指数为后继时只增加系数，为极限时逐项提高指数。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex,from_display:parse},
    display_equiv:{"结构简码":{name:"结构简码",plain:shape,html:shape,latex,from_display:parse}},
    compare,is_limit:a=>a===TOP||!!(a.length&&a.at(-1)>1),FS,FS_short:FS,FS_alter:FS,
    init:()=>["TOP","S5","S4","S3","P2.2","P2.1","1,5,7","λ","P1.1","1,3,4,6","S1","1,2","0"].map(parse),
    theta:{parse,parents,series,route,lift,unlift,decode:a=>read(a,meter()),kind:a=>a===TOP?"top":a.length?kind(read(a,meter()).at(-1),meter()):"zero",
      counts,digit,inspect:a=>{const pay=meter(),A=read(a,pay);return !A?[]:A.map(x=>({h:x.h,t:x.t,kind:kind(x,pay)}));}}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
