/* ZW-Gamma  •  60-line Python rule in zpsi.py
 * For NE-Rewritten or Node. Pure count arrays, TOP = null.
 * Veblen index words, immutable birth arrays. No network or storage.
 */
(() => {
  "use strict";
  const TOP=null, WIDTH=12000, empty=[], unit={h:0,t:null};
  const one=[unit], omega=[unit,{h:1,t:null}];
  const isOne=x=>x.length===1 && x[0].h===0 && !x[0].t;
  const succ=x=>!!x.length && !x[x.length-1].h && !x[x.length-1].t;
  const node=(d,r,B,K)=>({d,r,B,K});
  const T=(d,r,A)=>node(d,r,empty,!A?empty:isOne(A)?one:solo(node(-d,r,empty,[[numeral(A,2)?empty:[[{A,V:[],W:empty}]]]])));
  const solo=t=>[{h:0,t}],boxed=t=>[unit,{h:1,t}];
  function limit(){throw new RangeError("ZW-Γ 网页计算上限，请缩短字或减小指标。");}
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
  const label=a=>a===TOP?"Limit of ZW-Γ":a.length?a.join(","):"0";
  const seed=m=>nat(m)>WIDTH?limit():m?[1,2*m+1]:[];
  const digit=({h,t})=>t?h+2+t.B.length+t.K.length+2*(t.d+t.r-2):h+1;
  const counts=A=>A===TOP?TOP:A.map(digit);
  function compare(x,y) {
    if(x===y)return 0;
    if(x===TOP||y===TOP)return x===TOP?1:-1;
    for(let i=0;i<Math.min(x.length,y.length);i++)
      if(x[i]!==y[i])return x[i]<y[i]?-1:1;
    return Math.sign(x.length-y.length);
  }

  const numeral=(a,n)=>a.length===n&&a.every(x=>!x.t&&!x.h);
  const three=[unit,unit,unit];
  // One descent of a word of choices. A null response omits the entire block.
  function lower(d,R,H,{A,V,W},n,pay,level){
    pay(n+3+H.length);
    if(numeral(A,3))return Array(n+1).fill(H);
    if(!numeral(A,4)){
      pay(V.length*2+3*d+1+(n+1)*(H.length+7));
      const P=V.concat(Array.from({length:d},(_,i)=>i+1)), f=P.map((_,i)=>i), out=[];
      let L=W;
      for(const [i,B] of parts(A,n,pay,level).entries()){
        const y=succ(A)?{A:B,V:i?P:V.slice(),W:L}:{A:B,V,W};
        out.push(!H.length&&isOne(B)?null:isOne(B)||numeral(B,2)?H:H.concat([[y]]));
        if(succ(A)){
          pay(W.length+6);
          L=W.concat([{A:B,P:y.V,L,s:R,f:i?f:f.slice(0,V.length)}]);
        }
      }
      return out;
    }
    let X={A:three,V:[],W:[]};
    for(let j=W.length-1;j>=0;j--){
      const e=W[j];
      if(e.s===R){X={A:e.A,V:e.P,W:e.L};break;}
    }
    const out=numeral(X.A,3)?[]:[X];
    for(const {A,P,L,s,f} of W){
      pay(P.length+3);
      if(s===R&&W.length===1)continue;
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
    const Z=out.length?out:[X], first=H.concat([[X]]);
    pay((H.length+n+1)*(n+1));
    return Array.from({length:n+1},(_,i)=>first.concat(Array(i).fill(Z)));
  }
  // Every positive part is a prefix of the largest. Part zero is the parent prefix.
  function parts(A,n,pay,level){
    const Y=reduce(A,n,pay,level+1), m=A.length-1;
    const stride=A.at(-1).t?1:(Y.length-m)/n;
    pay(1+m+n*Y.length);
    const L=[A.slice(0,-1)];
    for(let i=1;i<=n;i++)L.push(i===n?Y:Y.slice(0,Y.length-(n-i)*stride));
    return L;
  }
  function step(t,n,pay,level){
    if(level>160)limit();
    const {d,r,B,K}=t, out=[];
    pay((n+3)*8+B.length);
    if(d<0){
      const S=K.slice(0,-1), F=K.at(-1), gs=[];
      for(const D of F)if(D.length){
        const H=D.slice(0,-1);
        for(const x of D.at(-1))gs.push(lower(-d,r+2,H,x,n,pay,level));
      }
      if(gs.length){
        pay((n+1)*(gs.length+S.length+n+1));
        const keep=F.length!==1||F[0].at(-1).length!==1||gs[0][0]===gs[0][1];
        const more=[];
        for(let i=0;i<=n;i++){
          const G=[];
          for(const v of gs)if(v[i]!==null)G.push(v[i]);
          if(!keep)more.length=0;
          if(G.length)more.push(G);
          out.push(S.length||G.length?node(d,r,empty,S.concat(more)):null);
        }
      }else{
        if(S.length)out.push(node(d,r,empty,S));
        for(let i=0;i<=n;i++){
          const args=out.length?boxed(out.at(-1)).concat(i?empty:one):empty;
          out.push(node(1,1,empty,args));
        }
      }
      return out;
    }
    if(B.length&&!succ(B)){
      for(const X of parts(B,n,pay,level))out.push(node(d,r,X,K));
      return out;
    }
    if(B.length)out.push(node(d,r,B.slice(0,-1),K));
    const b=B.length?boxed(out[0]).concat(one):empty;
    if(K.length&&!succ(K)){
      for(const X of parts(K,n,pay,level))out.push(node(d,r,b,X));
    }else if(K.length){
      const h=K.slice(0,-1);
      for(let i=0;i<=n;i++)out.push(node(d,r,i?boxed(out.at(-1)):b,h));
    }else if(d===1&&r===1){
      const v=out[0]||null;
      for(let i=0;i<n;i++)out.push(v);
    }else{
      for(let i=0;i<n+Number(r>1);i++){
        const a=i&&r>1?omega.concat([{h:2,t:out.at(-1)}]):
                B.length?omega.concat([{h:2,t:out[0]},unit]):omega;
        out.push(r>1?T(d,r-1,a):T(d-1,i+1,a));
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
    let A=reduce(TOP,Math.floor(C[1]/2)+1,pay), origin=null, size=0,first=0,stride=0;
    for(let i=1;i<C.length;i++){
      if(i>=A.length){
        if(origin===null)throw invalid();
        size=Math.min(2*size,1+Math.ceil((C.length-first)/stride));
        A=reduce(origin,size,pay);
      }
      if(i>=A.length||digit(A[i])<C[i])throw invalid();
      while(digit(A[i])>C[i]){
        origin=A.slice(0,i+1);
        size=1;
        A=reduce(origin,1,pay);
        first=A.length;stride=origin.at(-1).t?1:first-origin.length+1;
      }
    }
    if(trace)Object.assign(trace,{origin,first,stride});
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
    if(K.length)return succ(K)?"derivative":"index";
    return d===1&&r===1?"eps":r>1?"iterate":"diagonal";
  }
  const Ee=[1,5,6,7,6,8,9,10,11,12,15,17,17,18,20,20,21,20,22,23,24,25,26,28,29,31];
  const names={e1:Ee.slice(0,11),ee:Ee,ew:Ee.slice(0,-1).concat(30,32),eww:Ee.slice(0,-1).concat(30,32,34),
    ez:Ee.slice(0,-1).concat(30,32,34,35,37),lambda:[1,5],"λ":[1,5],
    g0:[1,3,6],"γ0":[1,3,6],g1:[1,3,6,7,10],"γ1":[1,3,6,7,10],gw:[1,3,6,8],gww:[1,3,6,8,10],gwww:[1,3,6,8,10,12],h:[1,3,6,8,9,11,14]};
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
    if(!a||a.length<Ee.length||compare(a.slice(0,25),Ee.slice(0,25)))return null;
    const t=read(a,meter()).at(-1).t;
    if(!t||t.K.length||t.d!==1||t.r!==1||t.B.length<3)return null;
    const c=counts(t.B.slice(2));
    if(compare(c,[1])<=0||compare(c,[1,3])>0)return null;
    try{return !compare(lift(c),a)?c:null;}catch(e){if(e instanceof SyntaxError)return null;throw e;}
  }
  // levels = [[index count array, multiplicity], ...] in strictly decreasing order.
  function compose(a,levels,c,trace){
    const pay=meter(), first=[1,3];
    if(nat(a)>80||levels.length>80)limit();
    if(!c?.length||compare(c,first)>0)throw new RangeError("ξ 须在 1 到 ε₀ 之间。");
    read(c,pay);
    if(!a&&!levels.length)return c.slice();
    let K=levels.length?first:[],h=a;
    const outer=a+Number(!!levels.length);
    let Z=outer>1?reduce(read(names.g0,pay),outer-1,pay):read([1,3,5,7],pay);
    function put(n){
      if(trace)trace.push(n);
      Z=reduce(Z,n,pay);
    }
    function lower(n,k){
      if(n)return put(n);
      for(let i=0;i<k;i++)put(1);
      put(0);
    }
    for(const [I,b] of levels){
      if(I===null||!Array.isArray(I)||!nat(b))throw invalid();
      if(h+b>80)limit();
      const last=I.concat(1);
      if(compare(last,K)>0)throw new RangeError("V 的下标须小于 ε₀，并按从外到内严格递减排列。相同下标可用次数合并。");
      read(last,pay);
      if(!h&&!I.length)put(0);else descent(K,last,pay,n=>lower(n,h+1));
      put(b);
      K=I;h+=b;
    }
    if(c.length===1)lower(0,a===1&&!levels.length?0:h);
    else{
      for(let i=0;i<K.length;i++)lower(0,h+1);
      descent(first,c,pay,n=>lower(n,h));
    }
    return counts(Z);
  }
  function shape(a){
    if(a===TOP||!a.length||a.length>120)return label(a);
    const A=read(a,meter());
    const rows=A.map(({h,t})=>!t?String(h):h+"@"+t.d+"."+t.r+"/"+t.B.length+"/"+t.K.length);
    return label(a)+" | "+rows.join(" ");
  }
  function parse(raw){
    const s=String(raw).trim().replaceAll("，",",");
    if(s.length>160000)limit();
    const pay=meter(), v=s.split("|"), parts=v[0].split("[");
    if(parts.length>1800)limit();
    const key=parts.shift().trim().toLowerCase();
    let a;
    if(/^(top|∞|zw-?(γ|gamma)|limit\s+of\s+zw-?(γ|gamma))$/i.test(key))a=TOP;
    else if(Object.hasOwn(names,key))a=names[key].slice();
    else if(/^e\([\d,\s]+\)$/.test(key))a=lift(parse(key.slice(2,-1)));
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
    // The suffix after the last decrease has already matched the actual stream.
    const n=1+(a.length-trace.first)/trace.stride;
    if(Number.isInteger(n)&&n>0)found.push({u:counts(A),n});
    return found;
  }
  const latex=a=>a===TOP?"\\mathrm{Limit\\ of\\ ZW\\text{-}}\\Gamma":label(a);
  const notation={
    id:"zw-gamma-20261214-r1",name:"ZW-Γ",simple_name:"ZW-Γ",
    description:[
      "纯计数按字典序比较，第 0 项删尾。可输入 TOP、S3、P2.1、1,3,4,6 及连续的 [n]。",
      "结构简码为深度@族.级/自变量列数/下标列数，普通节点只给深度。λ 是 S2。Ee 表示 ε_(λ+ε₀)，Eww 是它的第 2 项。E(1,2,3,3) 把 ξ=1,2,3,3 代入 ε_(λ+ξ)。",
      "G0、G1、Gw、Gww、Gwww 是 Γ₀、Γ₁、Γ_ω、Γ_(ω^ω)、Γ_(ω^(ω^ω))。H 是 P1.1[3][1][1]。下标与自变量用同一套森林展开。"
    ],
    display:{name:"计数序列",plain:label,html:label,latex,from_display:parse},
    display_equiv:{"结构简码":{name:"结构简码",plain:shape,html:shape,latex,from_display:parse}},
    compare,is_limit:a=>a===TOP||!!(a.length&&a.at(-1)>1),FS,FS_short:FS,FS_alter:FS,
    init:()=>["TOP","S5","S4","S3","P2.2","P2.1","1,5,7","λ","P1.1","Gwww","Gww","H","Gw","G1","G0","1,3,5","S1","1,2","0"].map(parse),
    gamma:{parse,parents,series,route,lift,unlift,compose,decode:a=>read(a,meter()),kind:a=>a===TOP?"top":a.length?kind(read(a,meter()).at(-1),meter()):"zero",
      counts,digit,inspect:a=>{const pay=meter(),A=read(a,pay);return !A?[]:A.map(x=>({h:x.h,t:x.t,kind:kind(x,pay)}));}}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
