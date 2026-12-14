/* ZW-V. Load in NE-Rewritten or require() in Node. The 60-line reference
 * is zw_v.py. Controls are the user's ZW-r. A null index is a Gamma atom.
 * Public values are positive-integer encodings. They are NOT lexicographic.
 */
(() => {
"use strict";
const MAX=10000, DEPTH=360, M=Number.isSafeInteger;
const ONE=[[[],[]]], seed=n=>Array.from({length:n},(_,i)=>i+1);
const L=[[null,seed(5)]], OMEGA=[[[],ONE]], isOne=t=>!!t&&t[0]!==null&&!t[0].length&&!t[1].length;
const fail=(text="式子不在这套标准形中")=>{throw new RangeError(text)};
function budget(){
  let left=5200000, end=Date.now()+1900, steps=0;
  return (cost=1,d=0)=>{
    if((left-=cost)<0 || d>DEPTH || (++steps%1024===0&&Date.now()>end))fail("达到网页计算上限，请减小指标或深度");
  };
}
const nat=x=>M(x)&&x>=0&&x<=MAX?x:fail("指标或宽度超出范围");
const lex=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++) if(a[i]!==b[i])return Math.sign(a[i]-b[i]);
  return Math.sign(a.length-b.length)};
const eq=(a,b)=>lex(a,b)===0;
const parts=t=>t[0]===null?[[t],[]]:t;
function cmp(x,y,p,d=0){
  p(1,d);
  if(x===y)return 0;
  if(x===null||y===null)return x===null?1:-1;
  for(let i=0;i<Math.min(x.length,y.length);i++){
    const u=x[i],v=y[i];if(u===v)continue;
    let c;
    if(u[0]===null&&v[0]===null){p(Math.min(u[1].length,v[1].length));c=lex(u[1],v[1]);}
    else{
      const [a,b]=parts(u),[r,s]=parts(v), k=cmp(a,r,p,d+1);
      c=k<0?cmp(b,[v],p,d+1):k>0?cmp([u],s,p,d+1):cmp(b,s,p,d+1);
    }
    if(c)return c;
  }
  return Math.sign(x.length-y.length);
}
function phi(a,b,p){
  if(!b.length&&a.length===1&&a[0][0]===null)return a;
  if(b.length===1&&cmp(parts(b[0])[0],a,p)>0)return b;
  return [[a,b]];
}
const W=(x,p)=>phi([],x,p), E=(x,p)=>phi(ONE,x,p);
function add(x,y,p){
  if(!y.length)return x;
  let i=x.length;
  while(i>0&&cmp([x[i-1]],[y[0]],p)<0)i--;
  p(i+y.length);return x.slice(0,i).concat(y);
}
function ordered(x,t,p){
  if(x.length&&cmp([x.at(-1)],[t],p)<0)fail("各加数应从大到小排列");
  x.push(t);
}

// A stream of columns in the underlying ZW-r control.
const unit={h:1,w:[]};
function rnext(s,k,p){
  if(!s)return {h:k+1,w:[]};
  const {h,w}=s.x,j=s.j++;
  if(h>2){
    if(!j){p(1+w.length);s.out=w;s.cuts=[-1];w.forEach((e,i)=>{if(e.f.length===i)s.cuts.push(i)})}
    const t={h:h-1,w:s.out},m=s.out.length;
    p(1+2*m);
    const i=j<s.cuts.length?s.cuts[j]:m-1;
    s.out=s.out.concat([{t,i,f:Array.from({length:m},(_,r)=>r)}]);
    return t;
  }
  if(h!==2)fail("无法继续读入控制串");
  const r=j%(w.length+1);
  if(!r)return unit;
  const {t,i,f}=w[r-1];
  if(i<0||f[i]!==i)return t;
  const v=t.w;
  p(2*w.length+v.length);
  const u=w.map((_,k)=>k<i?k:v.length+k);
  for(let k=0;k<v.length;k++)if(v[k].t.h<v[i].t.h)u[f[k]]=k;
  return {h:t.h,w:v.concat(w.map(e=>{
    p(e.f.length+1);return {t:e.t,i:e.i,f:e.f.map(z=>u[z])};
  }))};
}
function readR(a,p){
  let s=null,t;
  for(let k=0;k<a.length;k++){
    p();
    if(!M(a[k])||a[k]<1)fail("控制串须为正整数");
    t=rnext(s,k,p);
    if(a[k]>t.h)fail("控制串第 "+(k+1)+" 位过大");
    while(a[k]<t.h){p();s={x:t,j:0};t=rnext(s,k,p)}
  }
  return t;
}
function raw(a,n,p){
  const b=a.slice(0,-1);
  if(!n||a.at(-1)===1)return b;
  const h=a.at(-1);
  if(h>2){nat(b.length+n);return b.concat(Array(n).fill(h-1))}
  const z=[1,...readR(a,p).w.map(e=>e.t.h)];
  nat(b.length+z.length*n);p(z.length*n);
  for(let j=0;j<n;j++)b.push(...z);
  return b;
}
function step(x,n,p,d=0){
  nat(n);p(1,d);
  if(x===null)return n?[[null,seed(n-1)]]:[];
  if(!x.length)return [];
  const [a,b]=x.at(-1),rest=x.slice(0,-1);
  p(1+rest.length);
  if(a===null){
    if(b.length&&b.at(-1)>1)return rest.concat([[null,raw(b,n,p)]]);
    let r=b.length?[[null,b.slice(0,-1)]]:[];
    if(n>DEPTH)fail("嵌套太深");
    for(let j=0;j<n+(b.length?0:1);j++)r=phi(j?r:r.concat(r),[],p);
    return rest.concat(r);
  }
  if(b.length&&!isOne(b.at(-1)))return rest.concat(phi(a,step(b,n,p,d+1),p));
  if(!a.length){
    if(!b.length)return rest;
    const t=W(b.slice(0,-1),p)[0];
    nat(rest.length+n+1);
    return rest.concat(Array(n+1).fill(t));
  }
  let r=b.length?phi(a,b.slice(0,-1),p):[];
  if(!n&&b.length)return rest.concat(r);
  if(!isOne(a.at(-1)))return rest.concat(phi(step(a,n,p,d+1),r.concat(r),p));
  if(n>DEPTH)fail("嵌套太深");
  for(let j=0;j<n+(b.length?0:1);j++)r=phi(a.slice(0,-1),j?r:r.concat(r),p);
  return rest.concat(r);
}
function encode(x,p){
  if(x===null)return null;
  const out=[];
  function emit(x,d,k){
    p(1+x.length,d);
    for(const [a,b] of x){
      nat(out.length+1);
      if(a===null){
        out.push(3*k+2);
        nat(out.length+b.length);
        for(const h of b)out.push(3*h);
      }else {out.push(3*k+1);emit(a,d+1,2*d+1);emit(b,d+1,2*d+2)}
    }
  }
  emit(x,0,0);return out;
}
function decode(s,p,strict=true){
  if(s===null)return null;
  nat(s.length);
  let i=0;
  function take(d,k){
    p(1,d);
    const t=[];
    while(i<s.length&&(s[i]===3*k+1||s[i]===3*k+2)){
      const h=s[i++];let v;
      if(h%3===2){
        const b=[];
        while(i<s.length&&s[i]%3===0)b.push(s[i++]/3);
        if(strict)readR(b,p);
        v=[null,b];
      }else{
        const a=take(d+1,2*d+1),b=take(d+1,2*d+2);
        if(strict&&phi(a,b,p)[0]?.[0]!==a)fail("可约去的不动点外层");
        v=[a,b];
      }
      if(strict)ordered(t,v,p);else t.push(v);
    }
    return t;
  }
  const t=take(0,0);if(i!==s.length)fail("结构码的位置不合法");return t;
}

function plainTree(x,p,d=1){
  p(x.length+1,d);const w=[];
  for(const [a,b] of x){
    if(!Array.isArray(a)||a.length)fail("不在 GWC 的共用片段中");
    w.push(d,...plainTree(b,p,d+1));nat(w.length);
  }
  return w;
}
function units(seq,p){
  p(seq.length+1);let i=0;const out=[];
  while(i<seq.length){
    if(seq[i]!==1)fail("单根段须以 1 开始");
    const k=i++;
    while(i<seq.length&&seq[i]>1)i++;
    out.push(seq.slice(k,i));
  }
  return out;
}
function forest(w,p,d=0){
  p(1,d);const t=[];
  for(const u of units(w,p))ordered(t,[[],forest(u.slice(1).map(h=>h-1),p,d+1)],p);
  return t;
}
function anchor(x,p){
  if(!cmp(x,L,p))return [1,3];
  const [a,b]=x[0];
  if(a===null||cmp(a,ONE,p)!==0||b.length<2||cmp(b.slice(0,1),L,p)!==0)fail("不在 GWC 的共用片段中");
  return [1,3,...plainTree(b.slice(1),p,3)];
}
const end=p=>E(L.concat(E([],p)),p);
function asG(x,p,d=0){
  p(x.length+1,d);
  if(!d&&cmp(x,end(p),p)===0)return [1,3,3,5];
  const out=[];
  for(const t of x){
    const [a,b]=t;
    if(a===null||a.length)out.push(...anchor([t],p));
    else{
      let z=b;
      while(z.length&&z[0][0]!==null&&!z[0][0].length){p();z=z[0][1]}
      if(!z.length)out.push(1,...plainTree(b,p,2));
      else{
        const head=z.slice(0,1),base=anchor(head,p);
        const v=cmp(head,b.slice(0,1),p)===0?b.slice(1):b;
        const rest=asG(v,p,d+1);
        nat(base.length+out.length+rest.length);
        out.push(...base,...rest.map(k=>k+1));
      }
    }
    nat(out.length);
  }
  return out;
}
function fromG(seq,p,d=0){
  p(1,d);
  if(!d&&eq(seq,[1,3,3,5]))return end(p);
  const result=[];
  for(const w of units(seq,p)){
    let term;
    if(w.length===1||w[1]===2)term=W(forest(w.slice(1).map(k=>k-1),p),p);
    else{
      if(w[1]!==3)fail("不在 GWC 的共用片段中");
      let i=2;while(i<w.length&&w[i]>=3)i++;
      const eta=forest(w.slice(2,i).map(k=>k-2),p);
      const a=eta.length?E(L.concat(eta),p):L;
      const b=fromG(w.slice(i).map(k=>k-1),p,d+1);
      term=W(add(a,b,p),p);
    }
    ordered(result,term[0],p);
  }
  if(!d&&!eq(seq,asG(result,p)))fail("不是共用片段的标准 GWC 计数");
  return result;
}
function asText(t,p,d=0){
  if(t===null)return "TOP";
  p(t.length+1,d);
  return t.map(([a,b])=>{
    if(a===null)return "G("+(b.every((h,i)=>h===i+1)?"S"+b.length:b.join(","))+")";
    if(!a.length&&!b.length)return "1";
    if(!a.length)return "W("+asText(b,p,d+1)+")";
    if(a.length===1&&isOne(a[0]))return "E("+asText(b,p,d+1)+")";
    return "V("+asText(a,p,d+1)+","+asText(b,p,d+1)+")";
  }).join("+")||"0";
}
function asTeX(t,p,d=0){
  if(t===null)return "\\mathrm{Limit\\ of\\ ZW\\text{-}V}";
  p(t.length+1,d);
  return t.map(([a,b])=>{
    if(a===null)return "\\Gamma_{"+(b.every((h,i)=>h===i+1)?"S_{"+b.length+"}":"("+b.join(",")+")")+"}";
    if(!a.length&&!b.length)return "1";
    if(!a.length)return "\\omega^{"+asTeX(b,p,d+1)+"}";
    if(a.length===1&&isOne(a[0]))return "\\varepsilon_{"+asTeX(b,p,d+1)+"}";
    return "\\varphi_{"+asTeX(a,p,d+1)+"}("+asTeX(b,p,d+1)+")";
  }).join("+")||"0";
}
function nums(s){
  if(s==="0"||s==="")return [];
  if(!/^\d+(,\d+)*$/.test(s))fail("请输入以逗号分隔的正整数");
  const w=s.split(",").map(Number);
  nat(w.length);
  if(w.some(i=>!M(i)||i<=0))fail("请输入正整数");
  return w;
}
function formula(s,p){
  let i=0;
  const eat=c=>{if(s[i++]!==c)fail("缺少 "+c)};
  function read(d){
    p(1,d);
    const x=[];
    for(;;){
      let c=s[i++],t;
      if(c==="0"){
        if(x.length||s[i]==="+")fail("零应单独书写");
        return x;
      }
      if(c==="1")t=ONE;
      else if(c==="L")t=L;
      else if(c==="G"||c==="C"){
        eat("(");const j=s.indexOf(")",i);if(j<0)fail("缺少 )");
        const token=s.slice(i,j);i=j+1;
        if(c==="C")t=fromG(nums(token),p);
        else{
          const w=/^S\d+$/.test(token)?seed(nat(Number(token.slice(1)))):nums(token);
          readR(w,p);t=[[null,w]];
        }
      }else if(c==="W"||c==="V"||c==="E"){
        eat("(");
        let z=read(d+1);
        if(c==="V"){eat(",");t=phi(z,read(d+1),p)}
        else t=c==="E"?E(z,p):W(z,p);
        eat(")");
      }else fail("可输入 E(L+1)、V(L+1,0)、G(S5)、C(1,3,3,4,3) 或结构码");
      if(!t.length&&(x.length||s[i]==="+"))fail("零应单独书写");
      for(const u of t)ordered(x,u,p);
      if(s[i]!=="+")return x;
      i++;
    }
  }
  const r=read(0);if(i!==s.length)fail("式子末尾有多余字符");
  return r;
}
function parse(input){
  const p=budget();
  let s=String(input).trim();if(s.length>100000)fail("输入过长");
  s=s.replaceAll("，",",").replaceAll("Λ","L").replaceAll("Γ","G").replaceAll("φ","V")
     .replaceAll("ε","E").replaceAll("ω","W");
  if(s==="[]"||s==="∅")return [];
  if(/^\d+(?:\s+\d+)+$/.test(s))s=s.replace(/\s+/g,",");
  s=s.replace(/\s/g,"").toUpperCase();
  const [head,...tail]=s.split("[");if(!head||tail.length>1200)fail("输入有误或操作数太多");
  let t;
  if(/^(TOP|∞|ZW-?V|LIMITOFZW-?V)$/.test(head))t=null;
  else if(/^\d+(,\d+)*$/.test(head))t=decode(nums(head),p);
  else if(/^S\d+$/.test(head))t=formula("G("+head+")",p);
  else t=formula(head,p);
  for(const v of tail){
    if(!/^\d+\]$/.test(v))fail("取项写作 [n]");
    t=step(t,Number(v.slice(0,-1)),p);
    encode(t,p);
  }
  return encode(t,p);
}
const plain=a=>a===null?"TOP":a.join(",")||"0";
function display(a){
  const p=budget();return asText(decode(a,p,false),p);
}
function tex(a){
  if(a&&a.length>430)return plain(a);
  const p=budget();return asTeX(decode(a,p,false),p);
}
function matchG(a){
  if(a===null)return "TOP";
  try{
    const p=budget(),v=asG(decode(a,p,false),p);
    return "C("+(v.join(",")||"0")+")";
  }catch(_){return display(a)}
}
function FS(a,n){
  const p=budget();
  return encode(step(decode(a,p,false),n,p),p);
}
function compare(a,b){
  const p=budget();
  return cmp(decode(a,p,false),decode(b,p,false),p);
}
function isLimit(a){
  if(a===null)return true;
  const t=decode(a,budget(),false);
  return t.length>0&&!isOne(t.at(-1));
}
const notation={
 id:"zw-v-20261214",name:"ZW-V",simple_name:"ZW-V",
 description:[
   "按正规式比较。结构码不按字典序。L 是 G(S5) 的缩写。W(x) 表示 ω 的 x 次幂，E(x) 表示 ε 数，V(a,b) 表示二元 Veblen 函数。",
   "G(S5) 或 G(1,2,3,4,5) 表示用 ZW-r 下标的 Γ 数。按原稿强度假设，L 对应 BMS 极限。TOP 是全系统顶端。",
   "试输入 E(L+1)[2]、E(L+W(1)+1)、V(L+1,0) 或 C(1,3,3,4,3)。C 表示 GWC-ΦR 共用片段的计数，超出该片段显示结构式。",
   "加数请降序写。遇到不动点时自动约去多余的外层。第 0 项按参数取，未必是截尾。"
 ],
 display:{name:"结构式",plain:display,html:display,latex:tex,from_display:parse},
 display_equiv:{
   "结构码":{name:"结构码",plain,html:plain,latex:plain,from_display:parse},
   "GWC":{name:"GWC-ΦR 共用片段",plain:matchG,html:matchG,latex:matchG,from_display:parse}
 },
 compare,is_limit:isLimit,
 FS,FS_short:FS,FS_alter:FS,
 init:()=>["TOP","G(S6)","G(1,2,3,4,5,1)","V(L+1,0)","E(L+E(0))","E(L+W(1))",
           "E(L+1)","W(W(L+L))","W(L+L)","L","G(S0)","V(1+1,0)","E(0)","W(1)","1","0"].map(parse)
};
if(typeof register_notation==="function")register_notation(notation);
if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
