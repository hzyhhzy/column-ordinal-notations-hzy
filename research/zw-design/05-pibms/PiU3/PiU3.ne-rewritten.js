/* Π-U III for Notation Explorer Rewritten. Standalone, no imports.
   null = TOP, [] = 0. A count digit too large for a JS safe integer is
   stored as a decimal string. No BigInt is passed back to the host.
   rule.py is the literal definition. Runs of zero steps are compressed. */
(() => {
  "use strict";
  const last=a=>a[a.length-1], isBox=Array.isArray;
  const fail=msg=>{throw new SyntaxError(msg||"无效的计数序列。")};
  function limit(){throw new RangeError("已到本次计算上限，请减小指标或缩短输入。")}
  const small=n=>n<=9007199254740991n?Number(n):String(n);
  const label=a=>a===null?"TOP":a.length?a.join(","):"0";
  function compare(a,b){
    if(a===b)return 0;
    if(a===null||b===null)return a===null?1:-1;
    for(let j=0;j<Math.min(a.length,b.length);j++){
      if(a[j]===b[j])continue;
      const u=BigInt(a[j]),v=BigInt(b[j]);
      if(u!==v)return u<v?-1:1;
    }
    return Math.sign(a.length-b.length);
  }
  function nat(n){if(!Number.isSafeInteger(n)||n<0)fail("指标必须是非负整数。");return n;}
  function engine(){
    let work=2500000,ticks=0;
    const deadline=Date.now()+1600;
    function pay(n=1){if((work-=n)<0||(!(++ticks&511)&&Date.now()>deadline))limit();}
    const depths=new WeakMap(),children=new WeakMap(),polys=new WeakMap();
    function depth(S){
      if(depths.has(S))return depths.get(S);
      pay(S.length);
      let d=0n;
      for(const x of S)d+=weight(x);
      depths.set(S,d);
      return d;
    }
    function transfer(V,W,r,a,M){
      const y=W[r][0], P=y.V, u=new Map();
      pay(V.length+P.length+W.length+y.W.length);
      M.forEach((v,t)=>{if(v>=0)u.set(v,t);});
      const J=y.W.slice();
      for(let j=0;j<W.length;j++)if(j!==r){
        const [z,c,h]=W[j];pay(h.length);
        J.push([z,Math.min(c,a-1),h.map(v=>u.has(v)?u.get(v):P.length+v)]);
      }
      return record(y.g,P.concat(V.map(v=>-Math.abs(v))),J);
    }
    function cuts(V,y,s,f,offer){
      if(s)offer(s,f);
      if(y.g&&s<3)y.V.forEach((k,j)=>{
        if(k>0&&V[f[j]]>0){
          pay(y.V.length);
          offer(3,y.V.map((v,t)=>t<j?t:Math.abs(v)<k?f[t]:-1));
        }
      });
    }
    function generation(x,i){
      const {g,V,W,spine}=x;
      if(!spine.length)spine.push(record(g-1,V,W));
      while(spine.length<=i){
        const p=last(spine);
        pay(V.length+W.length+2);
        spine.push(record(g-1,V.concat(1,2),W.concat([[p,3,p.V.map((_,j)=>j)]])));
      }
      return spine[i];
    }
    function step(S,i){
      let a=children.get(S);
      if(!a)children.set(S,a=new Map());
      if(a.has(i))return a.get(i);
      pay(S.length+i+1);
      const T=advance(S,i);
      a.set(i,T);
      return T;
    }
    function sumPoly(d,U){
      const a=poly(U),b=[d];
      for(let j=0;j<a.length;j++)b.push(a[j]+(a[j+1]||0n));
      return b;
    }
    function poly(S){
      if(!depth(S))return [];
      if(!polys.has(S))polys.set(S,coefficients(S));
      return polys.get(S);
    }

    function record(g,V=[],W=[]){pay(1+W.length);return {g,V,W,spine:[]};}
    function feed(x){
      if(x.args)return x.args;
      const {V,W}=x,A=[];
      for(let r=0;r<W.length;r++){
        const [y,s,f]=W[r];
        cuts(V,y,s,f,(a,M)=>A.push(transfer(V,W,r,a,M)));
      }
      return x.args=A;
    }
    function root(g){return g?[{h:[record(g)]}]:[];}
    function weight(x){return isBox(x)?1n+depth(x):BigInt(x.h.length?last(x.h).g:1);}
    function lower(h){
      const x=last(h);
      return h.slice(0,-1).concat(feed(x));
    }
    const prefixes=new WeakMap();
    function prefix(S){
      if(!prefixes.has(S))prefixes.set(S,S.slice(0,-1));
      return prefixes.get(S);
    }
    function advance(S,i){
      if(!S.length)fail("不能越过叶子。");
      const T=S.slice(0,-1),x=last(S);
      if(isBox(x)){
        if(x.length)for(let j=0;j<=i;j++)T.push(step(x,j));
      }else if(!x.h.length){
        if(T.length)for(let j=1,P=prefix(S);j<=i;j++)T.push(step(P,j));
      }else{
        const y=last(x.h);
        if(y.g===1){
          if(i){const t={h:lower(x.h)};for(let j=0;j<i;j++)T.push(t);}
        }else{
          pay(x.h.length*(i+1));
          for(let j=0;j<=i;j++)T.push({h:x.h.slice(0,-1).concat(generation(y,j))});
        }
      }
      return T;
    }
    function drop(S,t){
      if(t<0n||t>depth(S))fail();
      while(t){
        pay(S.length+1);
        const T=S.slice(0,-1),x=last(S),d=weight(x);
        if(t>=d){S=T;t-=d;}
        else if(isBox(x)){T.push(drop(x,t));return T;}
        else{
          const y=last(x.h);
          T.push({h:x.h.slice(0,-1).concat(record(y.g-Number(t),y.V,y.W))});
          return T;
        }
      }
      return S;
    }
    function coefficients(S){
      const x=last(S),d=depth(S);
      if(isBox(x))return sumPoly(d,x);
      if(!x.h.length)return sumPoly(d,S.slice(0,-1));
      const y=last(x.h);
      return [d,y.g>1?BigInt(y.g-1):weight({h:lower(x.h)})];
    }

    // Each new digit starts at the next sibling and descends a zero chain.
    function decode(a,trace=false){
      if(!Array.isArray(a)||!a.length)fail();
      if(a.length>16000)limit();
      const b=Number(a[0]);
      if(!Number.isSafeInteger(b)||b<1)fail("首项必须是正的安全整数。");
      let S=root(b-1),P=root(b),i=0;
      const path=trace?[[b-1,0]]:null;
      for(let j=1;j<a.length;j++){
        const next=step(P,i+1),v=BigInt(a[j]),k=depth(next)+1n-v;
        if(v<1n||k<0n)fail("第 "+(j+1)+" 位必须在 1 到 "+(depth(next)+1n)+" 之间。");
        if(trace)path.push([i+1,small(k)]);
        if(!k){S=next;i++;}
        else{P=drop(next,k-1n);S=drop(P,1n);i=0;}
      }
      return {S,path};
    }
    function expand(a,n){
      nat(n);
      if(a===null)return n?[n]:[];
      const b=a.slice(0,-1);
      if(!n||!a.length||BigInt(last(a))===1n)return b;
      if(n+b.length>16000)limit();
      const p=poly(decode(a).S).slice();
      pay(p.length*n);
      for(let j=0;j<n;j++){
        b.push(small(p[0]));
        for(let k=0;k+1<p.length;k++)p[k]+=p[k+1];
      }
      return b;
    }
    function address(a){
      if(!a?.length)return label(a);
      const path=decode(a,true).path;
      if(a.length===1)return "@"+path[0][0];
      let s="@"+a[0];
      for(let k=1;k<path.length;k++){
        const [i,z]=path[k];
        if(k===path.length-1||z){
          const zeros=BigInt(z)-(k===path.length-1?0n:1n);
          s+="."+i+(zeros?"~"+zeros:"");
        }
      }
      return s;
    }
    function fromAddress(s){
      if(!/^@\d+(\.[1-9]\d*(~[1-9]\d*)?)*$/.test(s))fail("地址示例为 @2.1.1，~k 表示再走 k 个零。");
      const fields=s.slice(1).split("."),g=nat(Number(fields.shift()));
      let S=root(g),a=[g+1];
      nat(g+1);
      for(const field of fields){
        const [i,z="0"]=field.split("~");
        if(a.length+Number(i)>16000||!depth(S))fail("地址越界。");
        let next;
        for(let j=0;j<=Number(i);j++){
          next=step(S,j);
          if(j)a.push(small(depth(next)+1n));else a[a.length-1]=small(depth(next)+1n);
        }
        S=drop(next,BigInt(z));
        a[a.length-1]=small(depth(S)+1n);
      }
      return a;
    }
    return {decode,expand,address,fromAddress,poly,depth,step,root};
  }
  function symbol(s,m){
    s=s.replaceAll("ω","w").replaceAll("ε","e").replace(/_/g,"").replace(/[₀-₉]/g,c=>String(c.charCodeAt(0)-8320));
    if(s==="w")return [1,2];
    if(s==="w^w")return [1,2,3];
    if(s==="e0"||s==="e(0)")return [2];
    if(s==="ew"||s==="e(w)")return [2,3];
    if(s==="e(w^w)")return [3];
    const p=s.match(/^e\(w\^(\d+)\)$/);
    if(p)return Number(p[1])===0?symbol("e1",m):m.expand([3],nat(Number(p[1]))+1);
    const q=s.match(/^e(?:\((\d+)\)|(\d+))$/);
    if(q)return m.expand([2,3],nat(Number(q[1]||q[2]))+1);
    fail("示例：2,3、3[5]、TOP[4][2]、e0、e1、e(w)、e(w^2)。");
  }
  function FS(a,n){return engine().expand(a,n);}
  function address(a){return engine().address(a);}
  function polynomial(a){
    if(!a?.length)return [];
    const m=engine();
    return m.poly(m.decode(a).S).map(small);
  }
  function parse(s){
    s=String(s).trim().toLowerCase().replaceAll("，",",").replaceAll("［","[").replaceAll("］","]");
    if(s.length>80000)limit();
    const r=s.replace(/^(\[\])/,"0").split("[");
    if(r.length>1000)limit();
    const key=r.shift().trim().replace(/^\((.*)\)$/,"$1").replace(/\s*,\s*/g,",").replace(/\s+/g,",");
    const m=engine();
    let a;
    if(/^(top|limit|lim|∞)$/.test(key))a=null;
    else if(key==="0")a=[];
    else if(key.startsWith("@"))a=m.fromAddress(key);
    else if(/^\d+(,\d+)*$/.test(key)){
      a=key.split(",").map(x=>small(BigInt(x)));
      m.decode(a);
    }else a=symbol(key,m);
    for(const token of r){
      const k=token.trim().match(/^(\d+)\s*\]$/);
      if(!k)fail("请用 [n] 取项。");
      a=m.expand(a,nat(Number(k[1])));
    }
    return a;
  }
  function diagram(a){
    if(!a?.length||a.length>80)return;
    const m=engine(),{path}=m.decode(a,true),p=m.poly(m.decode(a).S);
    const elements=[],cell=Math.max(42,14+9*Math.max(...a.map(x=>String(x).length),...path.map(t=>String(t[1]).length)));
    if(cell>500)return;
    const foot=p.length?"Δ  "+p.slice(0,20).join("   ")+(p.length>20?" …":""):"后继";
    if(foot.length>300)return;
    const width=Math.max(196,78+cell*a.length,16+8*foot.length),height=130;
    const put=(x,y,text,size=14,gray=false)=>elements.push({type:"text",x,y,text:String(text),fill:true,fill_color:{type:gray?"gray":"text"},size,align:"center"});
    const line=y=>elements.push({type:"line",x1:5,x2:width-5,y1:y,y2:y,stroke:true,stroke_color:{type:"gray"},width:0.6});
    ["计数","分枝","零步"].forEach((s,j)=>put(32,16+29*j,s,13,true));
    path.forEach(([i,z],k)=>{
      const x=66+cell*(k+.5);
      put(x,16,a[k],15);put(x,45,k?i:"@"+i);put(x,74,z,13,true);
    });
    line(30);line(90);put(width/2,110,foot,13);
    return {width,height,elements,extra_text:[]};
  }
  const notation={
    id:"pi-u-iii-20261215",name:"Π-U III",simple_name:"Π-U III",
    description:["合成版。2 = ε₀，2,2,3 = ε₁，2,3 = ε_ω，2,3,4 = ε_(ω²)，3 = ε_(ω^ω)。","支持计数、TOP[n]、连续取项、零步地址和常用序数名。第 0 项删末位，零的每项为零。图中 @ 是根号，Δ 是正项新增数字的逐阶前向差分初值。"],
    display:{name:"计数序列",plain:label,html:label,from_display:parse,latex:a=>a===null?"\\mathrm{TOP}":label(a)},
    display_equiv:{"零步地址":{name:"零步地址",plain:address,html:address,from_display:parse}},
    compare,is_limit:a=>a===null||!!(a.length&&BigInt(last(a))>1n),FS,FS_short:FS,FS_alter:FS,
    draw_diagram:{default_data:{},settings:[],draw_diagram:diagram},
    init:()=>["TOP","6","5","4","3","3[5]","3[3]","3[2]","e2","e1","2","2[5]","1,2,3","1,2","1","0"].map(parse),
    debug:{parse,address,polynomial}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
