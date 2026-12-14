/* Fold-P4 · 回传矩阵 · 2026-12-15
 * NER / Node / local browser. Reference implementation: fold_p4.py.
 * External value = positive count string/number array. [] = 0, null = TOP.
 * Captures and changes of coordinates are shared. No ordinal evaluator is used by FS.
 */
(() => {
  "use strict";
  const TOP=null, Z=[], UNIT=[Z], WIDTH=4600, MAXD=1600;
  const label=c=>c===TOP?"Limit of Fold-P4":c.length?c.join(","):"0";
  const root=p=>p<0?Z:[[p,UNIT]], seed=W=>[Z,[[0,[W]]]];
  const arm=(h,E,p=-1)=>[[p,UNIT,h,E]];
  const atom=C=>!!C.length&&C[0].length===4;
  const skip=W=>atom(W.at(-1))||W.at(-1).at(-1)[0]<W.length-2;
  function invalid(m){throw new SyntaxError(m||"不是 Fold-P4 的标准计数序列。");}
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
      const rec={g,B,f:{t:B.t},until:g?B.len:(gate(B).i?.pos??-1n)};
      let counts=B.counts;
      if(g){
        if(g>WIDTH)limit();
        counts=counts.slice();counts[g]=(counts[g]||0n)+1n;
      }
      return {kind:1,t,B,rec,v,counts,len:B.len+BigInt(!!v),live:v?B.live.concat(v):B.live,
        size:B.size+1n,last:rec,bag:new Map()};
    }
    function joined(r,T){
      return {g:r.g,B:r.B,until:r.until,f:{t:T.t,via:T,prev:r.f,forw:new Map(),back:new Map()}};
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
        if(x.live&&x.pos<E.rec.until)a=cat(a,single(E.rec),null);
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
    // The lower arguments are compared only for calls that need the full choice.
    // Enumerate source slots lazily. Repeating a source alone does not identify its arguments.
    let serial=0;
    const ids=new WeakMap();
    function identity(x){
      if(!ids.has(x))ids.set(x,++serial);
      return ids.get(x);
    }
    function fields(E){
      if(E.fields)return E.fields;
      if(E.len>16000n)limit("低层位置表过宽。");
      if(!E.kind)return Z;
      pay(Number(1n+E.len));
      if(E.kind===1)return E.fields=E.v?fields(E.B).concat(E.v):fields(E.B);
      const a=fields(E.B).slice();
      for(const x of fields(E.old)){
        const y=send(E,x);
        if(y.t===E.t)a.push(y);
      }
      if(BigInt(a.length)!==E.len)throw Error("位置表长度不合。");
      return E.fields=a;
    }
    function sign(i,r,outer){
      let a=String(r.B.size);
      if(i.g<=1||!r.B.counts.slice(1,i.g).some(Boolean))return a;
      for(const v of fields(r.B)){
        pay();
        if(v.g>=i.g)continue;
        const y=forward(r.f,v);
        a+="."+identity(outer?forward(outer,y):y);
      }
      return a;
    }
    function picked(E,i,bag){
      if(bag.size===1n)return [bag.last];
      if(E.pick)return E.pick;
      if(bag.size>40000n)limit("共用切口的记录过多。");
      const M=new Map();
      for(const r of records(bag)){
        pay(2);M.set(sign(i,r),r);
      }
      const drop=new Set();
      for(const r of M.values()){
        const B=bucket(r.B,i);
        if(B.size>40000n)limit();
        for(const s of records(B)){
          pay(2);drop.add(sign(i,s,r.f));
        }
      }
      drop.add(sign(i,bag.last));
      const out=[bag.last];
      for(const [k,r] of M)if(!drop.has(k))out.push(r);
      return E.pick=out;
    }
    // X stores several possible histories and just ONE previous column.
    function column(X,p=-1){return arm(X.D[0].g,X,p);}
    function start(h){return column({D:[{g:h,B:nil}],prev:null});}
    function first(X){
      if(X.first)return X.first;
      for(let j=0;j<X.D.length;j++){
        let r=X.D[j];
        const route=[];
        while(!r.g){
          const {i,bag}=gate(r.B);
          if(!i)break;
          pay();
          route.push(String(i.pos));
          if(route.length>WIDTH)limit();
          r=join(r.B,i,bag.last);
        }
        if(r.g)return X.first={...r,route,steps:route.length,index:j};
      }
      return X.first={g:0,B:X.D[0].B,steps:0,route:[],index:-1};
    }
    function focus(X){
      if(X.front)return X.front;
      const H=[],todo=[];
      let joins=0,branched=0;
      for(let k=X.D.length-1;k>=0;k--)todo.push([X.D[k],false]);
      while(todo.length){
        pay();
        const [t,broad]=todo.pop();
        const {g,B:E}=t;
        if(g){H.push(t);continue;}
        const {i,bag}=gate(E);
        if(!i)continue;
        const wide=broad||i.pos===0n;
        const D=wide?picked(E,i,bag):[bag.last];
        joins+=D.length;
        branched+=D.length-1;
        if(joins>32000||H.length+todo.length+D.length>5000)limit("同步候选过多，先缩小指标。");
        for(let j=D.length-1;j>=0;j--)todo.push([join(E,i,D[j]),wide]);
      }
      return X.front={H,joins,branched};
    }
    function lowerAll(X){
      const {H}=focus(X);
      return H.map(({g,B})=>({g:g-1,B}));
    }
    function saveAll(D){
      return D.map(({g,B})=>({g,B:grow(g,B)}));
    }
    function initialQ(X){
      if(X.Q)return X.Q;
      const Q=[Z,root(0)];
      if(X.prev)Q.push(column(X.prev,0));
      Q.push(root(1),[[0,UNIT],[0,[Z,Z]]]);
      qInfo.set(Q,6n);
      return X.Q=Q;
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
        const [[p,,h,X]]=C;
        const l=A.length-1;
        if(first(X).g){
          if(!h)yield root(p);
          let D=lowerAll(X),prev=X.prev;
          for(;;){
            pay(1+D.length);
            const V={D,prev};
            yield column(V,p);
            prev=V;D=saveAll(D);
          }
        }
        let Q;
        for(let j=0;;j++){
          pay(3);
          yield root(j?l+2*j-1:p);
          if(!j)Q=initialQ(X);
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
      const [[,,h,X]]=C;
      return h?n:first(X).g?n+1:2*n;
    }
    function reduce(A,n,level=0){
      if(nat(n)>WIDTH||level>220)limit();
      if(A===TOP)return n>1?[start(n-2)]:n?[Z]:Z;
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
          const [[p,,h,X]]=C,base=2n+(p<0?0n:f(p));
          if(z>=base){
            const a=Number(z-base);
            if(X.D.length===1)return column({D:[{g:a,B:X.D[0].B}],prev:X.prev},p);
            let V=X;
            for(let n=h;n>a;n--)V={D:lowerAll(V),prev:V.prev};
            return column(V,p);
          }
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
    function read(c,log=null){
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
        if(log){
          const V=B[j],c1=amount(B,1),w=amount(B,2)-c1;
          const isX=atom(V),h=isX?V[0][2]:null;
          const target=isX?(h||first(V[0][3]).g):null;
          log.push({at:j,from:String(d),to:String(want+1n),desc:String(d-want-1n),
            span:w,root:c1-w,h,target,kind:isX?(target?(h?"降高":"返回"):"配对"):"复制",
            parent:isX?null:V.at(-1)[0]});
        }
        stream=feed(B);
        A[j]=stream.next().value;
        ctr.change(j);
      }
      return A;
    }
    function expand(A,c,n){
      if(nat(n)>WIDTH)limit();
      if(!n&&A!==TOP)return c.slice(0,-1);
      const C=A?.at(-1);
      if(C&&atom(C)){
        const [[p,,h,X]]=C,base=p<0?0n:BigInt(c[p]);
        const y=c.slice(0,-1);
        const g=h||first(X).g;
        if(g){
          if(y.length+n+Number(!h)>WIDTH)limit();
          if(!h)y.push(digit(base+1n));
          return y.concat(Array(n).fill(digit(base+BigInt(g)+1n)));
        }
        if(y.length+2*n>WIDTH)limit();
        let v=base;
        for(let j=0;j<n;j++){
          y.push(digit(v+1n));
          v+=8n+3n*BigInt(j);y.push(digit(v));
        }
        return y;
      }
      return counts(reduce(A,n));
    }
    return {read,counts,picked,fields,reduce,expand,pay,gate,gateFor:bucket,focus,first,grow,join,forward,inverse,nil};
  }
  // An optional evaluator of the U index on the one-layer family. It is
  // independent of stepping and follows the projection lemma in single.md.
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
    j:[4,3,3,3],z:[4,3,3,1,2],a:[4,3,3,2,1,1,1,2],mix:[5,4,4,1,3,1,2],rep:[5,5,4,4,3,3,3,2,1,2,2,2],w:[1,2],e0:[1,2,4],z0:[1,2,4,6],pw:[1,2,4,6,7],g0:[1,2,4,6,8],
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
  function weight(e,t){
    const E=t.B,g=t.g;
    if(g>1||E.counts.length>2||E.live.length>160)limit();
    if(!E.live.length)return g?omega:one;
    let a=shiftCNF(rank(e,g,E,1));
    if(a.length&&!a.at(-1)[0].length)a=a.slice(0,-1);
    return a.length?a:one;
  }
  function simpleRank(e,X){
    if(!X)return Z;
    if(X.ranked)return X.ranked;
    const todo=[];
    for(let v=X;v&&!v.ranked;v=v.prev)todo.push(v);
    let u=todo.at(-1).prev?.ranked||Z;
    for(let j=todo.length-1;j>=0;j--){
      const v=todo[j];
      let a=one;
      for(const t of v.D){
        const w=weight(e,t);
        if(cmpCNF(w,a)>0)a=w;
      }
      e.pay(2+a.length+u.length);
      u=v.ranked=plusCNF(u,a);
    }
    return u;
  }
  // Relative to ε₀, the first three branches of 5[2] admit a direct reading.
  // See witness.md for all the shifts, including the exception at the first term of Z.
  function aboveE0(c){
    if(c.length<2||c[0]!==4)return "";
    const b=c.slice(1);
    let j=0;
    while(b[j]===3)j++;
    if(j>3||b.slice(j).some(t=>t!==1&&t!==2))return "";
    const small=n=>n?[[Z,BigInt(n)]]:Z;
    const pow=(v,n=1)=>n?[[v,BigInt(n)]]:Z;
    const show=a=>"U(ε₀ + "+cnfText(a)+")";
    if(!j)return b.every(x=>x===2)?show(small(b.length)):"";
    if(j<3){
      if(b.length!==j)return "";
      return show(pow(small(j)));
    }
    return show(pow([[one,2n]]));
  }
  function twoLevels(c){
    if(c[0]!==4||c[1]!==3||c[2]!==3||c.length<4||c[3]>2)return aboveE0(c);
    if(!c.slice(3).every(x=>x===1||x===2)||c.at(-1)!==2)return "";
    const small=n=>n?[[Z,BigInt(n)]]:Z;
    const pow=(v,n=1)=>n?[[v,BigInt(n)]]:Z;
    const o=k=>plusCNF(omega,small(k));
    const parts=c.slice(3).join("").split("1");
    let n=parts[0].length+Number(parts.length>1);
    let base=n===1?pow(small(2)):pow(o(n-1));
    let a=o(n),add=pow(a);
    for(let j=1;j<parts.length;j++){
      const k=parts[j].length+Number(j+1<parts.length);
      if(!a.length||!k)return "";
      if(cmpCNF(a,omega)===0){
        if(k>1)base=plusCNF(base,pow(small(k)));
        a=small(k+1);
      }else{
        if(a.at(-1)[0].length)return "";
        const m=a.at(-1)[1]-1n;
        a=a.slice(0,-1);
        if(m)a=a.concat([[Z,m]]);
        base=plusCNF(base,pow(a,k-1));
      }
      add=pow(a);
    }
    return "U(ε₀ + "+cnfText(plusCNF(base,add))+")";
  }
  function oldAnchor(c,which=2){
    if(c?.length>5&&c[0]===4&&c[1]===3&&c[2]===3&&c[3]===1&&c[4]===1&&c.slice(5).every(t=>t===2)){
      const n=c.length-5,e=2+n*(n-1)/2;
      return "U(ε₀ + "+(e===2?"ω²·2":e===3?"ω³":"ω^"+e)+")";
    }
    if(!c||c.length<8||compare(c.slice(0,7),[4,3,3,2,1,1,1]))return "";
    const bx="ε₀ + ω^(ω + 1)";
    if(c.length===8&&c[7]===2)return "U(ε₀ + ω^(ω + 1)·2)";
    if(c[7]!==1||!c.slice(8).every(v=>v===2)||c.length===8)return "";
    const m=c.length-8-Number(which<3);
    return "U("+bx+(m?" + ω^ω"+(m===1?"":"·"+m):"")+(which<3?" + ω":"")+")";
  }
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
    // Clean two-level family, derived in ../Fold-P/two.md and witness.md. No branch of FS reads these formulas.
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
    if(c[0]===4&&c[1]===3&&c[2]===3){
      const v=twoLevels(c);
      if(v)return v;
    }
    const C=A.at(-1);
    if(atom(C)&&C[0][2]<2&&C[0][3].D[0].B.counts.length<=2){
      return "U("+cnfText(simpleRank(e,C[0][3]))+")";
    }
    return "";
  }
  function FS(c,n){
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
    const j=s.search(/[\[↓]/),head=(j<0?s:s.slice(0,j)).trim();
    const tail=j<0?"":s.slice(j).replace(/\s+/g,"");
    const h=Object.hasOwn(aliases,head)?aliases[head]:head;
    let c;
    if(/^(top|limit|limit of fold-p4|∞|极限|zω|zw)$/.test(h))c=TOP;
    else if(/^(0|∅)$/.test(h))c=[];
    else if(Object.hasOwn(names,h))c=names[h].slice();
    else if(/^t\d+$/.test(h))c=tb(+h.slice(1));
    else if(/^e\((?:[2-9]|[1-9]\d+)\+1\)$/.test(h))c=[nat(+h.slice(2,-3)),1,6,2,7,4];
    else if(/^u[1-9]\d*$/.test(h)){
      const n=nat(+h.slice(1));if(n>WIDTH)limit();c=Array(n).fill(2);
    }else if(/^z[1-9]\d*$/.test(h)&&Number(h.slice(1))>=3)c=[nat(+h.slice(1))+3];
    else if(/^\d+(?:(?:\s*,\s*|\s+)\d+)*$/.test(h))c=h.split(/\s*,\s*|\s+/).map(asDigit);
    else invalid("可输入计数、TOP、E0、BHO、BO、λ、EL、T3、T、G、U3、Z3 或连续 [n]。");
    if(info!==undefined&&raw!==shape(c)&&raw!==calibrate(c)&&!Object.values(views).some(v=>raw===v.plain(c)))invalid();
    if(!/^(?:\[\d+\](?:\^\d+)?|↓[1-9]\d*)*$/.test(tail))invalid("请按 [n] 给出非负整数指标，重复可写 [n]^k。");
    const p=[];
    for(const m of tail.matchAll(/\[(\d+)\](?:\^(\d+))?|↓([1-9]\d*)/g)){
      if(m[3]){if(p.length>=1024||m[3].length>MAXD)limit();p.push(BigInt(m[3]));continue;}
      const times=m[2]===undefined?1:nat(+m[2]);
      if(p.length+times>1024)limit("路径超过 1024 步，仍可直接输入计数。");
      for(let j=0;j<times;j++)p.push(nat(+m[1]));
    }
    const e=engine();
    let phase=0;
    if(c===TOP&&p.length&&typeof p[0]==="number")c=e.expand(TOP,TOP,p[phase++]);
    let A=e.read(c);
    for(let k=phase;k<p.length;k++){
      if(typeof p[k]==="bigint"){
        if(!c?.length||p[k]>=BigInt(c.at(-1)))invalid("同宽下降超出了当前末位。");
        c=c.slice(0,-1).concat(digit(BigInt(c.at(-1))-p[k])); A=e.read(c);continue;
      }
      if(k===p.length-1)return e.expand(A,c,p[k]);
      A=e.reduce(A,p[k]);c=e.counts(A);
    }
    return c;
  }
  // For a pure word each arm can be exhausted independently. A run in which
  // every column of the input has the same digit has a closed form.
  function ones(c){
    if(c===TOP)return null;
    if(c.length&&c[0]>1&&c.every(v=>v===c[0])){
      const a=BigInt(c[0]),n=BigInt(c.length);
      if(a===2n)return {total:String(10n*n),tail:"10",method:"flat"};
      const t=n===1n?a+8n:9n+(a-1n)*(1n<<(n-2n));
      return {total:String(9n*n+(a-1n)*(1n<<(n-1n))),tail:String(t),method:"flat"};
    }
    const e=engine(),A=e.read(c);
    if(A.some(C=>C.length&&!atom(C)))return null;
    let total=0n,tail=0n;
    for(const C of A){
      if(!C.length){total++;tail=1n;continue;}
      let D=C[0][3].D;
      let cost=0;
      for(;;){
        e.pay(D.length+2);
        if(D.length===1&&D[0].g){cost+=D[0].g;D=[{g:0,B:D[0].B}];}
        const s=e.focus({D});
        if(!s.H.length){cost+=10;break;}
        cost+=D[0].g?1:2;
        D=s.H.map(r=>({g:r.g-1,B:r.B}));
        if(cost>22000)limit();
      }
      tail=BigInt(cost);total+=tail;
    }
    return {total:String(total),tail:String(tail),method:"steps"};
  }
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
    const [[p,,h,X]]=C,E=X.D[0].B;
    return (p>=0?"@"+p:"")+"X"+h+"{"+E.live.map(x=>x.g).join(".")+";"+E.size+"}"+(X.D.length>1?"×"+X.D.length:"");
  }
  function safeRank(e,A,c){
    try{return rankText(e,A,c);}catch(err){if(err instanceof RangeError)return "";throw err;}
  }
  function previous(c){return oldAnchor(c,2);}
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
      const [[p,,h,X]]=C;
      const E=X.D[0].B;
      const q={...v,kind:"arm",p,h,width:X.D.length,base:!!X.prev,
        levels:E.live.map(x=>x.g),slots:String(E.len),saved:String(E.size)};
      if(details||j===last){
        const {i,bag}=e.gate(E);
        q.cut=i?String(i.pos):null;
        q.candidates=String(bag.size);
        q.choices=String(bag.size);
        q.live=E.live.map(x=>({i:String(x.pos),layer:x.g,active:String(e.gateFor(E,x).size)}));
        const t=e.first(X);
        q.target=t.g;q.steps=t.steps;q.route=t.route;q.which=t.index;
        q.targetSaved=String(t.B.size);q.targetSlots=String(t.B.len);
        q.targetLive=t.B.live.map(x=>x.g);q.targetChoices=String(e.gate(t.B).bag.size);
        if(j===last&&details){
          const {H,joins,branched}=e.focus(X);
          q.paths=H.map(r=>({g:r.g,levels:r.B.live.map(x=>x.g),
            cut:e.gate(r.B).i?String(e.gate(r.B).i.pos):null,saved:String(r.B.size)}));
          q.joins=joins;q.branched=branched;
        }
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
    const e=engine(),A=e.read(c),base=describe(e,A,c,false),terms=[];
    for(let j=0;j<=n;j++){
      const digits=e.expand(A,c,j),v={n:j,count:digits};
      try{
        const B=e.reduce(A,j);
        v.value=safeRank(e,B,digits);
        if(j&&B?.length&&atom(B.at(-1))){
          const [[,,h,X]]=B.at(-1),t=e.first(X);
          v.steps=t.steps;v.route=t.route;v.h=t.g;v.group=X.D.length;v.next=t.index;
          v.slots=String(t.B.len);v.saved=String(t.B.size);v.live=t.B.live.map(x=>x.g);
        }else if(j&&base.last?.kind==="arm"&&!base.last.target){
          v.increment=String(8+3*(j-1));
        }
      }catch(err){if(!(err instanceof RangeError))throw err;}
      terms.push(v);
    }
    return {...base,terms};
  }
  function series(c,n=5){
    if(nat(n)>120)limit();
    const e=engine(),A=e.read(c);
    return Array.from({length:n+1},(_,i)=>e.expand(A,c,i));
  }
  // Read one standard construction path from the decoder. Never solve by search.
  function history(c){
    if(!c?.length)return {start:c===TOP?null:0,formula:c===TOP?"TOP":"0",batches:[],actions:[]};
    const batches=[],e=engine();
    e.read(c,batches);
    const start=Number(c[0])+Number(c.length>1),actions=[];
    const add=(n,k=1n)=>{
      if(!k)return;
      if(actions.length&&actions.at(-1).n===n)actions.at(-1).times=String(BigInt(actions.at(-1).times)+k);
      else actions.push({n,times:String(k)});
    };
    for(let j=0;j<batches.length;j++){
      const r=batches[j],b=batches[j+1];
      r.end=(b?b.at:c.length)-1;
      const need=r.end-r.at+1+Number(!!b);
      r.n=Math.max(1,Math.ceil((need-r.root)/r.span));
      r.trim=r.root+r.n*r.span-need;
      add(r.kind==="复制"?"↓":1,BigInt(r.desc));add(r.n);add(0,BigInt(r.trim));
    }
    const formula=start+actions.map(({n,times:m})=>n==="↓"?"↓"+m:BigInt(m)<=3n?("["+n+"]").repeat(+m):"["+n+"]^"+m).join("");
    return {start,formula,batches,actions};
  }
  function links(c){
    if(!c?.length)return [];
    const e=engine(),A=e.read(c),indices=new Map(),out=[];
    for(let j=0;j<A.length;j++)if(atom(A[j]))indices.set(A[j][0][3],j);
    for(let j=0;j<A.length;j++){
      const C=A[j];
      if(!C.length){out.push({j,kind:"root",bases:[]});continue;}
      if(atom(C)){
        const [[p,,h,X]]=C,b=X.prev;
        out.push({j,kind:"arm",p,h,width:X.D.length,bases:b?[indices.get(b)??"内"]:[]});
      }else{
        out.push({j,kind:"matrix",bases:C.map(r=>r[0]),powers:C.map(r=>rowText(e,r[1].at(-1)))});
      }
    }
    return out;
  }
  // The same candidates as focus(), in the same order. Include the actual
  // lower coordinates carried by the chosen record, even when they went dormant.
  function returns(c,coordinates=true){
    const e=engine(),A=e.read(c),C=A?.at(-1),rows=[];
    if(!C||!atom(C))return {rows,ordinary:!!C?.length};
    const X=C[0][3],todo=[];
    let joined=0,shown=0;
    for(let k=X.D.length-1;k>=0;k--)todo.push([X.D[k],k,false,[]]);
    while(todo.length){
      const [{g,B:E},origin,broad,trail]=todo.pop();
      e.pay(2+trail.length);
      if(rows.length+todo.length>=5000)limit();
      const {i,bag}=e.gate(E);
      if(g||!i){
        rows.push({origin,trail,g,cut:i?String(i.pos):null,size:String(E.size),
          levels:E.live.map(w=>w.g),born:X.D[origin].g});
        continue;
      }
      const wide=broad||i.pos===0n,D=wide?e.picked(E,i,bag):[bag.last];
      joined+=D.length;
      if(joined>32000)limit();
      for(let j=D.length-1;j>=0;j--){
        const v=D[j],s={at:String(i.pos),layer:i.g,source:String(v.B.size),g:v.g,
          until:String(v.until),last:j===0,kept:D.length,offered:String(bag.size)};
        if(coordinates&&i.g>1&&v.B.counts.slice(1,i.g).some(Boolean)){
          if(E.len>960n||v.B.len>960n||shown>=96)s.more=true;
          else{
            const fields=e.fields(E),positions=new Map(fields.map((x,l)=>[x,l]));
            const low=[];
            for(const [y,x] of e.fields(v.B).entries()){
              if(x.g>=i.g)continue;
              if(low.length>=12){s.more=true;break;}
              e.pay(2);
              const u=e.forward(v.f,x),actual=positions.get(u);
              if(actual===undefined)throw Error("低层实参的来源不在当前表。");
              low.push({from:actual,to:y,live:!!u.live,restored:!!x.live,grade:x.g});
            }
            shown+=low.length;s.low=low;
          }
        }
        todo.push([e.join(E,i,v),origin,wide,trail.concat(s)]);
      }
    }
    return {rows,joined,positive:rows.filter(t=>t.g>0).length,inputs:X.D.length};
  }
  const brief=(x,n=45)=>{const t=String(x);return t.length>n?t.slice(0,n-1)+"…":t;};
  const pack=a=>{
    const runs=[];
    for(let j=0;j<a.length;){
      let k=j+1;while(k<a.length&&a[k]===a[j])k++;
      runs.push(String(a[j])+(k-j>1?"×"+(k-j):""));j=k;
    }
    return runs.join(" ");
  };
  const range=(l,r)=>l===r?""+r:l+"–"+r;
  const lowText=v=>(v.low||[]).map(y=>(y.live?"":"~")+y.from+"→"+(y.restored?"":"~")+y.to).join(" ")+(v.more?" …":"");
  const levelText=x=>x.length?x.join("."):"∅";
  const esc=s=>String(s).replace(/[&<>"]/g,x=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[x]));
  function rebuild(c){
    return history(c).formula;
  }
  function edges(c){
    return links(c).map(v=>{
      if(v.kind==="root")return "()";
      if(v.kind==="arm")return "X"+v.h+(v.bases.length?"←"+v.bases[0]:"")+(v.width>1?"×"+v.width:"");
      return "("+v.bases.join(",")+")";
    }).join(" ");
  }
  function slots(c){
    return inspect(c).columns.map(t=>{
      if(t.kind==="root")return "()";
      if(t.kind==="matrix")return t.label;
      const l=t.live.map(q=>(q.i===t.cut?"*":"")+q.layer+":"+q.active).join(" ");
      return "X"+t.h+"("+l+")"+(t.width>1?"×"+t.width:"");
    }).join(" ");
  }
  function tailRules(c){
    const M=inspect(c,false),q=M.last;
    if(!q)return c===null?"第 n 项是 n":"0";
    if(q.kind==="root")return "删末列";
    if(q.kind==="matrix"){
      const r=q.parents.at(-1),s=q.stride,l=c.length-1;
      return "父 "+r+"  复制 "+range(r,l-1)+"  每份 "+s+" 列  "+q.label;
    }
    const p=returns(c),parts=[];
    for(const x of p.rows.slice(0,12)){
      const steps=x.trail.map(v=>"@"+v.at+"#"+v.source+(v.low?.length?"{"+lowText(v)+"}":""));
      steps.push(x.g?"H"+x.g:"止");
      parts.push((p.inputs>1?"路"+(x.origin+1)+" ":"")+steps.join("→"));
    }
    return parts.join("  ∥  ")+(p.rows.length>12?" …":"")+
      (p.positive?"  ⇒  "+(!q.h?"1 + ":"")+"n 份":"  ⇒  n 对");
  }
  function groupText(c){
    if(c.length<2)return "单列";
    return history(c).batches.map(s=>{
      const digits=pack(c.slice(s.at,s.end+1));
      return "("+digits+")"+s.kind+"["+s.n+"]";
    }).join(" ");
  }
  // Secondary formats retain the original digits. No hand-entered suffix is trusted.
  function secondary(c,fn){
    const head=label(c);
    if(!c?.length)return head;
    try{const t=fn(c);return t?head+" | "+t:head;}
    catch(err){if(err instanceof RangeError)return head;throw err;}
  }
  function representation(name,fn){
    const plain=c=>secondary(c,fn);
    const html=c=>{
      const line=plain(c),at=line.indexOf(" | ");
      return at<0?esc(line):'<span style="opacity:.64">'+esc(line.slice(0,at))+'</span>　'+
        '<span style="font-family:monospace">'+esc(line.slice(at+3))+'</span>';
    };
    return {name,plain,html,from_display:parse};
  }
  const views={"生成路径":representation("生成路径",rebuild),"复制分批":representation("复制分批",groupText),
    "基点与父号":representation("基点与父号",edges),"层与切口":representation("层与切口",slots),
    "末列返回":representation("末列返回",tailRules)};
  // The NER canvas and the HTML offline page share all diagrams.
  const ink={type:"text"},muted={type:"gray"},hot={type:"red"},
    sea={color:{r:24,g:154,b:139}},blue={color:{r:74,g:129,b:202}};
  const clamp=(x,a,b,d)=>Number.isFinite(x)?Math.min(b,Math.max(a,Math.round(x))):d;
  const units=s=>Array.from(String(s)).reduce((n,t)=>n+(t.codePointAt(0)>255?1:.61),0);
  function canvas(w,h){
    const elements=[],extra_text=[];
    function txt(s,x,y,color=ink,size=13,align="left"){
      extra_text.push({text:String(s),x,y,size,color,align});
    }
    function line(x1,y1,x2,y2,t=muted,z=1){
      elements.push({type:"line",x1,y1,x2,y2,stroke:true,stroke_color:t,width:z});
    }
    function dot(x,y,t=sea,r=3){
      elements.push({type:"circle",x,y,r,stroke:false,fill:true,fill_color:t});
    }
    return {txt,line,dot,done:()=>({width:w,height:h,elements,extra_text})};
  }
  function grid(title,caption,head,rows,faint=[]){
    const widths=head.map((q,i)=>Math.ceil(Math.max(58,units(q)*14+29,...rows.map(r=>units(r[i]??"")*13+30))));
    const W=Math.max(385,Math.ceil(units(title)*15+36),Math.ceil(units(caption)*12+36),widths.reduce((a,b)=>a+b,20)),H=102+rows.length*29;
    const p=canvas(W,H);
    p.txt(title,14,16,ink,15);
    p.txt(caption,14,39,muted,12);
    p.line(12,55,W-12,55,sea,1.6);
    let x=16;
    for(let i=0;i<head.length;i++){
      p.txt(head[i],x,74,muted,12);
      for(let j=0;j<rows.length;j++){
        const color=faint.includes(j)?muted:i===0?sea:i===1?blue:ink;
        p.txt(rows[j][i]??"",x,103+j*29,color,13);
      }
      x+=widths[i];
    }
    p.line(12,88,W-12,88);
    return p.done();
  }
  function columnGraph(c,d){
    const M=inspect(c),edges=links(c),all=M.columns,last=c.length-1;
    const u=all.slice(-64),first=u[0].j;
    const size=t=>t.kind==="arm"?t.live.length:(t.parents||Z).length;
    const lines=Math.max(1,...u.map(t=>Math.min(size(t),18)));
    const vals=u.map(t=>{
      const k=edges[t.j],v=k.bases.at(-1);
      return [String(t.j),brief(t.digit,9),t.kind==="arm"?"H"+t.h+(t.width>1?"×"+t.width:""):t.kind==="root"?"()":"行段",
        v===undefined?"·":String(v),t.kind==="arm"?brief(t.saved,9):t.kind==="matrix"?"×"+t.stride:"·"];
    });
    const dx=Math.ceil(Math.max(57,...vals.flat().map(s=>units(s)*13+17),...u.map(t=>t.kind==="arm"&&d.active?Math.max(0,...t.live.map(x=>units(brief(x.active,9))*13+15)):0)));
    const W=Math.max(524,108+dx*u.length),off=54,mid=off+lines*23+5,H=mid+204;
    const p=canvas(W,H),ax=90,X=j=>ax+(j-first+.5)*dx;
    const tip=d.active?"每格为可用记录数":"每格为位置层号";
    p.txt("列结构",13,15,ink,15);
    p.txt((first?"末 64 列  ":"")+tip+"，红色标最右切口或末父。弧线指向前一份或末父。",13,36,muted,12);
    p.line(11,mid,W-10,mid,sea,1.5);
    p.line(ax-2,off,ax-2,mid+129);
    p.txt(d.active?"记录 / 父":"层 / 父",12,mid-15,muted,12);
    ["列号","计数","种类","前份 / 父","记录 / 跨"].forEach((v,i)=>p.txt(v,12,mid+16+i*24,muted,12));
    for(let ix=0;ix<u.length;ix++){
      const t=u[ix],x=X(t.j),link=edges[t.j],n=size(t);
      for(let i=0;i<5;i++)p.txt(vals[ix][i],x,mid+16+24*i,
        i===1?(t.j===last?hot:ink):i===3?sea:i===2?blue:muted,i===1?15:12,"center");
      for(let k=0;k<Math.min(18,n);k++){
        const a=n>18&&k===17?n-1:k,v=t.live?.[a];
        const active=v?t.cut===v.i:t.j===last&&a===n-1;
        const s=n>18&&k===16?"…":v?(d.active?brief(v.active,9):v.layer):t.parents[a];
        p.txt(s,x,mid-15-k*23,active?hot:ink,13,"center");
      }
      const b=link.bases.at(-1),y=mid+139;
      if(typeof b!=="number"||b<first||b>=t.j)continue;
      const left=X(b),L=y+11+Math.min(28,5*(t.j-b-1)),co=link.kind==="arm"?sea:blue;
      p.dot(x,y,co,2.5);
      p.line(x,y,x-10,L,co,1.5);p.line(x-10,L,left+10,L,co,1.5);p.line(left+10,L,left,y,co,1.5);
      p.line(left,y,left+1,y+7,co,1.5);p.line(left,y,left+6,y+3,co,1.5);
    }
    p.txt("绿色  前一份      蓝色  普通行的末父      行号从下向上读",13,H-11,muted,12);
    return p.done();
  }
  function returnGraph(c){
    const M=inspect(c,false),q=M.last;
    if(q.kind==="root")return grid("末列是空根","任意指标都删除最后一列。",["原词","结果"],[[brief(label(c),46),brief(label(c.slice(0,-1)),46)]]);
    if(q.kind==="matrix"){
      const b=q.parents.at(-1),l=c.length-1;
      return grid("普通行的复制块","末父 "+b+"，旧块 "+range(b,l-1)+"，每份 "+(l-b)+" 列。右侧末列控制新块的第一列。",["列号","计数","各段父号","段长的 ω 指数","位置"],
        M.columns.slice(Math.max(b,l-31)).map(t=>[t.j,brief(t.digit,13),brief(t.parents?.join(" ")??t.label,23),
          brief(t.exponents?.join("  /  ")??"·",32),t.j===l?"控制列":t.j===b?"块首":"随块平移"]));
    }
    const v=returns(c),rows=[];
    for(const [k,s] of v.rows.entries()){
      const name=String(s.origin+1)+"·"+(k+1),target=s.g?"H"+s.g:"止";
      if(!s.trail.length)rows.push([name,"H"+s.born,"·","·","·","·",target+"  "+brief(levelText(s.levels),22)]);
      for(const [j,t] of s.trail.entries()){
        rows.push([name,j+1,t.at+" / "+t.layer,brief(t.offered,8)+" → "+t.kept,brief(t.source,10),
          brief(lowText(t)||"·",25),j===s.trail.length-1?target+"  "+brief(levelText(s.levels),22):"H0"]);
        if(rows.length>=40)break;
      }
      if(rows.length>=40)break;
    }
    return grid("末列返回    "+v.inputs+" 路输入  →  "+v.positive+" 路到正高度",
      "路号为输入·分支。来源写保存时的记录总数，~ 表示负位置。"+(rows.length>=40?"显示前 40 行。":""),
      ["路号","步","切口 / 层","备选 → 留","来源","低层实参回传","结果  正位置层"],rows);
  }
  function buildGraph(c){
    const h=history(c);
    if(!h.batches.length)return grid("直接从外部极限取项","第 "+h.start+" 项就是当前单列。",["起点","指标","计数"],[["TOP","["+h.start+"]",h.start]]);
    const rows=h.batches.slice(-48).map(v=>[range(v.at,v.end),brief(pack(c.slice(v.at,v.end+1)),20),
      brief(v.from,9)+" → "+brief(v.to,9),v.kind,"["+v.n+"]",v.root?"1 + n":v.span+" × n",
      v.trim?"删 "+v.trim:"·"]);
    return grid("生成路径    "+brief(h.formula,40),
      "从 "+h.start+" 起。↓k 把末位同宽降 k 次。到达表中右值再取指标。"+(h.batches.length>48?"仅显示末 48 批。":""),
      ["留下的列","计数 × 重数","末位降至","操作","指标","新列数","删尾"],rows);
  }
  function seriesGraph(c,n){
    const z=trace(c,n),rows=[],end=c?c.length-1:0;
    for(const t of z.terms.slice(1)){
      const tail=pack(t.count.slice(end));
      rows.push(["["+t.n+"]",brief(tail||"∅",25),t.group||"·",brief(t.route?.join("→")||"·",18),
        t.h?"H"+t.h:t.group?"配对":"·",brief(t.value||"·",37)]);
    }
    return grid("基本列的新增部分","公共前缀 "+Math.max(0,end)+" 列已省略。切口和高度取自新末列的首条成功路径。",["指标","计数 × 重数","路数","切口","高度","已知定标"],rows);
  }
  function diagram(c,data={}){
    const mode=clamp(data.mode,0,3,0),n=clamp(data.terms,1,20,5);
    try{
      if(c===TOP)return mode===3?seriesGraph(c,n):grid("外部极限","第 n 项从单列 n 出发。进入任一项即可查看内部结构。",["指标","计数","定标"],[2,3,4,5,6,7].map(k=>["["+k+"]",k,inspect([k],false).value]));
      if(!c.length)return grid("空词","没有后续项。",["计数"],[["0"]]);
      return mode===1?returnGraph(c):mode===2?buildGraph(c):mode===3?seriesGraph(c,n):columnGraph(c,data);
    }catch(err){
      if(!(err instanceof RangeError))throw err;
      return grid("图形达到交互预算","可以减小指标，或用生成路径查看较早的一批。",["输入"],[[brief(label(c),44)]]);
    }
  }
  const notation={
    id:"fold-p4-20261215",name:"回传矩阵 Fold-P4",simple_name:"Fold-P4",
    description:[
      "Fold-P4 零高度记录只在原切口之前有效，多路共用前一份。纯计数。0 是空词，TOP 是外部极限。取 [0] 删尾，非零极限的正项按前缀嵌套。",
      "输入 4[4][5]、6[5][5][5][5]，也可输入 E0、Z0、PW、G0、BHO、BO、BM3、λ、EL、T3、T、ET、G、U3 或 Z3。",
      "T = 2 是 TBMS 极限。G = 3 是前一版 Fold-BM 极限。U(j) 枚举行高不动点，U(1)=T。Z3、Z4 等按纸面定标，尚未形式化。",
      "Xh{首路层号;记录数} 后的乘号表示分支数。普通列括号内是从 0 起算的父号，其右上字段为段长的 ω 指数。图中参数列显示层，普通列显示父号。",
      "6[3] 和 6[8] 分别给出 Π²₁-CA₀ 的非严格下界和上界。可输入 E(6+1) 等查看高不动点的下一个 ε 数。",
      "可输入 J、Z、A、MIX、REP 或 REP[2]^11。等价表示保留原计数。层与切口用 * 标最右可用位置，冒号后是可用记录数。",
      "末列返回中 @ 是切口号，# 是保存时的记录总数，~ 表示负位置。生成路径中 ↓k 表示同宽降 k 次。图形设置中可切换 0 至 3。",
      "数值计算采用共享记录。遇到很长的内部展开会报告交互预算限制。"
    ],
    display:{name:"计数",plain:label,html:label,latex:c=>c===TOP?"\\mathrm{Limit\\ of\\ Fold\\text{-}P4}":label(c),from_display:parse},
    display_equiv:{...views,"定标":{name:"定标",plain:calibrate,html:calibrate,from_display:parse},
      "父与参数":{name:"父与参数",plain:shape,html:shape,from_display:parse}},
    compare,is_limit:c=>c===TOP||!!(c.length&&c.at(-1)>1),FS,FS_short:FS,FS_alter:FS,
    draw_diagram:{default_data:{mode:0,active:false,terms:5},settings:[
      {type:"number",name:"视图   0 列结构   1 末列返回或复制   2 生成路径   3 基本列",field_name:"mode",min:0,max:3},
      {type:"boolean",name:"列结构中把各层号换成可用记录数",field_name:"active"},
      {type:"number",name:"基本列显示至第几项",field_name:"terms",min:1,max:20}],draw_diagram:diagram},
    init:()=>["TOP","7","6","REP","MIX","5","J","A","Z","4","4[5]","4[4]","4[3]","4[2]","3","3[5]","U2","ET","T",
      "T[3]","T4","T[2]","T3","T[1]","BWWW","BWW2","BWW","BW2","EL","λ","BM4","BM3","BO","BHO","G0","PW","Z0","E0","ω","1","0"].map(parse),
    fold:{parse,history,links,returns,diagram,inspect,shape,calibrate,series,trace,tb,ones,previous,p3:c=>oldAnchor(c,3),decode:c=>engine().read(c),
      counts:A=>engine().counts(A),step:(A,n)=>engine().reduce(A,n)}
  };
  if(typeof register_notation==="function")register_notation(notation);
  if(typeof module!=="undefined"&&module.exports)module.exports=notation;
})();
