'use strict';
const fs=require('node:fs'), path=require('node:path'), vm=require('node:vm'), assert=require('node:assert/strict');
const base=path.resolve(__dirname,'..');
const sample=require('./rows.json');
const tbcli=require('../tmp/refs/TBMS-1Y-Lean/tbms-y/btbm-cli.cjs').main;
const uploadBase='https://github.com/';
const column=uploadBase+'hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/';
const ilean=uploadBase+'zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/';
function notation(src){
  let value;
  vm.runInNewContext(fs.readFileSync(path.join(base,'../..',src),'utf8'),{register_notation:x=>value=x});
  return value;
}
const mn=notation('external/e0MN/e0MN-fast-counting.ne-rewritten.js');
const a2=['ARD','ARD2'].map(k=>notation('notations/'+k+'/'+k+'.ne-rewritten.js'));
let checks=0;
for(const v of Object.values(sample)){
  let g=mn.debug.parseExpr('()(1:ω)');
  let pair=a2.map(()=> '[][][(0,1,1)]');
  for (const [i,exp] of v.history){
    g=mn.FS(g,i);
    assert.equal(mn.debug.exprToPlain(g),exp);
    pair=pair.map((value,k)=>a2[k].FS(value,i));
    assert.equal(pair[0],pair[1]);
    checks++;
  }
  assert.equal(mn.debug.countText(g),v.counts);
  for(let k=0;k<2;k++){
    assert.equal(pair[k],v.ard);
    assert.equal(a2[k].display_equiv['计数序列'].plain(v.ard),'1,'+v.counts);
  }
}
const fields={
  name:'序数',y:'Y 序列',bt:'BTBMS',i:'iBLP',s:'SRD',tb:'TBMS',w:'弱岩浆 ω-Y',ar:'ARD',ar2:'ARD2',mn:'e0MN',bl:'BLBMS v2',fo:'Fold-BM',pt:'PTO',note:'依据与限制'
};
const labels={...fields};
const main=[],ex=[];
const D='()(1^(2,1))', X=D+'(1,1)(3^(4,1))',A='1,3,4,2,5,8,10', M=A+',4,9,14,17',u=A+',4,9,14,16',H=D+'(1,1,1)';
const q=n=>'022200'+'1'.repeat(n);
const q11=q(11),D4=q(8)+'2'+'1'.repeat(7),d='030120000'+'1'.repeat(11);
const V=m=>'()('+Array(m).fill('1^(2,2)').concat('1^(2)').join(',')+')';
const G='> 02\n< 030111[2][10]',G5='> 02\n≤ 030111[2]',S0='> '+q11+'\n< '+D4;
const hi='> '+d+'20030\n< 0302',bhi='> 030112000111111111120001\n< 0302',L='极限';
const sources={
 ib:['两极限的 iBLP 界（Lean）','../blbms/lean/Interval/Bounds.lean'],
 bc:['BTBMS 嵌入（Lean）','../blbms/lean/Compare/Strict.lean'],
 eps:['ε 数迭代与具体端点','../blbms/interval.zh-CN.md'],
 a:['Y、TBMS、BTBMS 互译',uploadBase+'Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y'],
 b:['SRPD 与 TBMS 逐点比较',column+'research/srpd-tbms/continuation/README.zh-CN.md'],
 c:['SRPD 的公共初段',column+'notations/SRPD/correspondence.zh-CN.md'],
 d:['iBLP 的 01 与 02',ilean+'YNext/OneYExact.lean'],
 e:['iBLP 与 Y 的整数点',ilean+'JointNext/Integer.lean'],
 f:['Fold-BM 的位置',column+'research/zw-design/06-fold/Fold-BM/BTBMS.md'],
 g:['弱岩浆 ω-Y 与 3211',uploadBase+'cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md'],
 h:['BLBMS 的切口',column+'research/blbms/btbms-cut.zh-CN.md'],
 i:['BLBMS 的全域上界（Lean）','../blbms/lean/Bound/Placement.lean'],
 j:['三阶校准',ilean+'ZThree/Equality.lean'],
 k:['ARD 嵌入 ARD2',column+'proofs/paper/ard-le-ard2-13.zh-CN.md'],
 l:['e0MN 的三个覆盖界',column+'research/order-comparisons/README.zh-CN.md'],
 m:['BTBMS 的有条件上界',uploadBase+'cw-ggg/BTBMS-KP-Upper-Bound/blob/c514b99776dbfcf88fad915546e3c97d6f75bcf8/README.md'],
 n:['首个整数点',ilean.replace(/lean\/$/,'y-next/01.md')],
 p:['六题的推导与证明状态','README.zh-CN.md'],
 r:['低段的五个 iBLP 等式','papers/iblp/fixed-joins.md'],
 t:['0221 的精确位置','papers/iblp/0221-upper.md'],
 v:['末位 8 的反向比较','papers/y_btbms/eight-lower.zh.md'],
 s:['SRD(1,2,4,8,4,2) 的 Y 上界','papers/srd/lower-E-to-A.md'],
 z:['SRD 极限的 iBLP 上界','papers/iblp/own.md'],
 x:['末位 17 的位置','papers/y_btbms/first-equal.zh.md'],
 y:['Y 与 BTBMS 的局部互译','papers/y_btbms/lower.zh.md'],
 aa:['行标与不动点','papers/y_btbms/extended.zh.md'],
 ab:['附高后缀','papers/y_btbms/marked.zh.md'],
 ac:['Y(1,3,4,3) 的上界','papers/y_btbms/owner.zh.md'],
 ad:['BTBMS 反查 Y 的下界','papers/iblp/leaf.md'],
 ae:['整数点与 lim(Y)','papers/y_btbms/integers.zh.md'],
 af:['高段共同下界','papers/ard/star_closure.md'],
 ag:['ARD 与 ARD2 的界','papers/ard/ARD-two.md'],
 ah:['单名下界','papers/ard/G-mixed.md'],
 ai:['弱岩浆 ω-Y 的地址','papers/ard/IBLP.md'],
 aj:['KP 的上界','papers/iblp/kp-strict.md'],
 ak:['e0MN 的上界','papers/iblp/e0mn.md'],
 al:['Y(1,3,5) 至 Y(1,3,8)','papers/iblp/narrow.md'],
 am:['SRD 极限的对应理论','papers/iblp/weak-bridge.md'],
 an:['SRD 基本项的下界','papers/srd/two.md'],
 ao:['Y 和 BTBMS 的两层比较','papers/y_btbms/upper.zh.md'],
 ap:['SRD 与 BTBMS 的单向界','papers/y_btbms/strict.zh.md'],
 aq:['02200 的上界','papers/iblp/02200.md'],
 ar:['0220 的上界','papers/iblp/0220.md'],
 at:['SRD 不动点下界','papers/srd/diagonal.md'],
 au:['Y(1,3,9) 的上界','papers/iblp/chain-0222.md'],
 av:['末位 9 等号的单秩判据','papers/srd/cover.md']
};
function push(name,fields,src,note='',group='主链',order='<'){
  for(const s of src.split(' '))assert(sources[s]);
  main.push({name,...fields,src:src.split(' '),note,group,order});
}
function tr(word,type='1-y'){
  let {tbms,y,btbms}=JSON.parse(tbcli([type,word]));
  let back=JSON.parse(tbcli(['btbms',btbms]));
  assert.equal(back.y,y);
  assert.equal(back.tbms,tbms);
  return {tb:tbms==='Limit'?L:tbms,bt:btbms.replace(/^\(0\)/,'()'),y};
}
function low(name,word,key,extra={},note='',src='a b c'){
  const vals=key?sample[key]:null;
  const t=tr(word);
  push(name,{...t,...(vals?{s:vals.counts,mn:vals.counts,ar:'1,'+vals.counts,ar2:'1,'+vals.counts,low:key}:{}),...extra},src,note);
}
low('lim(BMS)','1,3',null,{i:'01',w:'1,3'},'B(ω)。两种 Y 在此点相等。','a n');
low('Y(1,3,4)','1,3,4',null,{},'此 BTBMS 式也出现在 BLBMS 列，两个系统对该串的赋值不同。','a');
low('B(ω+1)','1,3,4,2,5,7,11',null,{i:'≥ 02200'},'iBLP 给出下界。','a aq');
const U='1,3,4,2,5,8';
low('B(ω²)',U,'beta',{},'SRD、e0MN、ARD、ARD2 四列显示计数。');
low('B(ω²)^ω',U+',3','beta^w');
low('ε⁺(B(ω²))',U+',4','eps');
low('TBMS 平行叶极限',U+',6','sib',{},'即 B(ω²) 的式子后接 (2)。');
low('B(ω²+1)',U+',7,11','plus1',{i:'≥ 0220'},'iBLP 给出下界。','a b c ar');
low('B(ω²+2)',U+',7,11,19','plus2');
low('B(ω²+3)',U+',7,11,19,35','plus3');
low('B(ω²+ω+1)',U+',7,12,16,24','plusw1');
low('B(ω²×2)',U+',7,12,17','twice',{},'同一列里的两个 ω² 行段。');
low('B(ω³)',U+',8','cube');
const bound44=sample.d44.counts;
low('lim(TBMS)',A,null,{i:'0221',fo:'1,4',s:'≤ '+bound44,mn:'≤ '+bound44,ar:'≤ 1,'+bound44,ar2:'≤ 1,'+bound44},'0221 的等号为新纸面推导。SRD 列只给出上界。','a b c f t');
push('lim(TBMS)+1',{y:A+',1',bt:D+'()',i:q(15)},'r y','两边分别追加一个末尾 1 和一列空列。');
push('lim(TBMS)×ω',{y:A+',2',bt:D+'(1)',i:q(14)},'r y');
push('lim(TBMS)^ω',{y:A+',3',bt:D+'(1)(3^(4,3))(3)',i:'> '+q(14)+'\n< '+q(13)},'y r');
push('ε⁺(lim(TBMS))',{y:A+',4',bt:D+'(1,1)',i:q(13)},'r y');
for(const [ys,bs] of [['4,8','(3,3,3)'],['4,9','(3^(4))'],['4,9,14','(3^(4)(4))'],['4,9,14,15,18,21,23','(3^(4)(5^(6,5)))']]){
  push('Y('+A+','+ys+')',{y:A+','+ys,bt:D+'(1,1)'+bs,i:'> '+q(13)+'\n< '+q(12)},'y aa r');
}
push('B₁(1)',{y:u,bt:X,fo:'1,5',i:'> '+q(13)+'\n< '+q(12)},'aa f r','B 的第二个不动点。');
push('lim(Fold-BM)',{y:u+',5',bt:X+'(3)',fo:L,i:q(12)},'ab f r','B₁(ω)。三个等式合并后的定位。');
push('B₁(ω^ω)',{y:u+',5,6',bt:X+'(3)(5)',i:'> '+q(12)+'\n< '+q11},'ab f r','B₂(0) 是 B₁ 的首个不动点。');
push('Y('+M+')',{y:M,bt:D+'(1,1)(3^(4,3))',i:'> '+q(12)+'\n< '+D4},'x r z','Y 的第 0 项取在末位 9 上。');
push('Y('+M+',8)',{y:M+',8',bt:H,i:'> '+q(12)+'\n< '+D4,s:'≤ '+sample.E1.counts},'v an r z','新纸面等号。基本列有一位偏移。');
const commonLow=k=>({s:sample[k].counts,ar:'1,'+sample[k].counts,ar2:'1,'+sample[k].counts,mn:sample[k].counts,low:k});
push('SRD(1,2,4,8,4,2)[1]',{...commonLow('E1'),bt:'≥ '+H,y:'≥ '+M+',8\n< '+M+',9',i:S0},'an at c r','可能等于上一行的 Y 序列。','主链','≤');
push('SRD(1,2,4,8,4,2)',{...commonLow('E'),bt:'> '+H+'\n< '+D+'(2)',y:'> '+M+',8\n≤ '+M+',9',i:S0},'s an c z ap','与下一行的等号未定。');
push('Y('+M+',9)',{y:M+',9',s:'≥ 1,2,4,8,4,2\n< 极限',bt:'> '+H+'\n< '+D+'(2)',i:S0},'s ap z av','与上一行的等号已化为逐项的跨段秩上界问题。','主链','≤');
push('lim(SRD)',{y:M+',10',s:L,bt:'> '+H+'\n≤ '+D+'(2)',ar:'1,1,3',ar2:'1,1,3',mn:'()(1:ω)',pt:'WeakTR⁻',i:'> '+q11+'\n≤ '+D4},'c p am ap z at r','弱递归理论取指定 WO 谱。iBLP 的右端尚未排除等号。');
push('Y(1,3,4,3)',{y:'1,3,4,3',bt:'> '+H+'\n≤ ()(1^(2,1),1)(2^(3))',i:'> '+q11+'\n< 022213200002000000000'},'ac al r v','第 4 题的精确 BTBMS 式待定。');
push('Y(1,3,5)',{y:'1,3,5',bt:'> '+H+'\n≤ ()(1^(2,1),1)(2^(3,1),1)',i:'> '+q11+'\n≤ 022213200002000000000'},'ao al v r');
push('Y(1,3,7)',{y:'1,3,7',bt:'> '+H+'\n≤ ()(1^(2,1),1,1)',i:'> '+q11+'\n≤ 0222142000002000000000000'},'ao al v r');
push('Y(1,3,8)',{y:'1,3,8',bt:'> '+H+'\n≤ ()(1^(2,1),1^(2))',i:'> '+q11+'\n< 0222'},'ao au v r');
const z9='1,3,8,9,2,5,13,21,23';
push('Y('+z9+')',{y:z9,bt:'> '+H+'\n≤ ()(1^(2,1),1^(2,1),1)',i:'> '+q11+'\n< 0222'},'ad au v r','由 Y(1,3,9) ≤ R(0222) 得 iBLP 界。');
push('BTBMS ()(1^(2,2))',{y:'> '+z9+'\n< 1,4',bt:'()(1^(2,2))',i:'> '+q11+'\n< 022'},'ad ae r','与 Y(1,3,9) 的大小未定。');
for(const m of [1,2,3,4]){
  push('Y(1,'+(m+3)+')',{y:'1,'+(m+3),bt:V(m),i:'02'+(m+1)},'e ae',m===1?'每个整数点的第二列都以 1^(2) 结束。':'');
}
push('lim(Y)',{y:L,bt:'()(1^(2,2)(2))',i:'02',w:'1,4',ar:'< 1,2',ar2:'< 1,3'},'ae d ah k','BTBMS 等号为新纸面推导，另外两列有上游 Lean 定理。');
push('PTO(G₁)',{pt:'G₁',i:G,ar:'< 1,2',ar2:'< 1,3',w:'> 1,4\n< 1,5'},'ah k ag','一维薄 Gap 理论。');
push('ARD(1,2)',{ar:'1,2',ar2:'< 1,3',i:G,w:'> 1,4\n< 1,5'},'ah k ag','父表为 [][(0,0,0)]。');
push('lim(ARD)',{ar:L,ar2:'≤ 1,3',i:G,w:'> 1,4\n< 1,5',mn:'≤ 1,3,14,1,6,54'},'k ag l','ARD2 上界的父表是 [][(0,0,1)]。');
push('ARD2(1,3)',{ar2:'1,3',i:G,w:'> 1,4\n< 1,5'},'k ag','可能与上一行相等。','主链','≤');
push('lim(ARD2)',{ar2:L,w:'> 1,4\n< 1,5',i:G,mn:'≤ 1,3,14,1,6,185'},'ag l');
push('弱岩浆 ω-Y(1,5)',{w:'1,5',i:G5},'ag ai','与 030111[2] 的等号未定。');
push('lim(ω-Y)',{w:L,bt:'()(1^(2,2)(3))',i:'030111',mn:'≤ 1,3,14,2 †'},'g ai l','按无提取 weak magma。† 用到 column 文稿列出的有限山脉引理。');
push('从 030111 反复取下一个 ε 数的极限',{i:'030112000111111111120001',bt:'> ()(1^(2,2)(3))\n≤ ()(1^(2,2)(3))(1,1)(3)'},'ib eps ai g','BTBMS 上界可能取等。下界用到了弱 ω-Y 的纸面反向界。');
const big=(n,f,src,nt='')=>push(n,f,src,nt,'A');
big('iBLP 03011',{i:'03011',mn:'< ()(1:ω^ω)(2:ω^ω+ω)[24]'},'af');
big('iBLP '+d+'2002',{i:d+'2002',mn:'< ()(1:ω^ω)(2:ω^ω+ω)[24]'},'af');
big('iBLP '+d+'200300',{i:d+'200300',mn:'< ()(1:ω^ω)(2:ω^ω+ω)[24]'},'af');
big('iBLP '+d+'20030',{i:d+'20030',mn:'< ()(1:ω^ω)(2:ω^ω+ω)[24]'},'af','A 链当前共同的 iBLP 严格下界。');
big('e0MN ()(1:ω^ω)(2:ω^ω+ω)[24]',{mn:'()(1:ω^ω)(2:ω^ω+ω)[24]',i:hi},'af ak','取一次下标 24。');
big('lim(e0MN)',{mn:L,i:hi},'ak af','严格小于下一行。');
big('PTO(KP+ω₁)',{pt:'KPω + ∃ω₁',i:hi},'aj ak af','含无穷与全公式集合归纳。');
push('lim(BTBMS)',{bt:L,bl:'()(1^(2))(2)',i:bhi},'ib bc h','iBLP 两界均经 Lean 验证。BLBMS 列的等号见切口论文。','B');
push('lim(BLBMS)',{bl:L,i:bhi},'ib bc i','Lean 已验证整个 BLBMS v2 的严格上下界。','B');
push('PTO(Π²₁-CA₀)',{pt:'Π²₁-CA₀',i:'0302'},'j aj i','高于 A、B 两条链。','合流');
push('PTO(Π²₂-CA₀)',{pt:'Π²₂-CA₀',i:'0303'},'j','','合流');
push('PTO(Z₃)',{pt:'Z₃',i:'030'},'j','','合流');
// Fill the transitive BTBMS bounds on the open interval between the two limits.
const lower=main.find(r=>r.name==='lim(Y)');
const upper=main.find(r=>r.name==='lim(ω-Y)');
for (const r of main.slice(main.indexOf(lower)+1,main.indexOf(upper))) {
  r.bt='> '+lower.bt+'\n< '+upper.bt;
  r.src.push('ae','g');
}
const gloss=[
 ['比较方向','按严格初段序型从小到大排列。行名前有 ≤ 表示上一行可能与本行相等。'],
 ['高段分支','从 030111 开始反复取下一个 ε 数。主链在这些项的上确界处分开。A、B 各自递增，跨链不按行号判断大小。两条链都严格低于 0302。'],
 ['同一行','直接写表达式表示等号。带 <、≤、>、≥ 时，把本行序数放在左边读。两条界同时成立。空白表示本表未给出换算。'],
 ['极限','各记号标准有限项的序型，不计外顶。极限所在行可以和另一列的有限项相等。'],
 ['证据','BTBMS 和 BLBMS 的 iBLP 两界均有 Lean 证明。切口等号及其他纸面推导见配套的 Markdown 表。原版程序用于核对有限路径。'],
 ['Y 序列与 SRD','Y 用带提升的 1-Y。弱岩浆 ω-Y 取无提取版。SRD 用隐根 SRPD。计数显示按原生列分隔，10 是一个数。'],
 ['低段计数','SRD、ARD、ARD2 和 e0MN 的逗号数字是计数显示。通过给有限行图前置一空列，ARD、ARD2 各多一个首 1。'],
 ['iBLP','从原版 initial 开始逐个取项。多位下标用方括号，030111[2][10] 末尾的 10 是一次操作。所有前导零均保留。'],
 ['TBMS 和 BTBMS','父列按一基打印，() 等于 (0)。指数中的子图可含多列。BLBMS v2 也按列标显示。'],
 ['B、B₁、B₂','B(h) 是行高 h 的普通恒父列的秩。B₁ 枚举 B 的不动点，B₂ 枚举 B₁ 的不动点，均从 0 起。ε⁺(γ) 是严格超过 γ 的第一个 ε 数。'],
 ['SRD 与 Y','SRD(1,2,4,8,4,2) 是否等于 Y(1,3,4,2,5,8,10,4,9,14,17,9) 仍未确定。'],
 ['iBLP 的两个中间点','B₂(0) = iBLP '+q11+' < SRD(1,2,4,8,4,2)[1]。Y(1,3,9) ≤ iBLP 0222。这两个点与相邻部分序数的先后尚未排定。'],
 ['高段下界','普通 e0MN 的 ()(1:ω^ω)(2:ω^ω+ω)[24] 严格介于 iBLP '+d+'20030 与 lim(e0MN) 之间。'],
 ['无穷与不可数序数','KP+ω₁ 指含无穷及全公式集合归纳的 KPω 加上存在 ω₁。'],
 ['理论','PTO 取指定程序呈示的可证良序谱上确界。Π²₁ 与 Π²₂ 的上标均为 2。'],
 ['整数点','每个 m ≥ 1，Y(1,m+3) = iBLP 02[m+1]。普通 BTBMS 第二列将 m 个 1^(2,2) 与末尾一个 1^(2) 用逗号连接。']
];
for(const r of main){
  if(r.low)ex.push([r.name,r.s,sample[r.low].srpd,sample[r.low].mn,sample[r.low].ard]);
  for (const k of r.src)assert(sources[k][1].startsWith('https://')||fs.existsSync(path.join(base,sources[k][1])));
}
ex.push(['lim(SRD)','极限','[0]','()(1:ω)','[][][(0,1,1)]']);
function lead(r){
  return r.order==='≤'?'≤ ':'';
}
function focus(r){return /^(从 030111|lim\(|SRD\(|BTBMS |Y\(1,3,4,3\)|Y\(1,3,4,2,5,8,10,4,9,14,17|Y\(1,4\)|PTO\()/.test(r.name);}
module.exports={focus,base,labels,main,gloss,ex,sources,checks,lead};
