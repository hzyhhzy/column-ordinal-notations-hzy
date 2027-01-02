'use strict';
const {focus,main,base,gloss,labels,ex,sources,checks,lead}=require('./ordinal-data.cjs');
const fs=require('node:fs'),path=require('node:path');
const keys=Object.keys(labels);
const hd=(v='')=>v.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/\n/g,'<br>');
const link=(k,v=false)=>{
  const [label,url]=sources[k];
  return v?'<a href="'+url+'">'+hd(label)+'</a>':'['+label+']('+url+')';
};
function name(r) {
  return (r.group==='主链'?'':r.group+'　')+lead(r)+r.name;
}
function token(v,k) {
  if(!v)return ' ';
  if(k==='name')return '**`'+v+'`**';
  if(k==='note'||v==='极限')return v;
  return v.split('\n').map(t=>'`'+t+'`').join('<br>');
}
const zone=['主链','A','B','合流'];
const parts=['主链，从 lim(BMS) 到 ε 数迭代的极限','A 链，从 03011 到 PTO(KP+ω₁)','B 链，从 lim(BTBMS) 到 lim(BLBMS)','高于两条链的已知序数'];
const sub=[
 [0,13,['name','y','tb','bt','s','i','w']],
 [13,31,['name','y','bt','i','s','fo','pt']],
 [31,42,['name','y','bt','i','w']],
 [42,50,['name','ar','ar2','w','bt','i','mn','pt']],
 [50,57,['name','i','mn','pt']],
 [57,59,['name','bt','bl','i']],
 [59,62,['name','i','pt']]
];
const titles=['普通 TBMS 极限以下','从 lim(TBMS) 到 lim(SRD)','从 Y(1,3,4,3) 到 lim(Y)','从 lim(Y) 以上到 ε 数迭代的极限',...parts.slice(1)];
const pp=['# 序数记号对照表','[证明索引](README.zh-CN.md) · [可筛选的 HTML](ORDINALS.html)（下载后打开） · [Excel](ORDINALS.xlsx)',
'纵轴按已知大小递增，横轴每列一种记号。原式表示相等。遇见 `<`、`≤`、`>`、`≥`，把本行序数放在左侧读。空白表示未给出换算。行名前的 `≤` 表示上一行可能与本行相等。iBLP 从原版 initial 逐位取项，方括号内的多位下标算一步。',
'**ε 数迭代的极限以上分成两条各自递增的链。不同链之间的先后未定。** BTBMS 与 BLBMS 的 iBLP 上下界都已通过 Lean 检查。其他各项的依据见证明索引。'];
function tbl(a,b){return ['| '+a.join(' | ')+' |','|'+a.map(()=>'---').join('|')+'|',...b.map(r=>'| '+r.join(' | ')+' |')].join('\n')}
sub.forEach(([l,h,ks],j)=>{
  pp.push('## '+titles[j]);
  const rows=main.slice(l,h);
  pp.push(tbl([...ks.map(k=>labels[k]),'证明'],rows.map(r=>[...ks.map(k=>token(k==='name'?name(r):r[k],k)),r.src.map(k=>link(k)).join('、')])));
  if(j===1)pp.push('B₂(0) = iBLP `02220011111111111` < SRD(1,2,4,8,4,2)[1]，与 Y(1,3,4,2,5,8,10,4,9,14,17,8) 的相对位置此处不作假定。lim(SRD) 还对应 ARD、ARD2 的 `1,1,3` 和普通 e0MN 的 `()(1:ω)`。');
  if(j===2)pp.push('Y(1,3,9) ≤ iBLP `0222`。当前没有判定它与 BTBMS `()(1^(2,2))` 的相对位置。');
  if(j===3)pp.push('† 弱岩浆 ω-Y 到普通 e0MN 的界保留原稿所列有限山脉引理。末行以 `030111` 为起点。BTBMS 列的严格下界用到弱 ω-Y 的纸面反向界，上界和 iBLP 等式见 [Lean 证明](../blbms/lean/Interval/Bounds.lean)。');
  if(j===5)pp.push('两条链都在 `0302` 下方。[Lean 证明](../blbms/lean/README.md) 给出整个 BTBMS 到 BLBMS 真初段的嵌入及两者的 iBLP 上下界。BLBMS 列中切口的精确等号见[切口论文](../blbms/btbms-cut.zh-CN.md)。');
});
const eh=['序数','SRD 计数','SRD 父表','普通 e0MN','ARD 与 ARD2 的共同父表'];
pp.push('## 低段原式','这些行的 e0MN 计数与 SRD 相同。除去极限行，对应的 ARD 和 ARD2 计数在最前面多一个 1。四套程序重放 '+checks+' 个步骤，见[标准路径](table/rows.json)和[同构依据]('+sources.c[1]+')。',tbl(eh,ex.map(r=>r.map((x,j)=>token(x,j===0?'name':'')))),'## 读表说明',tbl(['记号','约定'],gloss));
fs.writeFileSync(path.join(base,'ORDINALS.md'),pp.join('\n\n')+'\n');
const mainrow=(r,j)=>{
  const kind=(v='')=>!v?'empty':v==='极限'?'limit':/^[<>≤≥]/.test(v)?'bound':'expr';
  let cells=keys.map(k=>k==='name'?'<th scope="row" data-k="name"><small>'+hd(r.group)+'</small>'+(r.order==='≤'?'<strong title="这两个序数可能相等">'+hd(lead(r))+'</strong>':'')+hd(r.name)+'</th>':'<td data-k="'+k+'" class="'+(k==='note'?'note':kind(r[k]))+'">'+hd(r[k])+'</td>').join('');
  const rowlinks=r.src.map(k=>link(k,true)).join(' ');
  return '<tr data-group="'+r.group+'" data-ord="'+j+'" data-pin="'+Number(focus(r))+'">'+cells+'<td class="refs" data-k="refs">'+rowlinks+'</td></tr>';
};
const html='<!doctype html><html lang="zh-Hans"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>序数对照表</title><style>'+
String.raw`
*{box-sizing:border-box}
:root{color:#192e3b;background:#f6f8fa;font:14px/1.54 "Segoe UI","Microsoft YaHei",sans-serif}
body{max-width:2200px;padding:18px 2.4%;margin:auto}
header{display:flex;flex-wrap:wrap;align-items:baseline;justify-content:space-between}
h1{font-size:26px;letter-spacing:.04em;margin:0;color:#102d44}
h2{font-size:17px}a{color:#165d87;text-underline-offset:3px}
p{margin:6px 0 10px}p,small{color:#435c6a}
#nav,.pick{display:flex;flex-wrap:wrap;gap:6px;align-items:center;margin:8px 0}
.pick label{display:flex;align-items:center;font-size:13px;padding-right:4px}
input[type=checkbox]{accent-color:#00675f}
button,input[type=search]{border:1px solid #b4c4d0;border-radius:6px;background:white;padding:6px 11px;color:#143649;font:inherit}
button{cursor:pointer}button.on,button:hover{background:#164763;border-color:#164763;color:white}
#n{margin-left:auto;font-size:13px}
input[type=search]{min-width:210px}
.view{overflow:auto;border:1px solid #b9cbd4;border-radius:8px;background:white;max-height:calc(100dvh - 243px);min-height:min(460px,65dvh);position:relative}
table{border-collapse:separate;border-spacing:0;width:100%;text-align:left}
th,td{padding:10px 13px;border-bottom:1px solid #dfe7ec;vertical-align:middle;background:#fff;white-space:nowrap}
thead th{position:sticky;top:0;z-index:4;background:#143952;color:white;font-size:13px;font-weight:600}
th:first-child{position:sticky;left:0;border-right:1px solid #cbd6de;z-index:3}
thead th:first-child{z-index:6}
tbody th{color:#143952;min-width:182px;max-width:262px;white-space:normal;overflow-wrap:anywhere}
tbody tr:nth-child(2n)>th,tbody tr:nth-child(2n)>td{background:#f4f7fa}
tbody tr:hover>*{box-shadow:inset 0 0 0 90px #1d98a012}
td{font:13px/1.6 Consolas,monospace}
td.limit,td.note,td.refs{font:13px/1.5 "Microsoft YaHei",sans-serif}
td.note,td.refs{white-space:normal;min-width:235px;max-width:350px}
td.refs a{display:block}
td.bound,th strong{color:#934307}
td.limit{color:#00695a;font-weight:700}
td.expr{color:#102f44}
th small{font-size:11px;display:inline-block;min-width:31px;color:#517180;margin-right:7px;font-weight:500}
.band th{padding:6px 12px!important;background:#d9eae9!important;font-size:13px;color:#164f54}
.band span{position:sticky;left:12px}
.band.A th{background:#dce9f9!important}.band.B th{background:#ffebd5!important}
details{margin-top:14px}summary{cursor:pointer;color:#164763;font-weight:600}
dl{display:grid;grid-template-columns:170px 1fr;max-width:1100px;gap:7px}dt{font-weight:bold}dd{margin:0}
#low{margin-top:12px;overflow:auto;max-height:70vh}
[hidden]{display:none!important}
@media(max-width:680px){body{padding:10px 8px}th,td{padding:8px}th:first-child{min-width:124px;white-space:normal;max-width:145px;overflow-wrap:anywhere}th small{display:none}h1{font-size:22px}.view{height:70dvh;max-height:unset}.pick{gap:2px}}
@media print{body{background:white;padding:0}#nav,.pick,header a{display:none}th,td{font-size:9px;padding:5px}.view{max-height:none;overflow:visible;border:none}thead th{background:white;color:black}tr{break-inside:avoid}th,td{position:static!important}}
`+'</style></head><body><header><h1>序数对照表</h1><a href="README.zh-CN.md">证明索引</a></header>'+
'<p>从小到大读。原式表示等号，棕色不等式以本行序数为左端。行名前的 ≤ 表示上一行可能与本行相等。空白表示未列出换算。<br><b>A、B 两链都在 ε 数迭代的极限之上，跨链的相对大小还没排定。</b> BTBMS 与 BLBMS 的 iBLP 上下界都已通过 Lean 检查。</p>'+
'<div id="nav"><button id="all" class="on">全部记号</button><button id="orig">六题重点</button><button id="lowbtn">低段互译</button><button id="high">高段定位</button><input type="search" id="search" placeholder="查序数、父列或按键地址" aria-label="查序数、父列或按键地址"><span id="n" aria-live="polite"></span></div><div class="pick">'+
[...keys.slice(1),'refs'].map(k=>'<label><input type="checkbox" checked value="'+k+'">'+(labels[k]||'证明')+'</label>').join('')+
'</div><div class="view"><table id="points"><thead><tr>'+[...keys,'refs'].map(k=>'<th scope="col" data-k="'+k+'">'+(labels[k]||'证明')+'</th>').join('')+'</tr></thead><tbody>'+
zone.map((g,j)=>'<tr class="band '+g+'" data-area="'+g+'"><th colspan="'+(keys.length+1)+'"><span>'+parts[j]+'</span></th></tr>'+main.map((r,k)=>r.group===g?mainrow(r,k):'').join('')).join('')+
'</tbody></table></div><details><summary>读表说明与公式</summary><dl>'+gloss.map(([a,b])=>'<dt>'+a+'</dt><dd>'+hd(b)+'</dd>').join('')+'</dl></details>'+
'<details><summary>查看低段父表与完整原式</summary><div id="low"><table><thead><tr>'+eh.map(n=>'<th>'+n+'</th>').join('')+'</tr></thead><tbody>'+
ex.map(([n,...v])=>'<tr><th>'+n+'</th>'+v.map(x=>'<td>'+hd(x)+'</td>').join('')+'</tr>').join('')+
'</tbody></table></div></details><script>'+String.raw`
const $=k=>document.getElementById(k), cols=[...document.querySelectorAll('.pick input')],rows=[...document.querySelectorAll('#points [data-group]')],bands=[...document.querySelectorAll('#points [data-area]')];
let mode='all';
const norm=s=>s.toLowerCase().replace(/\s+/g,'').replaceAll('，',',');
function update(){
 let shown=0, q=norm($('search').value),on=new Set(['name',...cols.filter(x=>x.checked).map(x=>x.value)]);
 document.querySelectorAll('#points [data-k]').forEach(t=>t.hidden=!on.has(t.dataset.k));
 for(const r of rows){
  let k=Number(r.dataset.ord);
  r.hidden=!!q?!norm(r.textContent).includes(q):mode==='orig'?r.dataset.pin==='0':mode==='high'?k<41:mode==='lowbtn'?k>30:false;
  if(!r.hidden)shown++;
 }
 for(const t of bands){
  t.hidden=!rows.some(r=>r.dataset.group===t.dataset.area&&!r.hidden);
  t.firstChild.colSpan=on.size;
 }
 $('n').textContent='显示 '+shown+' / '+rows.length+' 行';
}
cols.forEach(x=>x.onchange=update);
$('search').oninput=()=>{if($('search').value)cols.forEach(x=>x.checked=true);update()};
for(let a of document.querySelectorAll('#nav button'))a.onclick=()=>{
 mode=a.id; $('search').value='';
 for(let b of document.querySelectorAll('#nav button'))b.classList.toggle('on',a===b);
 let hide=mode==='high'?['s','tb','fo']:mode==='lowbtn'?['w','bl','pt']:mode==='orig'?['fo','refs']:[];
 for(let c of cols)c.checked=!hide.includes(c.value);
 update();document.querySelector('.view').scrollTo(0,0);
};
update();
`+'</script></body></html>';
fs.writeFileSync(path.join(base,'ORDINALS.html'),html);
console.log('Rows',main.length,'Columns',keys.length,'Checked',checks);
