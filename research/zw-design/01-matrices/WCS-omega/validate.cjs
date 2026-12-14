const fs=require('node:fs'), path=require('node:path'), katex=require('katex');
const root=path.resolve(__dirname,"../../../..");
const docs=["notations/WBM","lean/WBM","research/wbm","proofs/paper/wbm","research/stepms","notations/StepMS"]
 .flatMap(x=>fs.readdirSync(path.join(root,x)).filter(n=>n.endsWith(".md")).map(n=>x+'/'+n));
let math=0, local=0, inline=0, disp=0, problems=0, pages=0, remote=0;
function fail(...x){if(problems++<30) console.error(...x)}
for(const p of docs.concat(['README.md','README.zh-CN.md','research/README.md','SOURCES.md','SOURCES.zh-CN.md','VALIDATION.md','VALIDATION.zh-CN.md','lean/README.md','lean/README.zh-CN.md'])){
  const f=path.join(root,p);
  let s=fs.readFileSync(f,'utf8').replaceAll('\r','');
  if(!docs.includes(p)){
    if(p.startsWith("README")||p.startsWith("research/README"))s=s.split('## BLBMS')[0].split('## BTnSS')[0].slice(0,p.startsWith("research/") ? 1800:7500);
    else s=s.split("## 2026-12-09")[0].split("## StepMS")[0].split("2026-10-22")[0];
  }
  pages++;
  if(!/^# .+(\[English\]|\[中文版\])/.test(s) && p!=="research/README.md")fail("H1",p)
  s=s.replace(/\x60{3}.*?[\s\S]*?\x60{3}/g,"").replace(/\x60[^\x60\n]*\x60/g,'');
  for (const m of s.matchAll(/\]\(([^)\s]+)\)/g)){
    const url=m[1];if(/^(?:https?|mailto):/.test(url)){remote++;continue}
    if(!url.startsWith('#')){
      const target=path.resolve(path.dirname(f),url.split("#")[0]);
      if(!fs.existsSync(target))fail('broken',p,url)
      else if(!fs.readdirSync(path.dirname(target)).includes(path.basename(target)))fail('case',p,url)
    }local++;
  }
  const parse=(x,d)=>{math++;try{katex.renderToString(x,{strict:'ignore',throwOnError:true,displayMode:d,maxExpand:3000})}catch(e){fail("Math",p,e.message.slice(0,200),x.slice(0,140))}}
  s=s.replace(/^\s*\$\$\s*\n([\s\S]*?)\n\s*\$\$\s*$/gm,(_,e)=>{parse(e,true);disp++;return "\n"})
  for(let l of s.split('\n')){
    l=l.replace(/\$([^\$\n]+)\$/g,(_,e)=>{
      if(l.startsWith('|')&&e.includes("|"))fail('table',p,e);
      parse(e,false);inline++;return ""});
    if(l.includes('$')&&docs.includes(p))fail("math delimiter",p,l.slice(0,160));
  }
}
console.log({pages,local,remote,math,inline,disp,problems});
if(problems)process.exitCode=1;
