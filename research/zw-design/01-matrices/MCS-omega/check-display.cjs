// Optional local check using the NER development installation.
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const katex=require("../../.research-ne-rewritten/node_modules/katex");
const M=require("./MCS-omega.ne-rewritten.js");
let math=0,links=0;
function render(t,displayMode) {
  katex.renderToString(t,{displayMode,strict:"ignore",throwOnError:true,trust:false});
  math++;
}
for(const file of fs.readdirSync(__dirname).filter(f=>f.endsWith(".zh-CN.md"))){
  const src=fs.readFileSync(path.join(__dirname,file),"utf8");
  const re=/\$\$([\s\S]+?)\$\$|\$([^\n$]+)\$/g;
  for (const item of src.matchAll(re)) render(item[1]||item[2],!!item[1]);
  assert(!src.replace(re,"").includes("$"));
  for(const m of src.matchAll(/\]\(([^)]+)\)/g)){
    if(m[1].startsWith("https:"))continue;
    assert(fs.existsSync(path.join(__dirname,m[1])),m[1]);links++;
  }
}
for(const p of [[],[0],[1],[2],[3,2,1,1,4],[4,2,1],[5,2,2,2],[6,3,1,2],[7,2,1,2,1]]){
  let a=p.reduce(M.FS,null);
  for(const v of [M.display,...Object.values(M.display_equiv)]) {
    if(v.latex)render(v.latex(a),false);
  }
}
console.log({math,links});
