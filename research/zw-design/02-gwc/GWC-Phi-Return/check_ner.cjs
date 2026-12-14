/* Run from the repository root with a pinned NER checkout.
   Uses the actual registrar, tree builder and expansion loop. */
"use strict";
const fs = require("node:fs"), path = require("node:path"), vm = require("node:vm");
const assert = require("node:assert/strict"), crypto = require("node:crypto");
if (process.argv.length < 3) throw Error("Pass a checkout of ne-rewritten");
const ner = path.resolve(process.argv[2]);
const ts = require(require.resolve("typescript", {paths:[ner]}));
const units = [
  ["utils", "73c24e7365dcbeabfad94a28322bff65ed833df5"],
  ["core/registry", "f60443d36ef6a19886cbfdf1e4210d61923c1bfa"],
  ["core/user_defined_notation", "845f80ee9fe28154bb2fc7f001b7a8d2a78deb7a"],
  ["core/tree", "4c07b8848bb54db8e604f8c9a920384cb43a6236"],
  ["core/expander", "3ac4a96533b9e89e4d7d7d187576a4d081e24806"],
];
const modules = new Map();
function fromNer(key) {
  assert(modules.has(key),key);
  return modules.get(key);
}
for (const [name,hash] of units) {
  const file = name+".ts";
  const body = fs.readFileSync(path.join(ner,"src",file),"utf8").replaceAll("\r\n","\n");
  const blob = "blob "+Buffer.byteLength(body)+"\0"+body;
  assert.equal(crypto.createHash("sha1").update(blob).digest("hex"), hash, file);
  const js = ts.transpileModule(body,{compilerOptions:{
    target:ts.ScriptTarget.ES2022, module:ts.ModuleKind.CommonJS
  }}).outputText;
  const exports = {};
  vm.runInNewContext(js,{exports,require:fromNer},{filename:file,timeout:3000});
  modules.set("@/"+file,exports);
}
const {reload_all} = fromNer("@/core/user_defined_notation.ts");
const {get_notation} = fromNer("@/core/registry.ts");
const {init_dataset,get_bound} = fromNer("@/core/tree.ts");
const {expand_item,check_is_standard} = fromNer("@/core/expander.ts");
const file_name = "GWC-Phi.ne-rewritten.js";
const code = fs.readFileSync(path.join(__dirname,process.argv[3]||".",file_name),"utf8");
const scripts = [{file_name,enabled:true,code}];
const id = "graded-wire-columns-phi-return-20261214";
const deadline=Date.now()+30000;
let clicks=0, validated=0;
for (const variant of ["FS","FS_short","FS_alter"]) {
  assert.equal(reload_all(scripts).script_warnings.size,0);
  const W = get_notation(id);
  assert(W);
  assert.equal(Object.keys(W.display_equiv).length,10);
  const dp=W.display_equiv["点列"];
  for (const s of ["1,·3,·4,·4","1,·3,3,·5,·8","1,·3,2,·4,3,·5"]) {
    const b=dp.from_display(s);
    assert.equal(dp.plain(b),s);
    assert.equal(dp.plain(dp.from_display(s.replaceAll("·","-"))),s);
  }
  for(let k=1;k<=18;k++){
    const a=W.display.from_display('1,3,4[3][2][2][2][1]['+k+']'+'[1]'.repeat(3*k-3));
    const suffix='p='+k+'  →  '+[0,k,2*k,3*k,4*k].join(', ')+', …';
    assert(W.display_equiv['步幅'].plain(a).endsWith(suffix));
    for(let n=1;n<=9;n++)
      assert.equal(W[variant](a,n).at(-1),a.at(-1)-1+2*(n-1)+k*n*(n-1)/2);
  }
  const tree = init_dataset(W);
  const list = tree.children;
  assert.equal(list[0].expr, null);
  for (const item of list) {
    if (!W.is_limit(item.expr)) continue;
    for (let k=0;k<6;k++) {
      assert(Date.now() < deadline);
      const old = get_bound(item);
      const out = expand_item(item,W,variant,0,20);
      assert(out && W.compare(out.expr,item.expr)<0);
      if (old!==undefined) assert(W.compare(old,out.expr)<0);
      assert.equal(W.compare(W.display.from_display(W.display.plain(out.expr)),out.expr),0);
      clicks++;
    }
  }
  for (const expr of ["Phi(0)","Phi(1,2)","Phi^2(1,2)","Φ[3,2]^2(1,2)[3]","Phi(1,2,1)","J(1,3,5,7,10,1)","S4[2][8][2][2][2][1][1][2][1]","S4[2][6][2][2][1][1][3]","S4[2][3][2][2][2][1]","S4[2][6][2][2][2]","S5[4][8][2][2][2][2]","S4[2][3][2]","S4[2][3][2][4]","S4[2][4][2][2][1]","S4[3][1][2]","S4[3][3][2][1][1]","S4[3][2][2][1][1]","1,3,2,3,5,9","(1,3)·2 + (1,2,4)","1,3,4","S3[3][2][3][2]","S3[6]","1,2,2,2","1,2,1,2,1,2","1,3,3","1,3,3,3,3","S4[2][1][5][3][1]","S5[2][1][2][4]"]) {
    assert(Date.now() < deadline);
    assert(check_is_standard(W.display.from_display(expr),W,variant,20));
    validated++;
  }
}
reload_all([]);
assert.equal(get_notation(id),undefined);
console.log({clicks,validated,variants:3});
