"""Compare the self-contained NE-Rewritten file to Python, using Node.js."""
import json
import subprocess
from random import Random
from time import perf_counter

from digits import fs, read

node = r"""
const fs = require('node:fs'), assert = require('node:assert/strict');
let registered;
global.register_notation = r => {registered = r;};
const z = require('./ZW-h.ne-rewritten.js');
assert.equal(z,registered);
const D = z.display, R = z.display_equiv['连线表'];
const L = z.init();
for (let j=1;j<L.length;j++) assert(z.compare(L[j-1],L[j])>0);
for (const a of L) {
  assert.deepEqual(D.from_display(D.plain(a)),a);
  assert.deepEqual(R.from_display(R.plain(a)),a);
}
assert.deepEqual(D.from_display(" S6 [2][2] [3][1] "),D.from_display("TOP[6][2][2][3][1]"));
assert.deepEqual(D.from_display("1，2，3"),[1,2,3]);
assert.deepEqual(D.from_display("1 2 3"),[1,2,3]);
for (const s of ['1,3','1,-1','1,1,2','TOP[-1]','S9999999','[1][2|4/5/-]'])
  assert.throws(()=>D.from_display(s));
assert.throws(()=>z.FS([1,2],-1));
assert.throws(()=>z.FS([1,2],24000));
assert.throws(()=>z.FS(null,1e200));
const bigStart=performance.now();
const big=D.from_display('S3[6000][1][1]');
assert.equal(big.length,23998);
assert.deepEqual(D.from_display(D.plain(big)),big);
assert.equal(R.plain(big),D.plain(big));
assert.equal(big[6000],2);
assert.equal(big[6001],1);
assert.equal(big[11999],2);
assert.equal(big[12000],1);
assert.equal(big.at(-1),2);
console.log('23998 digits, path, print, and parse:',(performance.now()-bigStart).toFixed(2),'ms');
let checked=0,tables=0;
for(const [a,n,b,t] of JSON.parse(fs.readFileSync(0,"utf8"))) {
  const before=JSON.stringify(a);
  assert.deepEqual(z.FS(a,n),b);
  assert.deepEqual(z.FS_short(a,n),b);
  assert.deepEqual(z.FS_alter(a,n),b);
  assert.deepEqual(D.from_display(D.plain(b)),b);
  assert.equal(before,JSON.stringify(a));
  assert.equal(z.is_limit(a),a === null || a.length>0 && a.at(-1)>1);
  assert.equal(z.compare(b,a),a && !a.length?0:-1);
  if(t !== null) {
    assert.equal(R.plain(a),t);
    assert.deepEqual(R.from_display(t),a);
    tables++;
  }
  checked++;
}
console.log({checked,tables});
"""


def table(a):
    out, ids, units = [], {}, 0
    for i,t in enumerate(read(a)):
        h,W = t
        cells = []
        for b,r,f in W:
            units += 2+len(f)
            if units>6000: return None
            m = ".".join(map(str,f)) or "-"
            cells.append(f"{ids[id(b)]}/{r}/{m}")
        info = "|" + ";".join(cells) if cells else ""
        out.append(f"[{h}{info}]")
        ids[id(t)] = i
    return "".join(out) or "0"


if __name__ == "__main__":
    seed = Random(739508)
    start = perf_counter()
    tests = []
    for i in range(690):
        a = None
        for j in range(16):
            if perf_counter() - start > 35: raise TimeoutError()
            n = seed.randrange(2,10) if a is None else seed.choice([0,1,1,1,2,2,3,4,6])
            if a and len(a)>45: break
            b = fs(a,n)
            if len(b)>110: break
            t = table(a) if a is not None and j%3 == 0 else None
            tests.append((a,n,b,t))
            if a == []: break
            a = b
    subprocess.run(["node","--v8-pool-size=1","--max-old-space-size=240","-e",node],
                   input=json.dumps(tests,separators=(",",":")).encode(),
                   check=True,timeout=40)
