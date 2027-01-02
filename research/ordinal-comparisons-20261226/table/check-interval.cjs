'use strict';
// This is a check of the displayed terms and indices. The general bounds
// are proved separately in ../../blbms/lean/Interval/Bounds.lean.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const B = require('../tmp/refs/TBMS-1Y-Lean/tbms-y/lib/btbm-reference.cjs');
const {main} = require('./ordinal-data.cjs');
const lean = path.join(__dirname, '../../blbms/lean/Interval');
function digits(name, decl) {
  const s = fs.readFileSync(path.join(lean, name + '.lean'), 'utf8');
  const line = s.split(/\r?\n/).find(t => t.startsWith('def ' + decl + ' : List Nat := '));
  assert.ok(line);
  const seq = JSON.parse(line.slice(line.indexOf('[')));
  assert.ok(seq.every(x => Number.isInteger(x) && 0 <= x && x <= 9));
  return seq;
}
const lower = '0' + digits('Digits', 'digits').join('');
assert.equal(lower, '030112000'+'1'.repeat(10)+'20001');
const start = '3' + digits('Witness', 'steps').join('');
assert.equal(start, '3212011010010001110101101001000100200101100002100');
const read = sequence => Array.from(sequence,Number).reduce((x,n) => B.expand(x,n),
  B.infinity_FS(3));
const marker = read('211'), witness = read(start.slice(1));
const prefix = '(0)(1^(2,2)(3))';
assert.equal(B.show(marker), prefix);
assert.equal(B.show(witness), prefix+'(1,1)(3)');
assert.ok(B.compare(marker,witness)<0);
for (let n=0;n<=16;n++) {
  assert.equal(B.show(B.expand(witness,n)),prefix+'(1,1)'.repeat(n+1));
}
const row = main.find(r => r.i===lower);
assert.ok(row);
assert.equal(row.bt, '> '+B.show(marker).replace(/^\(0\)/,'()')+'\n≤ '+
  B.show(witness).replace(/^\(0\)/,'()'));
for (const term of ['lim(BTBMS)','lim(BLBMS)'])
  assert.equal(main.find(r => r.name===term).i,'> '+lower+'\n< 0302');
console.log('PASS: 3211, 48 further steps from seed 3, children 0–16 and all three iBLP cells.');
