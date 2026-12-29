// Finite checks for the papers and Lean endpoints in research/blbms. No ordinal comparison
// between different notation systems is inferred from these examples.
'use strict';

const assert = require('node:assert/strict');
const L = require('../external/BLBMS/BLBMS-v2.ne-rewritten.js');

function follow(indices) {
    let term = L.LIMIT;
    for (const digit of indices) {
        const next = L.FS(term, Number(digit));
        L.validate(next);
        if (term !== L.LIMIT) assert.ok(L.compare(next, term) < 0);
        term = next;
    }
    return term;
}

// One digit per index. Do not parse the full path as a decimal number.
const J = follow('31101001111110100102010');
assert.equal(L.nativeDisplay(J), '()(1^(2))(2)');
assert.equal(L.display(J), '(0)(1^(2))(2)');
assert.equal(L.compare(J, L.parse('()(1^(2))(2)')), 0);
assert.equal(L.layerDisplay(L.FS(J, 1)), '(0)(1^(2))(1^(2))');

// The Lean embedding uses a larger target than the paper's exact cut.
const ceiling = follow('31101001111110100');
assert.equal(L.nativeDisplay(ceiling), '()(1^(2)())');
assert.equal(L.display(ceiling), '(0)(1^(2)(0))');
assert.ok(L.compare(J, ceiling) < 0);

let previous;
let display = '()';
for (let m = 0; m <= 8; m++) {
    display += `(1^(${m + 2}))`;
    const term = L.FS(J, m);
    L.validate(term);
    assert.equal(L.nativeDisplay(term), display);
    assert.ok(L.compare(term, J) < 0);
    if (previous) assert.ok(L.compare(previous, term) < 0);
    previous = term;
}

// Part A of the well-ordering paper, first local example. This checks that
// completion changes both the seventh and eighth columns after the raw copy.
const source = follow('212022112');
assert.equal(L.nativeDisplay(source), '()(1^()(3,3)(4*,3)(5*,3))');
const step = L.traceFS(source, 1);
assert.equal(L.nativeDisplay(step.raw), '()(1^()(3,3)(4*,3)(5*)(6,6)(7*,6))');
assert.equal(L.nativeDisplay(step.expr), '()(1^()(3,3)(4*,3)(5*)(6*,6,6)(7*,7*,6))');
assert.deepEqual(step.expr, L.FS(source, 1));
console.log('PASS: BLBMS v2 J path, Lean embedding ceiling, two displays, J[0..8] and star completion.');
