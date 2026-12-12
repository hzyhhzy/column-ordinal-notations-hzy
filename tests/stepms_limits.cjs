'use strict';
// Pass a checkout of the pinned NER revision with its TypeScript dependency installed.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const crypto = require('node:crypto');

if (process.argv.length !== 3) {
    throw Error('Usage: node tests/stepms_limits.cjs <ne-rewritten-checkout>');
}
const root = path.resolve(process.argv[2]);
const ts = require(require.resolve('typescript', {paths: [root]}));
const sources = [
    ['@/utils.ts', 'utils.ts', 'cf2e07c0a6617f11f4450ce16c8e597d9e3d1b77'],
    ['@/notations/notation_utils.ts', 'notations/notation_utils.ts', 'e5a21685046eac3839c849dc84ddc59e19930f29'],
    ['BBM', 'notations/BM-like/BBM.ts', '157eb9fab24c31db618a7c1d5efb35f473e63039'],
    ['BTBM', 'notations/BM-like/BTBM.ts', '12abaf6fddf587da738b664831f927fe81e3b42f'],
];
const modules = new Map();
for (const [id, relative, blob] of sources) {
    const code = fs.readFileSync(path.join(root, 'src', relative), 'utf8').replaceAll('\r\n', '\n');
    const header = 'blob ' + Buffer.byteLength(code) + '\0';
    assert.equal(crypto.createHash('sha1').update(header).update(code).digest('hex'), blob, relative);
    const compiled = ts.transpileModule(code, {compilerOptions: {
        target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS,
    }}).outputText;
    const exports = {};
    vm.runInNewContext(compiled, {exports, require(imported) {
        assert(modules.has(imported), imported);
        return modules.get(imported);
    }}, {filename: relative, timeout: 2000});
    modules.set(id, exports);
}
const B = modules.get('BBM').BBM;
const T = modules.get('BTBM').BTBM;
let S;
const js = path.join(__dirname, '../notations/StepMS/StepMS.ne-rewritten.js');
vm.runInNewContext(fs.readFileSync(js, 'utf8'), {register_notation(def) {S = def;}},
                   {filename: js, timeout: 1000});

function stepToBranch(word, endpoint = false) {
    if (endpoint && word.every(col => !col.length)) {
        assert(word.length > 0);
        return word.slice(1);
    }
    return word.map(col => col.map(([value, h]) => ({value, height: stepToBranch(h, true)})));
}

function branchToBT(word, owner = -1) {
    const guard = () => ({value: owner, height: []});
    const result = word.map((col, i) => {
        const heads = col.map(h => ({value: h.value, height: branchToBT(h.height, owner + 1 + i)}));
        if (owner >= 0 && (!col.length || col[0].value < owner)) heads.unshift(guard());
        return heads;
    });
    if (owner >= 0 && word.every(col => !col.length)) result.push([guard()]);
    return result;
}

// Each certificate is a sequence of genuine target steps ending at the raw image.
// Fail on exhausting a budget or overshooting; never infer reachability from a comparison.
const stop = Date.now() + 12000;
const steps = {stepToBranch: 0, branchToBT: 0, identity: 0};
const certificates = {stepToBranch: 0, branchToBT: 0, identity: 0};
function replay(name, target, from, to) {
    assert(target.compare(to, from) < 0);
    for (let depth = 0; target.compare(from, to) !== 0; depth++) {
        assert(depth < 180 && Date.now() < stop && process.memoryUsage.rss() < 360 * 2**20);
        let next;
        for (let k = 0; ; k++) {
            assert(k <= 10, 'index budget: ' + name);
            next = target.FS(from, k);
            if (target.compare(next, to) >= 0) break;
        }
        assert(target.compare(next, from) < 0);
        from = next;
        steps[name]++;
    }
    assert.equal(JSON.stringify(from), JSON.stringify(to));
    certificates[name]++;
}

for (let h = 0; h <= 9; h++) {
    const s = S.FS(Infinity, h), b = B.FS(Infinity, h);
    assert.equal(B.compare(stepToBranch(s), b), 0);
    assert.equal(T.compare(branchToBT(b), T.FS(Infinity, h === 0 ? 0 : h + 1)), 0);
    if (h >= 2) {
        for (let n = 0; n <= 5; n++) {
            assert.equal(B.compare(stepToBranch(S.FS(s, n + 1)), B.FS(b, n)), 0);
        }
    }
}
for (const route of [[1], [2], [2, 1], [2, 2], [2, 3], [3], [3, 1], [3, 2], [4]]) {
    const [h, ...suffix] = route;
    const s = suffix.reduce((x, n) => S.FS(x, n), S.FS(Infinity, h));
    const b = suffix.reduce((x, n) => B.FS(x, n), B.FS(Infinity, h));
    const t = suffix.reduce((x, n) => T.FS(x, n), T.FS(Infinity, h));
    for (let n = 0; n <= 2; n++) {
        if (s.length) replay('stepToBranch', B, stepToBranch(s), stepToBranch(S.FS(s, n)));
        if (b.length) replay('branchToBT', T, branchToBT(b), branchToBT(B.FS(b, n)));
        if (t.length) replay('identity', B, t, T.FS(t, n));
    }
}
console.log(JSON.stringify({seedIndices: 10, shiftedSeedIdentities: 48, certificates, steps}));
