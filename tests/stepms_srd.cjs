'use strict';
// Replay the sparse-column construction with the two unmodified FS implementations.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const file = path.join(__dirname, '../notations/StepMS/StepMS.ne-rewritten.js');
let S;
vm.runInNewContext(fs.readFileSync(file, 'utf8'), { register_notation: definition => { S = definition; } },
    { filename: file, timeout: 1000 });
const { FS: F, compare: C, debug: {check, seed} } = S;
const {expand: srdFS, compare: srdCompare} = require('../notations/SRPD/SRPD.ne-rewritten.js');

function nodes(word) {
    let total = word.length;
    for (const col of word) for (const [,height] of col) total += 1 + nodes(height);
    return total;
}
const unit = [[]], two = [[], []], three = [[], [], []];
const tag = s => s < 0 ? two : [[[s, unit]]];
const equal = (a, b) => JSON.stringify(a) === JSON.stringify(b);
function readTag(h) {
    if (equal(h, two)) return -1;
    const s = h[0]?.[0]?.[0];
    assert(Number.isInteger(s) && equal(h, tag(s)));
    return s;
}

// A proper truncation may shorten only the last retained item at each level.
function cutOf(want, have, column = false) {
    if (want.length > have.length) return false;
    if (!want.length) return true;
    for (let i = 0; i < want.length - 1; i++)
        if (!equal(want[i], have[i])) return false;
    const i = want.length - 1;
    if (!column) return cutOf(want[i], have[i], true);
    return want[i][0] === have[i][0] && cutOf(want[i][1], have[i][1]);
}
const stats = { nativeSteps: 0, derivedCuts: 0, seeds: 0, sourceSteps: 0, fullSourceSteps: 0,
    insertedRows: 0, differentSpans: 0, equalBoundary: 0, clearedDonors: 0, maxNodes: 0 };
const deadline = Date.now() + 14000;
class Replay {
    constructor(word, full) { this.word = word; this.full = full; }
    step(n) {
        const size = nodes(this.word);
        assert(Date.now() < deadline && stats.nativeSteps < 50000 && size < 14000 && n <= 12,
            'replay budget, steps=' + stats.nativeSteps + ' nodes=' + size);
        assert(process.memoryUsage.rss() < 320 * 2**20);
        stats.maxNodes = Math.max(stats.maxNodes, size);
        const next = F(this.word, n);
        assert.equal(check(next), null);
        assert(C(next, this.word) < 0, 'native step must descend');
        this.word = next;
        stats.nativeSteps++;
    }
    prune(want) {
        assert.equal(check(want), null);
        assert(cutOf(want, this.word), 'requested literal right cut');
        if (equal(want, this.word)) return;
        if (!this.full) {
            assert(C(want, this.word) < 0);
            this.word = want;
            stats.derivedCuts++;
            return;
        }
        while (!equal(want, this.word)) {
            const zero = F(this.word, 0);
            this.step(cutOf(want, zero) ? 0 : 1);
            assert(cutOf(want, this.word), 'lost the retained prefix');
        }
    }
}

// In the indicated rightmost hole replace a representative's tag by the numeral 2.
// All intermediate original roots are outer representatives to the left of the hole.
function reachTwo(it, plug, s) {
    if (s < 0) return;
    while (s > 0) {
        const p = it.word[s][0][0];
        it.step(1);
        it.prune(plug(tag(p)));
        s = p;
    }
    it.step(1);
    it.prune(plug(two));
}
// Lower the chosen open tag to tag(delta) followed by an empty column.
function expose(it, delta) {
    const outer = it.word.slice(0, -1), col = it.word.at(-1);
    const pre = col.slice(0, -1), [parent, old] = col.at(-1);
    const plug = h => [...outer, [...pre, [parent, h]]];
    let s = readTag(old);
    assert(s > delta);
    if (pre.length && readTag(pre.at(-1)[1]) === delta) stats.equalBoundary++;
    while (s > 0 && outer[s][0][0] > delta) {
        const p = outer[s][0][0];
        it.step(1);
        it.prune(plug(tag(p)));
        s = p;
    }
    if (delta < 0) {
        assert.equal(s, 0);
        const v = outer.length + 1;
        it.step(1);
        it.prune(plug([[], [[v, unit]]]));
        it.step(2);
        it.prune(plug(three));
        return;
    }
    const [q, inherited] = outer[s][0];
    assert.equal(q, delta);
    it.step(1);
    let put = h => plug([[[delta, h]]]);
    it.prune(put(inherited));
    reachTwo(it, put, readTag(inherited));
    // The first cut keeps (delta,1). At each later cut the equal boundary
    // deletes the working segment. The next possible donor parent is smaller.
    let r = delta;
    for (;;) {
        it.step(1);
        if (!r) break;
        const [p, height] = outer[r][0];
        put = h => plug([[[delta, unit], [p, h]]]);
        it.prune(put(height));
        reachTwo(it, put, readTag(height));
        stats.clearedDonors++;
        r = p;
    }
    it.prune(plug([...tag(delta), []]));
}
function verify(g, word, f) {
    assert.equal(f.length, g.length + 1);
    assert(f[0] === 0 && word[0].length === 0 && word.length === 1 + f.at(-1));
    if (g.length) assert(f[1] >= 2 && equal(word[1], [[0, tag(0)]]));
    for (let j = 1; j <= g.length; j++) {
        const u = f[j], col = word[u];
        assert(f[j - 1] < u && col[0][0] === f[j - 1]);
        let prev = -2, lastParent = u;
        for (const [p, height] of col) {
            const s = readTag(height);
            assert(p < lastParent && f.includes(p) && (s === -1 || f.includes(s)) && s < u && s > prev);
            prev = s; lastParent = p;
        }
        for (const [row, p] of g[j - 1].entries()) {
            const seg = col.find(([, h]) => readTag(h) >= f[row]);
            assert(seg && seg[0] === f[p], 'incorrect decoded parent');
        }
    }
    return { g, word, f };
}
const V = S.debug.parse('()(1^(1))(2)');
assert(equal([3,1,1,1,2,1,1,0].reduce(F, seed(2)), V));
function start(m, full) {
    const f = [0], it = new Replay(F(V, m - 1), full);
    assert(equal(it.word, [[], ...Array.from({ length: m }, () => [[0, tag(0)]])]));
    for (let j = 1; j <= m; j++) {
        const u = it.word.length - 1, r = f.at(-1);
        assert(equal(it.word[u], [[r, tag(r)]]));
        expose(it, j === 1 ? -1 : f[j - 2]);
        it.step(1);
        f.push(u);
        assert.equal(it.word.length - u - 1, m - j);
        for (const col of it.word.slice(u + 1)) assert(equal(col, [[u, tag(u)]]));
    }
    if (m === 4) assert.deepEqual(f, [0,4,7,9,10]);
    stats.seeds++;
    return verify(srdFS([[0]], m), it.word, f);
}
function lift({ g, word, f }, n, full) {
    const it = new Replay(word, full), m = g.length, h = g.at(-1).length;
    const nf = f.slice(0, -1);
    if (n && h) {
        const c = g.at(-1).at(-1), r = f[c], u = f[m], d = u - r;
        const k = word[u].findIndex(([, height]) => readTag(height) >= f[h-1]);
        assert(k >= 0 && word[u][k][0] === r);
        it.prune([...word.slice(0,-1), word[u].slice(0, k+1)]);
        expose(it, h === 1 ? -1 : f[h-2]);
        it.step(n);
        for (let b = 1; b <= n; b++)
            for (let j = c; j < m; j++) nf.push(f[j] + b*d);
        if (d !== m - c) stats.differentSpans++;
        if (g.slice(c,-1).some(col => col.length > c)) stats.insertedRows++;
    }
    it.prune(it.word.slice(0, nf.at(-1) + 1));
    assert(C(it.word, word) < 0);
    stats.sourceSteps++;
    if (full) stats.fullSourceSteps++;
    return verify(srdFS(g, n), it.word, nf);
}
for (let m = 2; m <= 8; m++) {
    const base = start(m, m <= 5);
    for (let n = 0; n <= 3; n++) {
        const child = lift(base, n, m <= 4);
        if (child.g.length && m <= 6)
            for (let k = 0; k <= 2; k++) lift(child, k, m <= 4);
    }
}
const wanted = [[],[1],[2,2],[3,3,3],[2]];
let state = start(5, true);
for (let i = 0; srdCompare(state.g, wanted); i++) {
    assert(i < 90 && srdCompare(state.g, wanted) > 0);
    let n = 0;
    while (srdCompare(srdFS(state.g, n), wanted) < 0) assert(++n < 10);
    state = lift(state, n, true);
}
const insertion = lift(state, 1, true);
assert(equal(insertion.g, [[],[1],[2,2],[3,3,3],[1],[5,5],[6,6,6,6,6,6]]));
lift(state, 2, true);
assert(stats.differentSpans && stats.insertedRows && stats.clearedDonors && stats.equalBoundary);
console.log(JSON.stringify(stats));
