"""Bounded differential check of the StepMS Python port against the packaged NER."""
from collections import deque
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "notations" / "StepMS"))
from open_stepms import LIMIT, compare, display, expand, seed

NATIVE = r"""
const fs = require('node:fs');
const vm = require('node:vm');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
let notation;
const file = process.argv[1];
vm.runInNewContext(fs.readFileSync(file, 'utf8'), {
    register_notation: def => { notation = def; }
}, {filename: file, timeout: 1000});
const {FS, compare, display, debug} = notation;
const paths = JSON.parse(fs.readFileSync(0, 'utf8'));
function hash(x) {
    return crypto.createHash('sha256').update(JSON.stringify(x)).digest('hex');
}
const terms = paths.map(path => path.reduce((term, n) => FS(term, n), Infinity));
const result = terms.map((term, i) => {
    assert.equal(debug.check(term), null);
    const plain = display.plain(term);
    assert.equal(display.plain(display.from_display(plain)), plain);
    const marked = notation.display_equiv.marked;
    assert.equal(hash(marked.from_display(marked.plain(term))), hash(term));
    const other = terms[(7 * i + 1) % terms.length];
    return [hash(term), plain, compare(term, other), debug.cmp(term, i % 5, other, i % 3),
            [0, 1, 2, 3].map(n => hash(FS(term, n)))];
});
process.stdout.write(JSON.stringify(result));
"""


def digest(tree):
    return hashlib.sha256(json.dumps(tree, separators=(",", ":")).encode()).hexdigest()


def nodes(tree):
    return len(tree) + sum(1 + nodes(h) for c in tree for _, h in c)


def main():
    started = time.monotonic()
    words, paths, seen = [], [], set()
    queue = deque()

    def include(path, term):
        key = digest(term)
        if key not in seen and nodes(term) <= 75 and len(words) < 500:
            seen.add(key)
            paths.append(path)
            words.append(term)
            queue.append((path, term))

    for h in range(7):
        include([h], seed(h))
    v_path = [2, 3, 1, 1, 1, 2, 1, 1, 0]
    term = LIMIT
    for i, n in enumerate(v_path):
        term = expand(term, n)
        include(v_path[:i + 1], term)
    assert display(term) == "(0)(1^(1))(2)"
    for n in range(5):
        assert display(expand(term, n)) == "(0)" + "(1^(1))" * (n + 1)

    x_path = list(v_path)
    x = term
    for n in [1, 1, 1, 0, 0, 0, 1, 1, 1]:
        x = expand(x, n)
        x_path.append(n)
        include(list(x_path), x)
    assert display(x) == "(0)(1^(1))(1)(3^(1))" and compare(x, term) < 0
    assert display(expand(x, 0)) == "(0)(1^(1))(1)(0)"

    while queue and len(words) < 500:
        assert time.monotonic() - started < 18
        path, term = queue.popleft()
        for n in range(4):
            include([*path, n], expand(term, n))

    file = ROOT / "notations/StepMS/StepMS.ne-rewritten.js"
    output = subprocess.run(
        ["node", "--single-threaded", "--single-threaded-gc", "--v8-pool-size=1",
         "--max-old-space-size=192", "-e", NATIVE, str(file)],
        input=json.dumps(paths), text=True, encoding="utf-8", capture_output=True,
        timeout=25, env={**os.environ, "UV_THREADPOOL_SIZE": "1"},
    )
    if output.returncode:
        raise RuntimeError(output.stderr)
    reference = json.loads(output.stdout)
    assert len(reference) == len(words)
    for i, (word, record) in enumerate(zip(words, reference)):
        other = words[(7 * i + 1) % len(words)]
        actual = [digest(word), display(word), compare(word, other),
                  compare(word, other, i % 5, i % 3),
                  [digest(expand(word, n)) for n in range(4)]]
        assert actual == record, paths[i]
    print(f"StepMS: {len(words)} reachable terms, {4*len(words)} one-step outputs, "
          f"{2*len(words)} comparisons, both pointer-view round trips passed.")


if __name__ == "__main__":
    main()
