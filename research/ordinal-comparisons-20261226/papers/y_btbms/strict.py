"""Generate the sample input for strict.cjs. Run python -B papers/y_btbms/strict.py."""
from pathlib import Path
from os import environ
import sys
import json

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "../.." / "notations" / "SRPD"))
import srpd as s

depth, count, width, seeds = (int(environ.get(k, d)) for k, d in (
    ("DEPTH", 6), ("COUNT", 3), ("MAX_COLS", 22), ("SEEDS", 6)))


def tree(g, d):
    v = []
    if d and g:
        for n in range(count + 1 if g[-1] else 1):
            h = s.expand(g, n)
            if len(h) > width:
                break
            v.append(tree(h, d-1))
    return [g, v]


if __name__ == "__main__":
    samples = [tree(s.expand(s.INITIAL,m),depth) for m in range(1,seeds+1)]
    Path(__file__).with_name('strict-input.json').write_text(json.dumps(samples),encoding='utf-8')
