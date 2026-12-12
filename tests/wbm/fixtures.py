"""Stream bounded cross-language queries. Verify the full data via SHA-256."""
from hashlib import sha256
from json import dumps
from time import monotonic
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "notations" / "WBM"))
import wbm as W
from check import corpus

def compact(obj):
    return dumps(obj, separators=(',', ':'))

def fixture(A):
    dirs = list(W.returns(A)) if A else []
    answer = []
    for n in (0,1,2,5):
        out = W.expand(A,n)
        assert len(out)<3000
        answer.append((n,sha256(compact(out).encode()).hexdigest()))
    return compact((A,','.join(map(str,W.counts(A))) or '0',answer,dirs))

if __name__ == "__main__":
    start = monotonic()
    seen = set()
    for a in corpus():
        if a not in seen:
            print(fixture(a))
            seen.add(a)
        assert monotonic()-start<120
    assert len(seen)==2246
