"""Generate reproducible cross-language tests for the NER edition."""
import json
from itertools import islice
from time import monotonic
from check import corpus
import wcs as W

if __name__ == "__main__":
    start = monotonic()
    for a in corpus():
        assert monotonic()-start < 60
        sample = [(n, W.expand(a, n)) for n in (0, 1, 2, 5, 9)]
        ctrl = None
        if a and a[-1].height != W.BOTTOM:
            ctrl = list(islice(W.controls(a), 48))
        print(json.dumps((a, W.counts(a), sample, ctrl), separators=(',', ':')))
