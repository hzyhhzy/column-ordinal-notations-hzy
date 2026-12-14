"""Exact arithmetic for small words of the FIRST WCS version.
Every positive column in this calculation has height (1,1).
The answer is the pair (m,k) meaning omega*m+k. No long [n] run.
"""
from functools import lru_cache
from time import monotonic
from wcs import controls, from_counts, counts, expand, BOTTOM

def grade(word):
    a = from_counts(word)
    assert set(word) <= {1,2}
    end = monotonic()+12
    visits = 0

    @lru_cache(maxsize=3200)
    def block(s):
        nonlocal visits
        visits += 1
        if visits>25000 or len(s)>200 or monotonic()>end:
            raise RuntimeError("proof check budget")
        assert s[-1].height == (1,1)
        n = sum(1 for _ in controls(s))
        assert n<=90
        # Inspect the first n growth/return pairs in their actual order.
        tail = expand(s, n+1)
        i = len(s)
        assert len(tail)==i+2*n and tail[i-1].height==BOTTOM
        assert all(c.height==BOTTOM for c in tail[i::2])
        assert all(c.height==(1,1) for c in tail[i+1::2])
        return 1+sum(block(tail[:j+1]) for j in range(i+1,len(tail),2))

    m, k, weights = 0, 0, []
    for i,col in enumerate(a):
        if col.height == BOTTOM:
            k += 1
            continue
        value = block(a[:i+1])
        m += value
        k = 0
        weights.append(value)
    return (m, k), weights, visits

if __name__ == "__main__":
    for s in ("12", "12112", "121121112", "122", "1222"):
        print(s, grade(tuple(map(int,s))))
