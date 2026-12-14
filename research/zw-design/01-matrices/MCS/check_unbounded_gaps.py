"""Bounded original MCS replay for unbounded-gaps.zh-CN.md."""
from time import monotonic
import mcs
from probe_loss import losses


def table(a, b, d):
    return tuple((i, i+d) for i in range(a, b+1))


def check(d, n):
    path = [2, 1] + ([1]+[0]*(d-1))*(d-2) + [n]+[0]*(d-1)+[1]+[0]*(d-2)
    x = mcs.seed(d)
    for k in path:
        assert len(x) < 180 and sum(map(len,x)) < 2000
        x = mcs.fs(x, k)
    j = (n+3)*d-2
    assert len(x) == j+2
    assert x[-1][-1] == (0,table((n-1)*d,n*d-1,2*d)+table((n+1)*d,(n+2)*d-1,d))
    lost = (0,table(n*d,(n+2)*d-2,d))
    assert x[j][1-n:] == (lost,)*(n-1)
    gap = set(range(n*d,(n+1)*d))
    assert sum(1 for _,i,w,s in losses(x) if i==j and w==lost and s==gap) >= n-1
    y = mcs.fs(x,1)
    assert len(y[j+d]) <= len(x[j])-(n-1)


if __name__ == "__main__":
    start = monotonic()
    count = 0
    for d in range(2,13):
        for n in range(2,11):
            if monotonic()-start > 6:
                raise TimeoutError("6 seconds")
            check(d,n)
            count += 1
    print(count, "verified")
