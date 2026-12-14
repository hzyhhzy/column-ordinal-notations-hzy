"""Short, bounded wall-clock checks for local use."""
from time import perf_counter
from gc import collect
from statistics import median

from digits import fs, read
from zws import fs as step, key


def timed(f, k):
    ts = []
    for _ in range(k):
        if perf_counter() - start > 30:
            raise TimeoutError("30 s cap")
        collect()
        a = perf_counter()
        b = f()
        elapsed = perf_counter() - a
        size = len(b)
        del b
        ts.append(elapsed * 1000)
    return size, median(ts)


if __name__=="__main__":
    start = perf_counter()
    print("Median ms over three or five trials. Inputs are digit words.")
    print("width, n, output, digit_ms, record_ms")
    for w in [32,64,128,192]:
        digits = fs([1,2,3],w-2)
        x = read(digits)
        assert len(x)==w
        for n in [1,10]:
            out,td = timed(lambda:fs(digits,n),5)
            full,tr = timed(lambda:step(x,n),3)
            assert out==full==w-1+n*(w-2)
            print(w,n,out,round(td,3),round(tr,3))
    print("Opening sample, n, output, digit_ms")
    for n in [10,100,1000,10000]:
        a = [1,2,3,4,5,5,4,3,3,2]
        out,td = timed(lambda:fs(a,n),5)
        assert out==9+5*n
        print(n,out,round(td,3))
