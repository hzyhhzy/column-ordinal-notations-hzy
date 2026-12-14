"""One bounded example of opening K(H), then opening H(0) itself."""
from time import perf_counter
from zw import fs, key

start = perf_counter()
trace = []
a = None


def step(n):
    global a
    if perf_counter()-start > 30 or len(trace) >= 1000:
        raise TimeoutError("macro test bound")
    if a and (len(a)>1200 or len(a[-1][1])>(260 if n else 512)):
        raise RuntimeError("input too large")
    assert 0 <= n <= 35
    b = fs(a,n)
    trace.append(n)
    assert key(b)<key(a)
    a = b


def W():
    return a[-1][1]


def back(j):
    for _ in range(a[-1][0]-2):
        step(1)
    t,r,f = W()[j]
    size, base = len(W()),len(t[1])
    step(1)
    for _ in range(size-1-j):
        step(0)
    assert len(W()) == base+size
    assert a[-1][0] == t[0]
    assert all(x is y for x,y in zip(t[1],W()))
    return base


if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Run without -O.")
    # E in slot 2. K of type 2 is defined using K(Y) iff 0 belongs to Y.
    for n in [15,3,2,3]:
        step(n)
    K = 4
    assert W()[K][1] == -2
    step(7)                    # capture F, before H exists
    F = 10
    step(2)                    # H of type 1, defined by a true numerical atom
    H = 11
    assert W()[H][1] == -1
    step(H+2)                  # seal H(0)
    eH = 23
    assert W()[eH][1] == -H-1
    step(28)                   # capture B, A, G, in that order
    B,A,G = 48,49,50
    assert all(W()[j][1]>=4 for j in [F,B,A,G])

    f = back(F)                # instantiate Y = H in F
    Y = f+H
    assert Y == 21 and W()[f+eH][2][H] == Y and W()[f+G][2][H] == Y
    step(K+2)                  # use H(0) as the payload for K(Y)
    eK = len(W())-1
    assert eK == 65 and W()[eK][1] == -K-1

    g = back(f+G)              # call G with the new K(H)
    assert W()[g+eK][2][Y] == H and W()[g+eK][2][K] == K
    k = back(g+eK)             # open K(H), taking A to the site that sealed K
    assert W()[k+A][2][H] == Y == W()[f+eH][2][H]
    u = back(k+A)              # invoke A on the restored H(0)
    assert W()[u+f+eH][2][H] == H
    v = back(u+f+eH)           # open H(0) under its own private declaration
    assert W()[v+B][1] >= 1
    last = back(v+B)           # deliver the numerical payload to B
    assert last == B
    print("K(H) and H(0) opened; parameter positions H -> Y -> H -> Y -> H:",
          [H,Y,H,Y,H])
    print("actual steps =",len(trace),"final width =",len(a),"final slots =",len(W()))
