"""Quick finite local analysis of the flattened BTBMS-C2."""
import sys
from pathlib import Path
from time import monotonic
from random import Random
from collections import Counter

# Optional comparison. Make btbms_c_minimal available on PYTHONPATH.
import btbms_c_minimal as B


def kind(z):
    if z is None: return "empty"
    if z.root==z.binding:return "special"
    if z.first_lane%2 and z.start==z.root:return "start"
    if z.start==z.root:return "head"
    return "skip"


def sample(it,seed=125,lo=2,hi=7):
    end = monotonic()+10
    rnd=Random(seed)
    for _ in range(it):
        z=rnd.randint(lo,hi)
        a=B.seed(z)
        v=[z]
        for step in range(28):
            if len(a)<2 or len(a)>62:break
            if monotonic()>=end:raise TimeoutError("cap")
            yield a,tuple(v)
            n=rnd.choice([0,1,1,1,2,2,3])
            a=B.expand(a,n,max_tokens=256)
            v.append(n)


def plans(a):
    return tuple(B.prepare(a[:j],a[j]) for j in range(len(a)))


if __name__=='__main__':
    stats=Counter()
    ex={}
    for a,path in sample(100):
        z=plans(a)
        g=z[-1]
        if g is None: continue
        b=B.expand(a,1)
        for p in range(g.start,len(a)-1):
            j=p+len(a)-1-g.start
            h=z[p]
            t=B.prepare(b[:j],b[j])
            key=(kind(g),'seam' if p==g.start else 'body',kind(h),kind(t))
            stats['all']+=1
            if not h or not t:
                if t!=h:ex.setdefault(key,(path,g,h,t))
                continue
            D=len(a)-1-g.start
            shift=lambda p:p+D if p>=g.start else p
            bind=lambda p:g.binding if p==g.root else shift(p)
            err=(t.start-shift(h.start),t.binding-bind(h.binding),t.root-bind(h.root))
            group=key+(tuple((e>0)-(e<0) for e in err),)
            if any(err):
                if group not in ex or len(a)<len(ex[group][0]):ex[group]=(a,path,p,g,h,t)
                stats[group]+=1
    print(stats.most_common(22))
    for u,v in list(ex.items())[:6]:
        print(u,v)
