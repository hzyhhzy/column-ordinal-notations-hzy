"""Check the variable-width zero-table comparison on native standard terms.
Run from this directory with python -B check_fan_bands.py. CPU and size limits
are for samples; the proof in fan-comparison.zh-CN.md applies to all d,n.
"""
from time import monotonic
from collections import Counter
from random import Random
from mcs import seed, key, fs as old
from mcs_fan import fs as fan

end=monotonic()+18
rng=Random(394510)
stats=Counter()


def top(d,fs):
    """Use the proven prefix/lowering operations to obtain C_d."""
    x=fs(seed(d),2)[:2*d+1]
    assert x[-1][0]==(d,((d,2*d),))
    return x[:-1]+(((1,((d,2*d),)),),)


def head(i,d):
    return (i+1)*d


def row(x,j,d):
    """Read just the internal rows at physical column j."""
    g,t=divmod(j,d)
    G=g*d
    v=x[j]
    if t:
        assert v[0]==(G+1,((G,j),))
        assert v[1]==(0,tuple((k,G+k) for k in range(t+1)))
        v=v[2:]
    elif v and v[0][1][0][0]==0:
        assert v==((0,((0,j),)),)
        v=()
    out=[]
    for h,a in v:
        p=a[0][0]
        assert h==0 and d<=p<G and p%d==0
        assert a==tuple((p+k,G+k) for k in range(t+1))
        out.append(p//d-1)
    return out


def check(x,y,q,d,index):
    groups,t=divmod(len(x)-1,d)
    assert len(q)==groups and len(y)==head(q[-1],d)+t+1
    assert all(p<r for p,r in zip(q,q[1:]))
    for j in range(d,len(x)):
        g,u=divmod(j,d)
        for k,p in enumerate(row(x,j,d),1):
            r=index(u,k)
            v=q[g-1]
            assert v>q[p]
            while v>q[p]:
                v=row(y,head(v,d)+u,d)[r-1]
            assert v==q[p]


def run(d,n,reverse,path):
    src,dst=(fan,old) if reverse else (old,fan)
    a=top(d,src)
    assert a==top(d,dst)
    x=src(a,n)
    if reverse:
        q=[n*d+i for i in range(n+1)]
        index=lambda t,k:n*t+k
    else:
        q=[i*2**(n*d-1) for i in range(n+1)]
        index=lambda t,k:2**(t*n+k-1)
    assert head(q[-1]+1,d)<230
    y=dst(a,q[-1])
    check(x,y,q,d,index)
    stats["start"]+=1
    for b in path:
        if monotonic()>=end: raise RuntimeError("deadline")
        if len(x)<=2*d or len(x)>30 or len(y)>220:break
        g,t=divmod(len(x)-1,d)
        p=row(x,len(x)-1,d)
        if not p:b=0
        if not b:
            x=src(x,0)
            if not t:q.pop()
            w=head(q[-1],d)+(t-1)%d+1
            while len(y)>w:y=dst(y,0)
            stats["cut"]+=1
        else:
            target=q[p[-1]]
            r=index(t,len(p))
            w=len(y)
            for _ in range(2500):
                v=row(y,w-1,d)
                assert len(v)>=r
                if len(v)==r and v[-1]==target:break
                if len(v)>r:
                    # Use the word-prefix lemma. Only the transfer along
                    # the selected row needs to be checked by native steps.
                    y=y[:-1]+(y[-1][:len(y[-1])-len(v)+r],)
                    stats["word_cuts"]+=1
                    continue
                if monotonic()>=end: raise RuntimeError("deadline")
                if len(v)==r:stats["skip"]+=1
                y=dst(y,1)
                while len(y)>w:y=dst(y,0)
                stats["local"]+=1
            else:raise RuntimeError("local descent budget")
            D=q[-1]-target
            if len(y)+d*b*D>520:break
            nq=q[:-1]+[v+i*D for i in range(1,b+1) for v in q[p[-1]:-1]]
            if t:nq.append(q[-1]+b*D)
            q=nq
            x=src(x,b)
            y=dst(y,b)
            w=head(q[-1],d)+(len(x)-1)%d+1
            while len(y)>w:y=dst(y,0)
            stats["multi" if t else "single"]+=1
            stats["max_pairs"]=max(stats["max_pairs"],1+t)
        check(x,y,q,d,index)


def finite_bms(a,b):
    """Ordinary finite unit rows in parent form, zero-based parents."""
    if not b or not a[-1]:return a[:-1]
    p,j=a[-1][-1],len(a)-1
    d=j-p
    def shift(w,t):
        return tuple(q+t*d if q>=p else q for q in w)
    result=list(a[:-1])
    for i in range(1,b+1):
        result.append(shift(a[-1][:-1],i-1)+a[p][len(a[-1])-1:])
        result.extend(shift(w,i) for w in a[p+1:j])
    return tuple(result)


def test_lower(d,n):
    """Match all dn rows at precise physical offsets, including partial ends."""
    a=((),(0,)*(d*n))
    x=old(top(d,old),n)
    def verify():
        assert len(x)==head(n-1+len(a),d)
        for j,w in enumerate(a):
            for i,p in enumerate(w):
                u,r=divmod(i,n)
                assert row(x,head(n-1+j,d)+u,d)[r]==n-1+p
    verify()
    cuts=steps=0
    for depth in range(17):
        if len(a)<=1 or len(a)>22:break
        assert monotonic()<end
        b=rng.choice((1,2,3)) if depth==0 else rng.choice((0,1,1,1,2))
        if not a[-1] or not b:
            x=x[:-d]
            cuts+=1
        else:
            u,r=divmod(len(a[-1])-1,n)
            x=x[:len(x)-d+u+1]
            assert len(row(x,len(x)-1,d))>=r+1
            x=x[:-1]+(x[-1][:(2 if u else 0)+r+1],)
            x=old(x,b)
            if u:x=x[:-u]
            steps+=1
        a=finite_bms(a,b)
        verify()
    return steps,cuts


if __name__=="__main__":
    for backward in (False,True):
        stats.clear()
        for d,n,trials in [(2,2,30),(3,2,3),(4,1,5),(5,1,2)]:
            for rep in range(trials):
                path=[rng.choice((0,0,1,1,2)) for _ in range(10)]
                if not rep:path[0]=1
                run(d,n,backward,path)
        assert stats["max_pairs"]==5 and stats["multi"] and stats["single"]
        print("fan->old" if backward else "old->fan",dict(stats))
    trials=[test_lower(d,n) for d in range(1,6) for n in range(1,7) for _ in range(6)]
    print("T_dn -> old",len(trials),"starts",sum(t for t,c in trials),"positive",sum(c for t,c in trials),"cuts")
