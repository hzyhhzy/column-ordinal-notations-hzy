"""Check the shape theorem underlying P -> P+P for all P=X*omega.
No ordinal oracle or height bound is used in the mathematical proof.
This test includes words that need not be principal.
"""
import sys,random,time
from collections import Counter
import zw_delta as d,zw_delta0 as z,zw_delta1 as f1

def read(w,R):
    n=len(w)
    a=R.fs(None,n)
    for k,c in enumerate(w):
        while R.key(a[:k+1])[1][-1]!=c:
            assert 0<c<R.key(a[:k+1])[1][-1]
            a=R.fs(a[:k+1],n-k)[:n]
    return a

def verify(a,R,cnt,deep=False):
    cnt['inputs']+=1
    if not a or a[-1][0]!=2:return
    if a[-1] in a[:-1]:
        cnt['already present']+=1
        return
    _,w,p=a[-1]
    v=R.key(a)[1]
    t=v[-1]
    if v==[1,2]:
        assert not w and p==-1 and R.key(R.fs(R.fs(None,3),1))[1]==v+[t]
        assert R.key(R.fs(R.fs(None,3),2))[1]==v+[t,t+1]
        for k in [2,3,6]:
            assert R.key(R.fs(R.fs(R.fs(None,3),2),k-2))[1]==v+[t]*(k-1)
        cnt['seed']+=1
        return
    if any(i>=0 and f[i]==i for g,i,f in w):
        cnt['active']+=1
        return
    cnt['tested']+=1
    u=() if R is f1 else w
    k=4 if deep else 1
    ext=read(v+list(range(t+1,t+k+1)),R)
    b=a[:]
    for j in range(k):
        b.append((2,u,len(b)-1))
    assert ext==b
    m=a+[(2,u,len(a)-1)]
    x=R.fs(m,1)
    assert x[:len(a)+1]==a+[a[-1]]
    r=[t]+[v[s] for s,_,_ in u]
    for c in ([2,3,5] if deep else [2]):
        assert R.key(R.fs(m,c-1)[:len(a)+1+(c-2)*len(r)])[1]==v+r*(c-2)+[t]
    if w:cnt['nonempty']+=1
    if p>=0:cnt['base']+=1
    # A sufficient certificate of strict last dominance. A source or base
    # link leads to a strictly smaller rank. Height-one entries have rank 0.
    seen={len(a)-1}
    for j in reversed(range(len(a))):
        if j in seen:
            h,q,p=a[j]
            if p>=0:seen.add(p)
            for s,_,_ in q:seen.add(s)
    known={a[i] for i in seen if i<len(a)-1}
    seed_prefix=0
    for j,x in enumerate(a):
        if x!=(j+1,(),-1):break
        if j in seen:seed_prefix=j
    if all(j in seen or j<seed_prefix or x in known or x[0]==1 or
           ((w or a[-1][2]>=0) and x==(2,(),-1))
           for j,x in enumerate(a)):cnt['principal certified']+=1

def main(R,n):
    cnt=Counter()
    a=R.fs(None,n)
    clock=time.monotonic()
    while a:
        verify(a,R,cnt)
        a=R.fs(a,n-len(a)+1)[:n]
        if not cnt['inputs']%4096:assert time.monotonic()-clock<100
    print(R.__name__,n,dict(cnt),flush=True)
    extra=Counter()
    r=random.Random(481552)
    for j in range(1100):
        a=R.fs(None,r.randint(4,14))
        for i in range(17):
            if not a or len(a)>83:break
            verify(a,R,extra,True)
            a=R.fs(a,r.choice([1,1,1,2,3,4,6]))
        assert time.monotonic()-clock<140
    print('sampled with longer extensions',dict(extra),round(time.monotonic()-clock,3),'seconds',flush=True)

if __name__=='__main__':
    for R in [d,z,f1]:main(R,int(sys.argv[1]) if len(sys.argv)>1 else 12)
