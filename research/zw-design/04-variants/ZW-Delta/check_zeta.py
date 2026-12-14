"""Independent generation from the BM4 matrix rule, bounded by width.
Use python -B -S check_zeta.py 8. No external source or packages.
"""
import sys,time
from below_zeta import Z,A,B,H,ONE,G,F,E,eps,up,fmt,finite,deg,encode,cmp,add,cached
from check_examples import bm

@cached
def decode(a,plus):
    if not a:return ()
    assert a[0]==Z,a
    p=()
    i=0
    while i<len(a):
        j=i+1
        while j<len(a) and a[j]!=Z:j+=1
        p=add(p,unit(a[i:j],plus))
        i=j
    return p

def unit(a,plus):
    i=1
    x=ONE
    if not plus:
        g=()
        while i<len(a) and a[i]==A:
            i+=1
            j=i
            while i<len(a) and a[i][0]>=2:i+=1
            g=add(g,E(decode(up(a[j:i],-2),False)))
        if g:x=eps(g[1:] if finite(g) else g)
    else:
        if a[1:2]==(H,):
            x=eps(())
            i+=1
            while a[i:i+2]==(A,B):
                x=G(x)
                i+=2
            while a[i:i+2]==(A,(2,0,0)):
                i+=1
                j=i
                while i<len(a) and a[i][0]>=2:i+=1
                h=decode(up(a[j:i],-2),True)
                assert h and x[0][0]==1
                eta=x[0][1]
                x=eps(add(eta,E(h[1:] if finite(h) else h)))
        while a[i:i+1]==(A,):
            i+=1
            x=F(x)
    if i==len(a):return x
    assert a[i]==(1,0,0),(a,i)
    return E(add(deg(x[0]),decode(up(a[i:],-1),plus)))

ORD=(Z,A,B)
PLUS=(Z,H,A,B,(2,0,0))

def follow(a,path,plus):
    for n in path:a=tuple(bm(a,n,plus))
    return a

def check_path(target,plus):
    # Descend using actual short fundamental sequences until each target
    # column matches. A truncation in this routine abbreviates [0] steps.
    a=PLUS if plus else ORD
    w=len(target)
    for k in range(w):
        assert len(a)>k
        while a[k]!=target[k]:
            assert target[k]<a[k],(k,a,target)
            b=a[:k+1]
            c=bm(b,1,plus)
            assert len(c)>k
            width=len(c)-k
            j=(w-k+width-1)//width
            a=tuple(bm(b,j,plus)[:w])
    assert a[:w]==target

def depth(x):
    h=0
    while len(x)==1 and x[0][0]==1:
        x=x[0][1]
        h+=1
    return h

def check_records(first,cheap,hit,plus,cap):
    # first[w] is the largest value at width <=w, as read directly
    # from the exhaustive walk, not from encode or from our formula.
    s=r=eps(())
    odd=eps(E(ONE))
    for k in range(cap//2):
        h=k+1
        assert first[2*h]==(r if plus else s)
        assert depth(first[2*h])==(1 if plus else h)
        if 2*h+1<=cap:
            assert first[2*h+1]==(F(r) if plus else odd)
            assert depth(first[2*h+1])==(0 if plus else h)
        assert min(w for w,t in first.items() if cmp(t,s)>=0)==2*h
        w=h*h+1 if plus else 2*h
        if w<=cap:
            assert cheap[h]==(w,s)
            assert hit[s]==w
        else:
            assert h not in cheap and s not in hit
        r,s,odd=G(r),eps(s),eps(odd)
    assert max(cheap)==max(h for h in range(1,cap) if (h*h+1 if plus else 2*h)<=cap)
    print('record depths',[depth(first[w]) for w in range(2,cap+1)],
          'minimum widths',[cheap[i][0] for i in sorted(cheap)],flush=True)

def sweep(cap,plus,deadline):
    state=PLUS if plus else ORD
    prev=None
    terms=0
    longest=0
    witness=None
    first,cheap,hit={},{},{}
    s=eps(())
    marks=set()
    for _ in range(cap//2):
        marks.add(s)
        s=eps(s)
    while True:
        state=tuple(bm(state,cap-len(state)+1,plus)[:cap])
        if not state:break
        x=decode(state,plus)
        assert prev is None or cmp(x,prev)<0,(state,x,prev)
        prev=x
        assert encode(x,plus)==state, (state,x,encode(x,plus))
        other=encode(x,not plus)
        assert decode(other,not plus)==x
        check_path(other,not plus)
        b,d=(len(other),len(state)) if plus else (len(state),len(other))
        assert d<=b*b and b+3<=2**(d+1)
        for w in range(len(state),cap+1):
            first.setdefault(w,x)
        if x in marks:hit[x]=len(state)
        for h in range(1,depth(x)+1):
            assert (h*h+1 if plus else 2*h)<=len(state)
            if h not in cheap or len(state)<cheap[h][0]:cheap[h]=(len(state),x)
        if len(other)>longest:
            longest=len(other)
            witness=state
        terms+=1
        if not terms%512:assert time.monotonic()<deadline
    check_records(first,cheap,hit,plus,cap)
    print('source', '+1Delta' if plus else 'BM4','cap',cap,
          'positive terms',terms,'max translated width',longest,'example',fmt(witness),flush=True)

def examples():
    assert follow((Z,H),[2,1],False)==ORD
    Z4=(0,)*4
    H4=(1,)*4
    p=follow((Z4,H4),[2,1,1,2,1,0,0,0],True)
    assert all(t[-1]==0 for t in p)
    assert tuple(t[:3] for t in p)==PLUS
    x=eps(())
    u=eps(())
    for i in range(6):
        assert decode((Z,H)+(A,B)*i,True)==x
        assert encode(x,True)==(Z,H)+(A,B)*i
        assert len(encode(x,False))==6*2**i-4
        assert encode(u,False)==follow(ORD,[i],False)
        assert len(encode(u,True))==(i+1)**2+1
        if i:assert cmp(u,x)<0 and cmp(x,eps(u))<0
        check_path(encode(x,False),False)
        check_path(encode(u,True),True)
        u=eps(u)
        x=G(x)
    print('common endpoint and sample paths OK',flush=True)

if __name__=='__main__':
    deadline=time.monotonic()+150
    n=int(sys.argv[1]) if len(sys.argv)>1 else 8
    assert 5<=n<=11
    examples()
    for b in [False,True]:sweep(n,b,deadline)
