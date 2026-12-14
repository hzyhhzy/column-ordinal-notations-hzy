"""Check the finite tails of 4[3][n] and 5[2][2][n] on the full position tables.
One representative per signature. More detail in two.md. No imports outside the distribution.
"""
try:
    from fold_p2 import joins, chain, fs
except ModuleNotFoundError:
    from fold_p import joins, chain, fs


def signature(E):
    P,A=E
    assert [(i,x) for i,x in enumerate(P) if x>0]==[(0,P[0]),(1,1)]
    bags={1:(set(),set())}
    has_root=False
    for g,(Q,F),f in A:
        if g:
            if g==1 and f and f[0]==0:
                assert len(Q)==1
                has_root=True
            continue
        assert len(Q)==2
        age=len(F)-1
        assert age>0
        a,b=bags.setdefault(f[1],(set(),set()))
        a.add(age)
        if f[0]==0: b.add(age)
    assert has_root
    def pair(y):
        a,b=bags[y]
        assert a==set(range(1,len(a)+1)) and b==set(range(1,len(b)+1))
        return len(a),len(b)
    return pair(1),tuple(sorted({pair(v) for v in bags if v!=1 and bags[v][1]}))


def check(high,max_n=7):
    states={}
    choices=0
    def depth(E):
        nonlocal choices
        sig=signature(E)
        if sig in states:
            assert states[sig] is not None
            return states[sig]
        states[sig]=None
        ((m,r),H)=sig
        if m:
            earlier=tuple(sorted(set(H)|({(m,r)} if r else set())))
            expected={((s-1,s-1),earlier) for s in range(1,m+1)}
        else:
            expected={None}|{((k if high else s-1,s-1),()) for k,t in H for s in range(1,t+1)}
        actual={}
        for g,B in joins(E):
            if g:
                assert g==1 and [i for i,v in enumerate(B[0]) if v>0]==[0]
            actual.setdefault(None if g else signature(B),B)
            choices+=1
        assert set(actual)==expected,(sig,expected,actual.keys())
        n=1+max(depth(B) if k else 0 for k,B in actual.items())
        states[sig]=n
        return n

    A=fs(None,5 if high else 4)
    for i in ([2,2] if high else [3]): A=fs(A,i)
    E=A[-1][0][3]
    result=[]
    for n,(_,B) in enumerate(chain(0,E,max_n),1):
        s=depth(B)
        g=j=0
        while not g:
            g,B=next(joins(B))
            j+=1
        assert s==(n*n+n*(n-1)*(n-2)//3 if high else n*(n+1)//2)
        assert j==(n*n if high else n*(n+1)//2)
        result.append((n,j,s))
    print("mixed" if high else "single",result,"signatures",len(states),"moves",choices)

if __name__=="__main__":
    check(False)
    check(True)
