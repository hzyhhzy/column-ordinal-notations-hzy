"""Fold-P4 reader. Expressions are tuples of positive integers, () for zero, None for TOP."""
from bisect import bisect_right
from fold_p4 import O, arm, root, skip, fs


def same(x,y):
    """Structural equality on tuple DAGs without materialising the unfolded history."""
    stack=[(x,y)]
    seen=set()
    while stack:
        a,b=stack.pop()
        if a is b: continue
        if type(a) is not tuple or type(b) is not tuple:
            if a!=b: return False
            continue
        k=id(a),id(b)
        if k in seen: continue
        if len(a)!=len(b): return False
        seen.add(k)
        stack.extend(zip(a,b))
    return True


def down(W):
    return W[:-1] if not W[-1] or skip(W) else fs(W,1)


def add(t,w):
    return tuple(y for y in t if y>=w)+(w,)


class Counter:
    def __init__(self,A):
        self.A=A
        self.memo=[{} for _ in A]
        self.steps={}
        self.bounds={}

    def section(self,i,t):
        """Group cuts only after a column has acquired several different keys."""
        if len(self.memo[i])<7: return tuple(map(id,t))
        if i not in self.bounds or self.bounds[i][0] is not self.A[i]:
            cuts=[]
            for C in self.A[:i+1]:
                if not C or len(C[0])>2: continue
                for _,r in C:
                    cuts.extend(r[:j] for j in range(1,len(r)+1))
            self.bounds[i]=self.A[i],sorted(cuts)
        return bisect_right(self.bounds[i][1],t)

    def lower(self,w):
        k=id(w)
        if k not in self.steps: self.steps[k]=w,down(w)
        return self.steps[k][1]

    def cost(self,p,t,w):
        c=self.f(p,t)
        while w:
            w=self.lower(w)
            c+=self.f(p,add(t,w))
        return c

    def f(self,i,t=()):
        C=self.A[i]
        if not C: return 1
        memo=self.memo[i]
        if len(C[0])==2 and C[-1][1]<=t: return 1
        key=self.section(i,t)
        original=t
        if key in memo: return memo[key][0]
        if len(C[0])>2:
            p,_,(D,Z)=C[0]
            h=D[0][0]
            assert not t
            v=max(h,0)+2+(self.f(p) if p>=0 else 0)
        else:
            v=1
            for p,r in C:
                if r>t:
                    v+=self.cost(p,t,r[-1])
                    t=r
        memo[key]=(v,original)
        return v

    def pick(self,i,z):
        """Same-width predecessor at digit z. Whole inherited suffixes are skipped."""
        C=self.A[i]
        if C and len(C[0])>2:
            p,_,(D,Z)=C[0]
            h=D[0][0]
            base=2+(self.f(p) if p>=0 else 0)
            if z>=base:
                if len(D)==1: return arm((((z-base,D[0][1]),),Z),p)
                for _ in range(h+base-z): C=fs((C,),1)[0]
                return C
            C=root(p)
        need,t,V=z-1,(),[]
        while need:
            for p,r in C:
                if r<=t: continue
                w=r[-1]
                cost=self.cost(p,t,w)
                if need>=cost:
                    need-=cost
                    V.append((p,r))
                    t=r
                    if not need: return tuple(V)
                    continue
                while True:
                    w=self.lower(w) if w else None
                    s=t if w is None else add(t,w)
                    cost-=self.f(p,s)
                    if need>=cost:
                        need-=cost
                        if w is not None: V.append((p,s))
                        t,C=s,self.A[p]
                        break
                    assert w is not None
                break
            else: raise ValueError("digit out of range")
        return tuple(V)


def counts(A):
    if A is None: return None
    c=Counter(A)
    return tuple(c.f(i) for i in range(len(A)))


def decode(c):
    if c is None: return None
    if not c: return ()
    if any(type(t) is not int or t<1 for t in c): raise ValueError("digits must be positive")
    if len(c)==1: return fs(None,c[0])
    A=[fs(None,c[0]+1)[0]]+[O]*(len(c)-1)
    ctr=Counter(A)
    stream=()
    for j,v in enumerate(c):
        if j:
            if j>=len(stream):
                # Double the requested width on demand. All positive terms share prefixes.
                n*=2
                stream=fs(origin,n)
                if j>=len(stream): raise ValueError("missing column")
            A[j]=stream[j]
        d=ctr.f(j)
        if v>d: raise ValueError("nonstandard digit at column %d (maximum %d)"%(j,d))
        if v<d:
            origin=tuple(A[:j])+(ctr.pick(j,v+1),)
            n=1
            stream=fs(origin,n)
            A[j]=stream[j]
            ctr.memo[j].clear()
    return tuple(A)


def expand(c,n):
    if type(n) is not int or n<0: raise ValueError("expected a natural index")
    return counts(fs(decode(c),n))


if __name__=="__main__":
    from sys import argv
    c=None if len(argv)<2 or argv[1].upper()=="TOP" else tuple(map(int,argv[1].split(","))) if argv[1]!="0" else ()
    A=decode(c)
    for n in argv[2:]:
        if int(n)<0: raise ValueError("expected a natural index")
        A=fs(A,int(n))
    y=counts(A)
    print("TOP" if y is None else ",".join(map(str,y)) or "0")
