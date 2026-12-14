"""Check internal words, every link in the crossing proof and Veblen arithmetic."""
from collections import Counter
from support import counts,fs,one,read,records,walk
from zpsi import step
from veblen import cmp,gen,value,fmt,context,head,bound

def check(w=9,n=5):
    stat=Counter()
    seen=set()
    def must(condition,*values):
        if not condition:
            print('in',counts(root))
            raise AssertionError(tuple(fmt(a) for a in values))
    def passes(t,b):
        stat['pairs']+=1
        while True:
            stat['links']+=1
            x=head(t)
            S=fs(((0,t),),1)
            a=value(S)
            must(cmp(b,a)<0 and cmp(a,x)<0,b,a,x)
            for h,u in S:
                v=head(u)
                if cmp(v,b)>=0:break
            else:raise AssertionError('No crossing')
            if v==b:return
            t=u
    def forest(X):
        if not X:return
        key=records(X)
        if key in seen:return
        seen.add(key)
        stat['forests']+=1
        if X[-1]!=one[0]:
            c,e=context(X)
            stat['layers']+=c
            stat['equal unit']+=e
            b=value(X[:-1])
            a=value(X)
            for k in (1,2,n):
                y=value(fs(X,k))
                must(cmp(b,y)<0 and cmp(y,a)<0,b,y,a)
                b=y
        forest(X[:-1])
        t=X[-1][1]
        if not t:return
        z=()
        for u in step(t,n):
            x=head(u)
            if z and cmp(x,z)>0:passes(u,z)
            z=x
        d,r,B,K=t
        if d<0:
            stat['rows']+=1
            forest(K[0])
        else:
            if d==r==0:stat['Gamma']+=1
            forest(B)
            forest(K)
    for root in gen(w,bound):
        if root[-1][1]:
            forest(root[-1][1][3])
            forest(root[-1][1][2])
    print("exhausted",w,dict(stat),flush=True)
    for p in ([1,3,6,8],bound):
        for i in (1,2,4,8,9):
            print("stress",p,i,stat["forests"],flush=True)
            for j in (1,2,3):
                for q in ([],[0],[1],[1,1],[1,1,1,0],[1,1,1,0,1],[2,1,0]):
                    root=walk([i,j]+q,read(tuple(p)))
                    if root[-1][1]:forest(root[-1][1][3])
    print('internal',w,n,dict(stat))

if __name__=='__main__':
    import sys
    check(*map(int,sys.argv[1:]))
