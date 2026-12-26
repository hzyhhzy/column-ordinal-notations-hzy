"""Search the one-slot certificates in native descendants."""
import check_sheet as cs
from narrow import Narrow,pattern,ib,chain
from collections import Counter, defaultdict
import sys, time

def gaps(a,v):
    pts=a.rows[v];l=a.rows[0][v-1]
    k=len(pts)-l-1
    if k<2 or l<k+2:return
    x=a.rows[v][-2]
    if x==0:return
    prev=a.rows[x][-2]
    if pts[-3]==prev:return
    f=pts[:k+2]
    g=pts[l:-2]+[prev,x,v]
    if g[0]<=f[-1]:return
    if chain(a,v,k+1)!=g:return
    if chain(a,f[-1],k+1)!=f:return
    yield f,g,k
def basic(a,verbose=False):
    for v in range(5,len(a.rows)):
        yield from gaps(a,v)
def check(w,a,y,verbose=False):
    cols=defaultdict(list)
    for j in range(2,len(a.rows)):
        cols[a.rows[j][-2]].append(j)
    for g,h,k in basic(a):
        if k<4:continue
        s=k-3
        for f,t,_ in gaps(a,g[-2]):
            if t!=g[:-1]:continue
            if verbose:print("triple",w,f,g,h)
            for z in cols[h[-1]]:
                try:
                    N=Narrow(base=s)
                    N.check(a,[f[-1],g[-1],z],[[[],[0],[1,1]],[[],[0],[1]],None])
                except (IndexError,AssertionError):continue
                yield [f[-1],g[-1],z],s
def vtest(a,f,g,s):
    try:cs.face(a,f,g,s);return True
    except AssertionError:return False

def visit(a,w,n,H):
    if n<0 or len(a.rows)>H:return
    yield a,w
    if n and len(a.rows)>6:
        for d in '1234':
            try:b=ib._apply_number(a,int(d),True)[0]
            except Exception:continue
            yield from visit(b,w+d,n-1,H)
def search(n,H):
    seen=set();s=time.time()
    for a,w in visit(pattern("0222"),"0222",n,H):
        sig=tuple(map(tuple,a.rows))
        if sig in seen:continue
        seen.add(sig)
        for r in check(w,a,1):
            print("TWIN",w,r,len(a.rows)-1);return
    print("search complete",len(seen),round(time.time()-s,1))
if __name__=='__main__':search(7,105)
