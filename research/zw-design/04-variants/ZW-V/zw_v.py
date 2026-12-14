def raw(a, n):
    if a is None: return [(h, []) for h in range(1, n+1)]
    *b, (h, W) = a or [(1, [])]
    if h == 1 or n == 0: return b
    if h > 2:
        cuts = [-1] + [j for j,(_,_,m) in enumerate(W) if len(m)==j]
        for j in range(n):
            i = cuts[j] if j < len(cuts) else len(W)-1
            b.append((h-1, W))
            W = W + [(b[-1], i, range(len(W)))]
        return b
    block = [(1, [])]
    for (g,V), i, f in W:
        if i >= 0 and f[i] == i:
            p = {j if j<i else x: j for j,x in enumerate(f) if j<i or V[j][0][0]<V[i][0][0]}
            V = V + [(t,k,[p.get(x,len(V)+x) for x in m]) for t,k,m in W]
        block.append((g,V))
    return b + block*n


def key(a):
    return a is None, [t[0] for t in a or ()]

def sign(x,y): return (x>y)-(x<y)
def parts(t): return ([t],[]) if t[0] is None else t
def cmp(x,y):
    if x is None or y is None: return sign(x is None,y is None)
    for u,v in zip(x,y):
        if u[0] is v[0] is None: c=sign(key(u[1]),key(v[1]))
        else:
            a,b=parts(u)
            i,j=parts(v)
            k=cmp(a,i)
            c=cmp(b,[v]) if k<0 else cmp([u],j) if k>0 else cmp(b,j)
        if c: return c
    return sign(len(x),len(y))

def phi(a,b):
    if not b and len(a)==1 and a[0][0] is None: return a
    if len(b)==1 and cmp(parts(b[0])[0],a)>0: return b
    return [(a,b)]

one=[([],[])]
def fs(x,n,control=raw):
    if x is None: return [(None,control(None,n-1))] if n else []
    if not x: return []
    *p,(a,b)=x
    if a is None:
        if b and b[-1][0]>1: return p+[(None,control(b,n))]
        r=[(None,b[:-1])] if b else []
        for j in range(n+(not b)): r=phi(r if j else r+r,[])
        return p+r
    if b and b[-1]!=one[0]: return p+phi(a,fs(b,n,control))
    if not a: return p+(phi([],b[:-1])*(n+1) if b else [])
    r=phi(a,b[:-1]) if b else []
    if not n and b: return p+r
    if a[-1]!=one[0]: return p+phi(fs(a,n,control),r+r)
    for j in range(n+(not b)): r=phi(a[:-1],r if j else r+r)
    return p+r

def code(x,d=0,k=0):
    w=[]
    for a,b in x:
        if a is None: w += [3*k+2]+[3*h for h in key(b)[1]]
        else: w += [3*k+1]+code(a,d+1,2*d+1)+code(b,d+1,2*d+2)
    return w
