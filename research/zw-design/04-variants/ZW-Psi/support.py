"""Tools for ZW-Psi. Trusted inputs only. Python 3.10+, no dependencies."""
from zpsi import digit as raw_digit,fs,calls,one,omega

def digit(x):
    h,t=x
    if not t: return h+1
    d,r,B,K=t
    if d<=0:raise ValueError('Private index marker')
    return h+2+len(B)+len(K)+2*(d+r-2)

def counts(X):
    return None if X is None else tuple(map(digit,X))

def walk(path,X=None):
    for n in path:
        if type(n)!=int or n<0: raise ValueError(n)
        X=fs(X,n)
    return X

def read(C):
    if C is None: return None
    if not C: return ()
    if C[0]!=1 or any(type(a)!=int or a<=0 for a in C): raise ValueError(C)
    if len(C)==1: return one
    word=fs(None,C[1]//2+1)
    origin=None
    size=0
    for i,target in enumerate(C[1:],1):
        if i>=len(word) and origin is not None:
            size=min(2*size,1+(len(C)-first+stride-1)//stride)
            word=fs(origin,size)
        if i>=len(word) or target>digit(word[i]): raise ValueError((C,i+1))
        while digit(word[i])>target:
            origin=word[:i+1]
            size=1
            word=fs(origin,1)
            first=len(word)
            stride=1 if origin[-1][1] else first-len(origin)+1
    return word[:len(C)]

def case(x):
    h,t=x
    if not t:return 'tree' if h else 'one'
    d,r,B,K=t
    if d<0:return 'row'
    if d==0:return 'gamma'
    if B and B[-1]!=one[0]:return 'arg'
    if K:return 'derivative' if K[-1]==one[0] else 'index'
    return 'eps' if d==r==1 else 'iterate' if r>1 else 'diagonal'

def view(X):
    if X is None: return 'TOP'
    return ','.join(map(str,counts(X))) or '0'

def words(width,seed):
    """All nonempty words through seed S_seed of length up to width."""
    def visit(prefix,stream):
        j=len(prefix)
        while j<len(stream):
            x=stream[j]
            Y=prefix+(x,)
            yield Y
            if len(Y)<width: yield from visit(Y,stream)
            if x==one[0]: break
            stream=fs(Y,width-j)
    if width:
        yield one
        if width>1: yield from visit(one,fs(None,seed))

def records(X):
    """Canonical graph signature. Absolute object addresses stay internal."""
    batches,states,terms,words={},{},{},{}
    sr,tr,wr={},{},{}
    def state(A,V,W):
        key=(id(A),id(V),id(W))
        if key in sr:return sr[key]
        env=[]
        for a,p,l,s,f in W:
            group=batches.setdefault(id(p),len(batches))
            env.append((group,state(a,p,l),s,f))
        obj=(word(A),tuple(V),tuple(env))
        sr[key]=states.setdefault(obj,len(states))
        return sr[key]
    def term(t):
        if not t: return -1
        if id(t) in tr:return tr[id(t)]
        d,r,B,K=t
        if d<0:obj=d,r,state(*K)
        else:obj=d,r,word(B),word(K)
        tr[id(t)]=terms.setdefault(obj,len(terms))
        return tr[id(t)]
    def word(x):
        if id(x) not in wr:wr[id(x)]=words.setdefault(tuple((h,term(t)) for h,t in x),len(words))
        return wr[id(x)]
    root=word(X)
    return root,tuple(states),tuple(terms),tuple(words)

if __name__=='__main__':
    import sys
    args=sys.argv[1:]
    if len(args)==1 and args[0].lower() in ('top','0','1'):
        Y={'top':None,'0':(),'1':one}[args[0].lower()]
    elif args and ',' in args[0]: Y=walk(list(map(int,args[1:])),read(tuple(map(int,args[0].split(',')))))
    else: Y=walk(list(map(int,args)) or [3,1])
    print(view(Y))
    for n in range(6): print(f'[{n}]',view(fs(Y,n)))
