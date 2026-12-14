"""Standalone ZW-s on digit lists. Linear input + output time on a word RAM."""
from collections import namedtuple

# A branch is either an append (right = new wire) or a join under a move.
Table = namedtuple("Table", "size left right move")
Wire = namedtuple("Wire", "height base pointer origin")
Slot = namedtuple("Slot", "wire path since")
empty = Table(0,None,None,None)


def flatten(V):
    # Paths share their tails. Their head is the earliest transport to apply.
    out, stack = [], [(V,None)]
    while stack:
        t,path = stack.pop()
        if isinstance(t,Wire):
            out.append((t,path))
        elif t.size:
            stack.append((t.right,(t.move,path) if t.move else path))
            stack.append((t.left,path))
    return out


def image(slot, r, log):
    # Track the inverse. Untouched coordinates already have their final address.
    wire,path,since = slot
    moves = []
    while path:
        move,path = path
        moves.append(move)
    moves.extend(log[since:])
    m = wire.base.size
    offset = r-m
    inv = [-1]*offset + list(range(m))
    for shift,pairs in moves:
        after = offset-shift
        for x,j in pairs:
            if x+offset < r:
                inv[after+j],inv[offset+x] = inv[offset+x],-1
        offset = after
    assert offset==0
    f = [0]*m
    for x,j in enumerate(inv):
        if j>=0: f[j]=x
    return f


def transfer(slot, r, prefix, log):
    h,V,i,_ = slot.wire
    if not V.size: return None
    pivot = prefix[i][0]
    if pivot.base.size!=i or pivot.pointer>=h: return None
    f = image(slot,r,log)
    if f[i]!=i: return None
    pairs = [(j if j<i else x,j) for j,x in enumerate(f)
             if j<i or prefix[j][0].pointer>pivot.pointer]
    return V.size,pairs


def decode(a, changes=None):
    w = len(a)
    slots, lo, log = [None]*(2*w), w, []
    W,d,start = empty,0,-1
    for k,x in enumerate(a):
        if type(x) is not int or x<1: raise ValueError(a)
        j = k-start-1
        if not d:
            h = k+1
        elif d>1:
            h = d
            wire = Wire(h,W,j if j<L else 0,k-1)
            slots[lo+W.size] = Slot(wire,None,len(log))
            W = Table(W.size+1,W,wire,None)
        else:
            r = j % (W.size+1)
            if r==W.size:
                if x!=1: raise ValueError(a)
                continue
            slot = slots[lo+r]
            h,V,_,_ = slot.wire
            if x==h and k+1<w: continue
            prefix = flatten(V)
            move = transfer(slot,r,prefix,log)
            if move:
                log.append(move)
                lo -= V.size
                W = Table(V.size+W.size,V,W,move)
            else:
                lo,W = w,V
            for t,(wire,path) in enumerate(prefix):
                slots[lo+t] = Slot(wire,path,len(log))
        if x>h: raise ValueError(a)
        if x<h:
            d,start,L = x,k,W.size
            if changes is not None:
                changes.append((k,h,L+1 if x==1 else 1))
    if not w or a[-1]==1: return [],log
    return slots[lo:lo+W.size],log


def fs(a,n):
    if type(n) is not int or n<0: raise ValueError(n)
    if a is None: return list(range(1,n+1))
    W,_ = decode(a)
    if not a or a[-1]==1 or not n: return a[:-1]
    block = [a[-1]-1] if a[-1]>2 else [1]+[s.wire.height for s in W]
    return a[:-1]+block*n
