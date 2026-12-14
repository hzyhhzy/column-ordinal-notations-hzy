"""Exact steps and output length through the first final 1 in ZW-r.

Pass one positive index or a dict mapping each used height to a positive
index. The input is the ordinary digit word. No descent is simulated.
"""
from stream import decode, flatten, Slot, image


def skeleton(a):
    if not a or a[-1]==1: return []
    rows,log=decode(a)
    chain=[(a[-1],len(rows))]
    while rows:
        slot=rows[-1]
        g,V,i,_=slot.wire
        if i>=0 and image(slot,len(rows)-1,log)[i]==i:
            chain.append((g,V.size+len(rows)))
        chain.append((g,V.size))
        rows=[Slot(wire,path,len(log)) for wire,path in flatten(V)]
    return chain


def first(a,indices):
    if not a: raise ValueError("The empty word has no last digit.")
    if a[-1]==1:
        decode(a)
        return 0,len(a)
    path=skeleton(a)
    D=max(h for h,L in path)
    steps=[0]*(D+1)
    growth=[None]*(D+1)
    for h in range(2,D+1):
        n=indices if type(indices) is int else indices[h]
        if type(n) is not int or n<1: raise ValueError(n)
        if h==2:
            t,r,s=1,n,n-1
        else:
            p,q,z=(1,1,0) if n==1 else (2*n-2,3*n-4,n*(3*n-5)//2)
            t=1+p*t
            r,s=q*r,n-1+p*s+z*r
        steps[h]=t
        growth[h]=(r,s)
    return (sum(steps[h] for h,L in path),
            len(a)+sum(growth[h][0]*L+growth[h][1] for h,L in path))


if __name__=="__main__":
    print("S5, constant indices")
    for n in range(1,8):
        print(n,first([1,2,3,4,5],n))
    print("S6, index = height",first([1,2,3,4,5,6],{h:h for h in range(2,7)}))
