"""Read the ordinal intervals of the final column. See origins.zh-CN.md."""
from stream import decode


def brackets(a):
    if not a: raise ValueError('Need a nonempty ordinary word.')
    slots,_=decode(a)
    out=[]
    high=-1
    for slot in slots:
        t=slot.wire
        if t.base.size<=high: continue
        high=t.base.size
        j=t.pointer+1
        exact=a[-1]==t.height and len(slots)==high+1
        item=(t.height,j,t.origin,t.origin+1,exact)
        if j==0: out.append(item)
        else: out[-1]=item
    return (out[0][0] if out else a[-1]),out


if __name__=='__main__':
    d,rows=brackets([1,2,3,4,5,5,4,3,3,2])
    print("d =",d)
    for row in rows: print(row)
