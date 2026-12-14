"""Shortest descents. The output lists pairs (index, number of repeats).
Both endpoints must be ordinary digit lists, except that None denotes TOP.
"""
from stream import decode


def plan(a,b):
    if b is None:
        if a is None: return []
        raise ValueError('cannot ascend to TOP')
    changes = []
    decode(b,changes)
    end = len(b)
    answer = []

    def add(n,times=1):
        if times:
            if answer and answer[-1][0]==n:
                times += answer.pop()[1]
            answer.append((n,times))

    if a is None:
        add(changes[0][0]+1 if changes else end)
    else:
        decode(a)
        if a<b: raise ValueError('cannot ascend')
        p = 0
        while p<end and a[p]==b[p]: p+=1
        if p==end:
            add(0,len(a)-end)
            return answer
        add(0,len(a)-p-1)
        changes = [c for c in changes if c[0]>=p]
        assert changes[0][0]==p
        changes[0] = p,a[p],changes[0][2]

    for u,(p,h,width) in enumerate(changes):
        needed = (changes[u+1][0]+1 if u+1<len(changes) else end)-p
        n = (needed+width-1)//width
        add(1,h-b[p]-1)
        add(n)
        add(0,n*width-needed)
    return answer


if __name__=='__main__':
    from stream import fs
    b = [1,2,3,4,5,5,4,3,3,1,5,4,3,3,1,5,4,3,3]
    steps = plan(None,b)
    print('Shortest descent from TOP:',steps)
    a = None
    for n,repeats in steps:
        for _ in range(repeats): a = fs(a,n)
    assert a==b
