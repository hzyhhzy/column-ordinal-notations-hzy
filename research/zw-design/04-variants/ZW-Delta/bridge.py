"""The letter map on epsilon points of ZW-r and ZW-Delta.
These functions do not recognize epsilon points. See bridge.zh-CN.md.
"""
def to_delta(word):
    a=list(word)
    if not a or a[0]!=1 or any(not isinstance(x,int) or x<1 for x in a):
        raise ValueError('expected a nonempty positive count word starting at 1')
    return [1,2]+[x+1 if x>1 else 1 for x in a[1:]]

def to_r(word):
    a=list(word)
    if a[:2]!=[1,2] or any(not isinstance(x,int) or x<1 or x==2 for x in a[2:]):
        raise ValueError('outside the image of the count substitution')
    return [1]+[x-1 if x>1 else 1 for x in a[2:]]

if __name__=='__main__':
    import sys
    args=sys.argv[1:]
    if not args or args[0] not in ('r','d'):
        raise SystemExit('Usage: python bridge.py r 1,2,3,4,5    # r or d is the source')
    a=[int(x) for x in ' '.join(args[1:]).replace(',',' ').split()]
    print(','.join(map(str,(to_delta if args[0]=='r' else to_r)(a))))
