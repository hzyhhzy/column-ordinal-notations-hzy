"""Simulate paths to individual columns with only the first return block.
The digit substitution and full projection are tested. The ordinal
inequalities and epsilon equality are mathematical, not bounded tests.
"""
from bridge import to_delta,to_r
from check_delta import ordinary,project,same,read
from zw_delta import fs,key
from collections import Counter
import random,sys,time

def digits(z):return [h for h,w in z]

def replay(a,d,steps,stats,oracle=ordinary):
    assert len(a)+1==len(d)
    assert key(d)[1]==to_delta(digits(a))
    assert to_r(key(d)[1])==digits(a)
    assert all(p<0 for h,w,p in d)
    assert all(h!=2 for h,w,p in d[2:])
    assert len(d)>2 and a[-1][0]>=1
    p=project(d)
    seen=set()
    for x,y in zip(a[1:],p[2:]):same(x,y,seen)
    assert read(key(d)[1])==d
    stats['words']+=1
    stats['maxw']=max(stats['maxw'],len(d))
    if not steps:return
    h,w=a[-1]
    if h<2:return
    mode,count=steps[0]
    if h==2:
        assert mode=='r' and 0<count<=len(w)+1
        a2=oracle(a,1)[:len(a)-1+count]
        d2=fs(fs(d,1),1)[:len(d)-1+count]
        stats['returns']+=1
        if count>1:
            t,i,f=w[count-2]
            if i>=0 and f[i]==i:stats['live']+=1
    else:
        assert mode=='g'
        a2=oracle(a,count)
        d2=fs(d,count)
        stats['growth']+=1
    replay(a2,d2,steps[1:],stats,oracle)

def main():
    oracle=ordinary
    if len(sys.argv)>1:
        sys.path.insert(0,sys.argv[1])
        from zwr import fs as oracle
    rng=random.Random(2071)
    stats=Counter()
    limit=time.monotonic()+100
    for _ in range(2200):
        cap=rng.randint(3,10)
        a=[(i,[]) for i in range(1,cap+1)]
        b=a
        steps=[]
        for j in range(rng.randrange(3,16)):
            h,w=b[-1]
            if h==1 or len(b)>45:break
            if h>2:
                k=rng.choice([1,1,1,2,3,4,5,7])
                steps.append(('g',k))
                b=oracle(b,k)
            else:
                k=rng.randrange(2,len(w)+2) if w else 1
                b=oracle(b,1)[:len(b)-1+k]
                steps.append(('r',k))
        replay(a,fs(None,cap+1),steps,stats,oracle)
        assert time.monotonic()<limit
    assert stats['live']>200
    print('first-block lifts',dict(stats))
if __name__=='__main__':main()
