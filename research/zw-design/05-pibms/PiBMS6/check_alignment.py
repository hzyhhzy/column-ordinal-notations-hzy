"""Test all root-3 subtrees with a bounded sum of branch numbers.
The starting edge has index >=1. Lower roots are covered by the TBMS tests.
"""
from collections import Counter
import sys,hashlib
import recursive as q
from rule import branch,child
from support import state_depth
def row_nodes(K):
    root=[[(3,[],[])]]
    stack=[((3,i),branch(root,i),i) for i in range(K,0,-1)]
    while stack:
        h,D,s=stack.pop()
        if not D:continue
        yield h,D,s
        for i in range(K-s,-1,-1):
            stack.append((child(h,i),branch(D,i),s+i))

def test(K,allterms=True):
    stat=Counter();deltas=Counter();on=Counter()
    examples={}
    H=hashlib.sha256()
    for t,(h,D,s) in enumerate(row_nodes(K),1):
        k=s+4
        x=q.endpoint(h)
        ref={}
        def nat(j):
            if j not in ref:ref[j]=q.native(x,j)
            return ref[j]
        def point(j):return q.endpoint(child(h,j))
        v=point(k)
        lo=k-s;hi=k+s+1
        while lo+1<hi:
            m=(lo+hi)//2
            if q.cmp(nat(m),v)<=0:lo=m
            else:hi=m
        d=lo-k
        assert v==nat(lo),('offset',h,d,q.text(x),q.text(v))
        assert -s<=d<=s
        deltas[d]+=1
        assert (nat(lo+1)==point(k+1) and nat(lo+4)==point(k+4)),('later',h,d)
        stat['late comparisons']+=3
        stat['nodes']+=1
        e=0
        if allterms:
            for j in range(k-1,-1,-1):
                if j+d<0 or point(j)!=nat(j+d):e=j+1;break
                stat['early matches']+=1
            on[e-s]+=1
            examples.setdefault(e-s,(h,e,d,q.text(x)[:150]))
            stat['latest start']=max(stat['latest start'],e)
            stat['largest offset']=max(stat['largest offset'],abs(d))
        H.update((repr((h,d,e))+'\n').encode('ascii'))
        if t%10000==0:print('nodes',t,stat['latest start'],max(on,default=0),flush=True)
    print(stat)
    print('shift',sorted(deltas.items()))
    print('earliest stable index minus weight, in samples',sorted(on.items()))
    for k in sorted(examples,reverse=True)[:4]:print(k,examples[k])
    print(H.hexdigest())
if __name__=='__main__':test(int(sys.argv[1]) if len(sys.argv)>1 else 6)
