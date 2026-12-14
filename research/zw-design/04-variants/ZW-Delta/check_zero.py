"""The projected growth recurrence and first-block returns of ZW-Delta0."""
from check_s5 import state,records,exponent,grow,back
from check_landmarks import inspect
from zw_delta0 import fs,key
import time

def seeds(n):
    a=[]
    for p in range(n+1):
        a.append(state(3,p,((0,a[j+1]) for j in range(p-1))))
    return a

def run():
    a=seeds(24)
    total=0
    for p,t in enumerate(a):
        b=fs(fs(None,5),p+1)
        assert inspect(b)==t
        assert exponent(t)==(max(1,p),0)
        assert len(b)==5+p and key(b)[1]==[1,2,3]+[4]*(p+2)
        for k,u in enumerate(grow(t)):
            total+=1
            c=fs(b,k+1)
            assert inspect(c)==u
            assert exponent(u)==(max(0,p-1),2*max(1,k)-(p<2))
            if p<2:continue
            old=c[-1][1]
            I=exponent(u)
            d=fs(fs(c,1),1)
            act=[]
            for j,(src,i,f) in enumerate(old):
                if i>=0 and f[i]==i:
                    v=inspect(c[:src+1])
                    u1=back(u,i,v)
                    v1=inspect(d[:len(c)+j+1])
                    assert u1==v1
                    act.append((j,exponent(u1)))
            assert max(v for j,v in act)==(p-1,I[1]-2)
            assert act[-1][0]==len(old)-1-(k==1)
            assert act[-1][1]==(p-1,I[1]-2)
    s=fs(fs(fs(fs(None,5),4),3),1)
    print('A',key(s)[1],key(fs(s,2))[1])
    for n in (2,3,4,12,505,516):
        p=fs(fs(None,5),n+1)
        assert len(p)==n+5 and key(p)[1]==[1,2,3]+[4]*(n+2)
        assert all(i==(0 if j else -1) for j,(_,i,_) in enumerate(p[-1][1]))
    print('checked seed parameters 0..24, growth records',total)
if __name__=='__main__':run()
