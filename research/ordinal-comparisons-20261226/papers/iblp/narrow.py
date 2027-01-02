"""One slot per lower Y arrow. See narrow.md."""
import check_sheet as cs
from check_sheet import ib,chain,face,pattern,Counter

def r_at(D,i,t):
    while len(D[i])>t:
        i=D[i][t]
    return i

class Narrow(cs.Layout):
    def B(self,h):return h+self.base-1
    def H(self,h):return self.B(h+2)+self.extra
    def check(self,a,ends,word):
        down,up,root=word
        assert len(down)==len(up)==len(ends)
        F=[]; inert=set()
        for j,(low,high) in enumerate(zip(down,up)):
            n=len(low)
            assert len(high)<=self.cap
            # We allow the spare point at a terminal M child to be quiet.
            g=chain(a,ends[j],self.H(n)+self.cap)
            assert not F or F[-1][-1]<g[0]
            F.append(g)
            for t,v in enumerate(g[1:],1):
                pts=a.rows[v]; L=a.rows[0][v-1]
                p=pts[-L-1]
                if t<self.base or t>self.base+n or (n==0 and t==self.base):
                    assert len(pts)-L<=2 or p<F[0][0] or p in inert or (t>1 and p==g[1]),(j,t,v,p,F,ends,down,up,pts,L)
                elif t==self.base+n:
                    r=r_at(down,j,n-1)
                    if up[r] and not any(r in ps for ps in up) and (len(pts)-L<=2 or p<F[0][0] or p in inert or (t>1 and p==g[1])):
                        continue
                    assert len(pts)-L>2,(j,t,v,p,F,ends,down,up,pts,L)
                    assert any(len(down[i])>=n-1 and F[i][t]==p and r_at(down,i,n-1)==r_at(down,j,n-1) for i in range(j)),(j,t,v,p,F,ends,down,up,pts,L)
            for t,i in enumerate(low):
                assert 0<=i<j
                face(a,F[i],g,self.base+t)
            for t,i in enumerate(high):
                assert 0<=i<j
                m=len(down[i])
                assert m<n
                b=self.base+m+1
                face(a,F[i],g[:b]+g[b+n-m:],self.H(m)+t)
            inert.update(g[1:self.base]+g[self.base+n+2:])
        return F
if __name__=='__main__':
    cs.test("02231111124",52,[1,3,8],Narrow(),[17,33,52])
    cs.test("022213200002",25,[1,3,5],Narrow(base=1),[4,12,25])
    cs.test("0222142000002",29,[1,3,7],Narrow(base=1),[4,12,29])
