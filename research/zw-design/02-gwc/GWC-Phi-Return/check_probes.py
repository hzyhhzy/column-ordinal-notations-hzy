"""Two explicit paths inside Phi(3) that tell adjacent parameters apart."""
from time import monotonic
from gwc_phi import counts, expand, offers, via


def probe(kind,k):
    """From T=A[3][1]. The last [1] will separate k from k+1."""
    assert kind in ('row','strength') and k>=2
    first=(2,1,1,0)+((0,) if kind=='strength' else ())
    middle=(1,1,0,0)+((0,) if kind=='strength' else ())
    end=(1,1,0,0)
    w=(3,2,2,1,1,0)
    for i in range(1,k):
        w+=first+middle*(i-1)+end
    return w+first+(1,1)


def run(d,r,kind,k,stop):
    A=via(d+2,r+1,3,1)
    w=probe(kind,k)
    assert len(w)==(2*k*k+2*k+8 if kind=='row' else (5*k*k+3*k+18)//2)
    sizes=[]
    tests=0
    for n in w:
        if len(A)>2200 or len(A[-1].slots)>36000 or monotonic()>stop:
            raise RuntimeError("size/time limit")
        if n and A[-1].r and not A[-1].a:
            tests+=1
            assert len(A[-1].wires)==2
            assert 2<=len(offers(A,A[-1]))<=4
        b=len(A)
        A=expand(A,n)
        sizes.append(len(A)-b+1)
    assert tests==k*(k+1)//2+2
    return sizes,counts(A)[r+1:]


def test(N):
    stop=monotonic()+60
    actions=cases=0
    for kind in ('row','strength'):
        for k in range(2,(min(N,10) if kind=='row' else N)+1):
            cases2=([(k,1),(k+1,1),(k+5,1)] if kind=='row'
                    else [(2,k-1),(2,k),(2,k+4)])
            (u,s),(v,t),(w,z)=[run(d,r,kind,k,stop) for d,r in cases2]
            assert u[:-1]==v[:-1] and (u[-1],v[-1])==(4,5)
            assert v==w and s==t[:-1] and t==z
            cases+=1
            actions+=3*len(u)
    print(dict(tests=cases,actions=actions,max_row=min(N,10),max_strength=N))
    for kind in ('row','strength'):
        print(kind,''.join(f'[{n}]' for n in probe(kind,2)))


if __name__=='__main__':
    test(16)
