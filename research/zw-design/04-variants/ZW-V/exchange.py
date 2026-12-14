"""Exact exchange on M*xi, 0 < xi < omega^omega.
For h>=5 uses r(S_h)=Gamma_{r(S_h)} and equality of r(S_h) with
Delta(S_{h+1}); see proof.zh-CN.md. GWC is included at h=5 only.
Usage: python -B -S exchange.py 6 exp 4,3,3,1,0
Or give r, d, v, g in place of exp and the actual integer code.
"""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'ZW-Delta'))
from multiples import polynomial,parse_delta,old_multiple
from polynomial_r import old_polynomial,parse_old,check_exponents
from support import G,W,one,code,text,from_code,fs
from gwc_bridge import to_g,from_g

def v_word(h,e):
    m=G(h)
    return [W(m+one*j)[0] for j in e]

def v_exp(h,x):
    m=G(h)
    out=[]
    for t in x:
        if [t]==m:out.append(0);continue
        a,b=t
        if a!=[] or b[:1]!=m or not b[1:] or b[1:]!=one*(len(b)-1):
            raise ValueError('expected a sum of M*omega^j at this seed')
        out.append(len(b)-1)
    check_exponents(out)
    return out

def convert(h,mode,inp):
    if h<5:raise ValueError('seed h >= 5 required for simultaneous comparison')
    if mode=='exp':e=list(inp)
    elif mode=='r':e=parse_old(h,inp)
    elif mode=='d':e=parse_delta(h+1,inp)
    elif mode=='v':e=v_exp(h,from_code(inp))
    elif mode=='g' and h==5:e=v_exp(h,from_g(inp))
    else:raise ValueError('expected exp, r, d, v or g (g needs h=5)')
    check_exponents(e)
    x=v_word(h,e)
    ans={'exp':e,'r':old_polynomial(h,e),'d':polynomial(h+1,e),'v':code(x)}
    if h==5:ans['g']=to_g(x)
    if ans[mode]!=inp:raise ValueError('noncanonical input')
    return ans

def test():
    from reference.gwc_phi import counts,expand
    from check_gwc import reach
    from zw_delta import fs as df,key
    from check_delta import read
    cnt=paired=0
    for n in range(1,6):
        for a in itertools.combinations_with_replacement(range(6),n):
            e=list(reversed(a))
            for h in [5,6,11]:
                v=convert(h,'exp',e)
                for key1,w in v.items():
                    if key1!='exp':assert convert(h,key1,w)==v
                if h==5:
                    assert v['g']==sum(([1,3]+[2]*j for j in e),[])
                    assert list(counts(reach(v['g'])))==v['g']
                cnt+=1
    for h in [5,6,11]:
        for j in range(1,20):
            d=read(polynomial(h+1,[j]))
            m=v_word(h,[j])
            if h==5:g=reach(to_g(m))
            for n in range(9):
                target=convert(h,'exp',[j-1]*(n+1))
                assert old_multiple(h,j-1,n+1)==target['r']
                assert code(fs(m,n))==target['v']
                if j==1:q=df(d,n-1) if n else df(df(d,0),0)
                else:q=df(df(d,n),0) if n else df(d,0)
                assert key(q)[1]==target['d']
                if h==5:assert list(counts(expand(g,n)))==target['g']
                paired+=1
    print('OK',cnt,'coefficient lists;',paired,'matched terms')
if __name__=='__main__':
    if len(sys.argv)==1:test()
    else:
        if len(sys.argv)<4:raise SystemExit('exchange.py 6 exp 4,3,3,1,0')
        h=int(sys.argv[1])
        q=[int(u) for u in ' '.join(sys.argv[3:]).replace(',',' ').split()]
        out=convert(h,sys.argv[2],q)
        print('Assuming the stated seed identifications (see proof.zh-CN.md).')
        for k,w in out.items():print(k,len(w),','.join(map(str,w)))
        print('ZW-V',text(from_code(out['v'])))
