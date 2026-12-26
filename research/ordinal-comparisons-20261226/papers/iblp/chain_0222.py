"""Read every finite one-arrow tower Y(1,3,9)[n] inside 0222."""
from narrow import Narrow
from check_sheet import profiles
from check_0221 import pattern,turn,trim,top,expose,activate,ST,Counter,random
import sys

def pack(x):
    # x=n+1 is the last column. The first marker stays intact.
    s=turn(pattern('0222'),x+1)
    h=11
    ends=[4]
    for j in range(1,x+1):
        assert s.rows[h]==[h-2,h-1,h]
        u=top(s)
        s=turn(expose(s,h),2)
        trim(s,u)
        tr=[h]+([h+2*(j+1)+3] if j<x else [])
        s,new=activate(s,tr)
        ends.append(new[0])
        if j<x:h=new[1]
    trim(s,ends[-1])
    return s,ends

def main(m):
    rng=random.Random(4003)
    for x in range(2,m+1):
        s,e=pack(x)
        word=[(j+2)*2**(j-1) if j else 1 for j in range(x+1)]
        paths=[[1]*14,[2,1,2,1,0,2],[3,0,1,2,1,0]]
        paths+=[[rng.choice((0,1,1,1,2,2,3)) for j in range(9)] for _ in range(10)]
        W=profiles(word,paths)
        assert W[0][0][:2]==[[[]]+[[j-1]*j for j in range(1,x+1)],[[]]+[[j-1] for j in range(1,x+1)]]
        layout=Narrow(base=1)
        T=layout.check(s,e,W[0][0])
        ST['seed']+=1
        if x==2:print(T)
        for path,words in zip(paths,W):
            a,E=s,e
            for k,g in enumerate(words):
                layout.check(a,E,g)
                ST['read']+=1
                if k+1>=len(words) or top(a)>=600:break
                a,E=layout.step(a,E,g,path[k],ST)
    print(ST)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 6)
