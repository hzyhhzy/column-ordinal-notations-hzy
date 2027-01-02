"""Native replays for fixed-joins.md. Compare point lists and periods.
The native oracle keeps its own history of stars for the duration of a run.
"""
from random import Random
from collections import Counter
import sys
from check_021 import native
from itertools import accumulate

stats=Counter()
Q='022200'
def get(s):return native.reconstruct_pattern_list(list(map(int,s)),True)[1][-1]
def press(a,n):
    stats['steps']+=1
    b,m=native._apply_number(a,n,True)
    assert not n or a.is_succ() or a.is_zero() or m==n
    return b
def size(a):return len(a.rows[0])
def strip(a,k=1):
    b=a.clone()
    for _ in range(k):assert b.cut()
    return b
def pivot(a):return a.rows[-1][-a.rows[0][-1]-1]
def write(g,step,r,mark):
    g.rows[0].append(step);g.rows.append(r);g.mask.append(mark)
    return g
def paste(a,b,c=1,root=0):
    v=a.clone()
    d=size(a)+1-c
    def f(x):return x+d if x>=c else x if x else root
    for i in range(c,1+size(b)):
        write(v,b.rows[0][i-1],list(map(f,b.rows[i])),set(map(f,b.mask[i])))
    return v
def ok(a,b):
    assert a.rows==b.rows,(a.rows,b.rows)
    stats['verified']+=1
def Qtest(m):
    p=get('0221')
    for j,tail in [(15,[0]),(14,[1]),(13,[0,1]),(12,[2]),(11,[0,1,2])]:
        q=get(Q+'1'*j)
        assert q.rows[-1]==tail+[9]
        assert q.rows[0][-1]==(2 if j==11 else 1)
        ok(strip(q),p)
        v=p
        for k in range(1,m+1):
            if j==14:v=paste(v,p)
            if j==13:v=paste(p,v,root=1)
            if j==12:v=paste(v,p,2)
            if j==11:v=paste(p,v,root=2)
            ok(press(q,k+1),v)
def local_test(rng,k):
    p=get('0221')
    for y in (1,2):
        root=get(Q+'1'*(15-2*y))
        for i in range(k):
            n=rng.randint(1,5)
            a=press(root,n+1)
            w=p if n==1 else press(root,n)
            if i%2:
                while not w.is_succ() and size(w)>1:
                    w=strip(w);a=strip(a)
            for _ in range(15):
                ok(a,paste(p,w,root=y))
                if w.is_zero():break
                h=rng.choice([0,0,1,1,1,2,2,3]) if size(w)<80 else 0
                if pivot(w)==0:
                    stats['root'+str(y)]+=1
                    v=strip(a)
                    for q in range(1,rng.randint(2,5)):
                        v=paste(v,strip(a),c=y)
                        ok(press(a,q+1),v)
                    h=0
                else:stats['inner'+str(y)]+=1
                w=press(w,h)
                a=press(a,h)
def decorated(g,marks):
    addr=[0]+list(accumulate(size(marks[i]) if i in marks else 1 for i in range(1,size(g)+1)))
    name=[0]+[v+1 for v in addr[:-1]]
    a=native.Pattern([[]])
    for i in range(1,size(g)+1):
        pts=[name[x] for x in g.rows[i]]
        if i not in marks:write(a,g.rows[0][i-1],pts,set())
        else:
            assert len(pts)==2 and size(marks[i])
            a=paste(a,marks[i],root=pts[0])
    return a
def ordinary(g,marks,n):
    # Identify families by their first row during the completion scan.
    # Compare against a separately updated physical oracle after each move.
    u=size(g)
    if not n or g.is_succ():
        return strip(g),{i:w for i,w in marks.items() if i<u}
    b=press(g,n)
    p=pivot(g)
    if n==1:
        if p in marks:stats['unit_crop']+=1
        return b,{i:w for i,w in marks.items() if i<u}
    raw=g
    ids=list(range(u+1))
    for _ in range(n-1):
        k=pivot(raw)
        ids=ids[:-1]+ids[k:]
        raw=native._copy_full(raw)
    raw.cut();ids.pop()
    rec={};q={}
    for i in range(1,u):
        if i in marks:q[i]=marks[i]
    r=u
    for i in ids[u:]:
        native._mark_completion(raw,r,rec)
        h=native._native_completion(raw,r,rec)
        if h:stats['grown']+=h
        if i in marks:
            assert not h
            stats['packets_copied']+=1
            q[r]=marks[i]
        r+=h+1
    ok(raw,b)
    return b,q
def step(g,marks,n):
    u=size(g)
    if u in marks:
        w=marks[u];y=g.rows[u][0]
        if not n or pivot(w) or not y:
            t=press(w,n)
            if t.is_zero():
                marks.pop(u)
                return strip(g),marks
            stats['inside']+=1
            marks[u]=t
            return g,marks
        stats['expose']+=1
        marks.pop(u)
        if size(w)>1:
            stats['split']+=1
            marks[u]=strip(w)
            write(g,1,[y,u+1],set())
    return ordinary(g,marks,n)
def trial(h,k,path):
    p=get('0221')
    v=get(Q+'1'*12)
    a=press(v,h+1)
    base=p if h==1 else press(v,h)
    ok(a,paste(base,p,c=2))
    a=press(a,k+1) if k else strip(a)
    g=press(p,k+1) if k else strip(p)
    marks={1+7*i:base for i in range(k+1)}
    ok(a,decorated(g,marks))
    used=[]
    try:
        for n in path:
            if a.is_zero():break
            if size(a)>330:n=0
            used.append(n)
            a=press(a,n)
            g,marks=step(g,marks,n)
            ok(a,decorated(g,marks))
            stats['deco']+=1
    except Exception:
        print('error at',h,k,used)
        raise
def main(k):
    Qtest(12)
    rng=Random(402501)
    local_test(rng,k)
    for h in [1,2,3]:
        for j in [1,2,3]:
            # Truncate the end of the rightmost packet to (a local successor)
            # before duplicating its whole predecessor with a positive root cut.
            for d in [6,7,10]:
                trial(h,j,[0]*d+[2,1,2,2,1,2])
            trial(h,j,[0]*6+[1,1,1,2,3])
            for m in [1,2,3]:
                a=press(get(Q+'1'*12),h) if h>1 else get('0221')
                w=strip(a,h-1)
                t=0
                while not w.is_succ():
                    w=press(w,1);t+=1
                    assert t<100
                trial(h,j,[0]*(6+h-1)+[1]*t+[m,0,0,1,2,1,2])
    for _ in range(k):
        trial(rng.randint(1,4),rng.randint(0,3),[rng.choice([0,0,0,0,0,1,1,2,2,3]) for _ in range(35)])
    print(stats)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 100)
