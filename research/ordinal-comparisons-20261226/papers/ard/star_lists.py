"""Check actual copies of S and J, including gapped attachments and their stars.
Synthetic lists additionally test local identities, not address reachability."""
from __future__ import annotations
from argparse import ArgumentParser
from pathlib import Path
from random import Random
import json
from decor import Pattern, load, stats, step, check
from gaps import control, graft
from frozen_rows import project

d = '030120000'+'1'*11
S = load(d+'2002')
T = load(d+'200300')
J = load(d+'20030')
X = load('03011')
TOP = Pattern([[1],[0,1]])
ZERO = Pattern([[]])


def span(x):
    return len(x.rows)-1


def append(x, row, p, star=()):
    y = control(x,row,p)
    y.mask[-1] = set(star)
    return y


def start(x):
    a = len(x.rows)
    for row, p in zip(X.rows[2:],X.rows[0][1:]):
        by = lambda j: j if j<2 else j+a-2
        x = append(x,list(map(by,row[:-1])),p)
    return x,a


def record(x,a,q,tail=ZERO):
    t = len(x.rows)
    x = append(x,[0,1,a,q],3)
    x = append(x,[0,1,a,q,t],3,[t])
    return graft(x,t,tail), t


def pair(x,a,q,tail,mark=False):
    b = span(x)
    y = graft(x,q,tail)
    if mark:
        assert y.rows[b+1]==[q,b+1]
        y.rows[b+1]=[0,1,a,q,b+1]
        y.rows[0][b]=3
        v, tags = project(y,q,b)
        assert tags == {1:(0,1,a)}
        check(v,tail,'rewrite')
    return y


def move(x, start, left, right, target):
    size = span(target)
    def image(j):
        if j==0: return left
        if j==1: return right
        assert j>=start
        return j-start+size+1
    return Pattern([target.rows[0]+x.rows[0][start-1:]]
                   +target.rows[1:]+[list(map(image,r)) for r in x.rows[start:]],
                   target.mask+[set(map(image,m)) for m in x.mask[start:]])


def star_copy(x,a,q,t,n,field):
    assert n>=2 and x.mask[-1]=={t}
    y=step(x,0)
    z=y
    # y ends at t and embeds all earlier slots with their actual H-rewrites.
    for _ in range(n-1):
        z=move(y,a,q,t,z)
        q,t=span(z)+q-t,span(z)
    check(z,step(x,n),field)
    one=z.clone()
    while span(one)>span(x):
        one.cut()
    check(one,step(x,1),'one_'+field)
    return z


def personal_copy(x,root,n,field):
    y=step(x,0)
    z=y
    for _ in range(n-1):
        shift=span(z)-root+1
        def mv(j): return j if j<root else j+shift
        z=Pattern([z.rows[0]+y.rows[0][root-1:]]+z.rows[1:]
                  + [list(map(mv,r)) for r in y.rows[root:]],
                  z.mask+[set(map(mv,m)) for m in y.mask[root:]])
    check(z,step(x,n),field)


def restart(x,root,n):
    y=step(x,0)
    z=y
    for _ in range(n-1):
        z=graft(y,root,z)
    check(z,step(x,n),'restart')


def seeds():
    check(step(J,0),T,'top')
    check(step(T,0),S,'top')
    for n in range(2,35):
        restart(T,8,n)
        z=star_copy(J,2,8,10,n,'at_J')
        for j in range(n):
            b=9*(j+1)
            t=b-1
            v,tags=project(z,t,b)
            assert tags=={1: (0,1,2) if j==0 else (t-9,t-7,t-6)}
            if j==n-1:
                check(v,TOP,'chain_end')
            else:
                v2=move(T,2,0,1,TOP)
                for k in range(n-j-2):
                    v2=move(T,2,span(v2)-2,span(v2),v2)
                check(v,v2,'chain_J')


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--batch',type=int,default=130)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    seeds()
    rng=Random(843120)
    choices=[ZERO, TOP, X, S, T, J, load('0222'), load('02223'), load('030112'), load('0301122')]
    nonempty=choices[1:]
    for _ in range(args.batch):
        x=TOP
        for _ in range(rng.randint(1,2)):
            x,a=start(x)
            for _ in range(rng.randrange(4)):
                q=len(x.rows)
                x=append(x,[0,1,a],2)
                for _ in range(rng.randint(0,2)):
                    x,t=record(x,a,q,rng.choice(choices))
                x=pair(x,a,q,rng.choice(nonempty),rng.choice((True,False)))
        q=len(x.rows)
        x=append(x,[0,1,a],2)
        for _ in range(rng.randint(0,3)):
            x,t=record(x,a,q,rng.choice(choices))
        x,t=record(x,a,q)
        n=rng.randint(2,5)
        z=star_copy(x,a,q,t,n,'at_S')
        w=pair(x,a,t,TOP,True)
        restart(w,t,n)
        j=append(w,[0,1,a,q,t,t+2],4,[t+2])
        star_copy(j,a,t,t+2,n,'at_J_fixture')
        y=pair(x,a,t,rng.choice(nonempty),True)
        personal_copy(append(y,[t],1),t,n,'at_t')
        v=pair(y,a,q,rng.choice(nonempty),True)
        personal_copy(append(v,[q],1),q,n,'at_q')
        v=graft(v,a,rng.choice(choices))
        personal_copy(append(v,[a],1),a,n,'at_a')
        p,tags=project(z,q,span(x)-2)
        assert tags=={1:(0,1,a)}
        check(p,move_projected(x,a,q,n),'inner_projection')
    result=json.dumps(dict(stats),sort_keys=True,indent=2)
    print(result)
    if args.save:
        Path(__file__).with_name('star_lists-results.json').write_text(result+'\n',encoding='utf-8')


def move_projected(x,a,q,n):
    y=x.clone()
    y.cut()
    z=TOP
    for k in range(n-1):
        left=0 if k==0 else span(z)+q-span(y)
        z=move(y,a,left,span(z),z)
    return z


if __name__=='__main__':
    main()
