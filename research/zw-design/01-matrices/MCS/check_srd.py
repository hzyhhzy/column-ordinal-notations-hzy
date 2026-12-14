"""Bounded audit of the SRD->MCS embedding, using both actual kernels."""
from collections import deque
import json
import time
from pathlib import Path
from srd_embedding import ROOT, SRD_DIR, advance, canonical_path, decode, embed, mcs, prepare, srpd


def verify():
    deadline = time.monotonic()+18
    example = json.loads((SRD_DIR/"fixtures/completion-counterexample.json").read_text(encoding="utf-8"))
    trace = []
    def replay(graph, host, n, steps, cap):
        goal = prepare(host) if n else None
        if goal is not None:
            width = len(host)
            while host != goal:
                if len(steps) >= cap:
                    return None
                assert time.monotonic()<deadline and len(host)<80
                host = mcs.fs(host,1)
                steps.append(1)
                while len(host)>width:
                    steps.append(0)
                    host=mcs.fs(host,0)
                assert sum(map(len,host))<20000
        steps.append(n if goal is not None else 0)
        y = mcs.fs(host,steps[-1])
        assert decode(y)==srpd.expand(graph,n)
        return y

    a, x = srpd.INITIAL, ROOT
    for n in example["path"]+[1]:
        steps=[]
        y=replay(a,x,n,steps,5000)
        assert y==advance(x,n)
        a,x=srpd.expand(a,n),y
        trace.append({"index":n, "SRD":a, "MCS":mcs.show(x), "indices":steps})
    assert trace[-2]["SRD"]==example["graph"] and trace[-1]["SRD"][-1]==[6]*6
    dest=Path(__file__).with_name("srd-insertion.json")
    dest.write_text(json.dumps({"start":"P1","steps":trace},ensure_ascii=False,indent=1)+"\n", encoding="utf-8")
    print("Insertion example. Primitive moves:",sum(len(t["indices"]) for t in trace))

    q=deque([srpd.INITIAL]+[srpd.expand(srpd.INITIAL,n) for n in range(12)])
    q.append(example["graph"])
    seen={}
    transitions=actual=insertions=donors=0
    while q and len(seen)<2200:
        a=q.popleft()
        k=tuple(map(tuple,a))
        if k in seen:
            continue
        assert time.monotonic()<deadline
        x=embed(a)
        assert len(x)==len(a)+1 and decode(x)==a
        seen[k]=mcs.key(x)
        if not a: continue
        previous=()
        cut=prepare(x)
        primitive = replay(a,x,1,[],75)
        if primitive is not None:
            assert primitive==advance(x,1)
            actual+=1
        for n in range(4):
            b=srpd.expand(a,n)
            y=advance(x,n)
            assert decode(y)==b and mcs.key(y)<mcs.key(x)
            assert y[:len(previous)]==previous
            previous=y
            if cut and n and a!=srpd.INITIAL:
                c=a[-1][-1]
                insertions+=int(any(len(w)>c for w in a[c:-1]))
                donors+=int(len(a[c-1])>=len(a[-1]))
            if n<=2 and len(b)<=12 and len(q)<15000:
                q.append(b)
            transitions+=1
    keys=sorted(seen)
    assert all(seen[u]<seen[v] for u,v in zip(keys,keys[1:]))
    print("Canonical images, transitions, [1] primitive checks, insertions, donor tails:",
          len(keys),transitions,actual,insertions,donors)
    assert insertions>0 and donors>0


if __name__=="__main__":
    verify()
