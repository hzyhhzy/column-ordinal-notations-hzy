"""Independent comparison of the short parameter reader with a full sample.
Run after python -B -S verify.py cases.jsonl.
"""
import json,sys
from cells import term

def run(lines):
    pure=regular=steps=0
    for line in lines:
        r=json.loads(line)
        c=r['c']
        if c is None: continue
        c=list(map(int,c))
        target=len(r['arms'])+c.count(1)==len(c)
        candidate=term(c,1)
        assert (candidate is not None)==target,(c,target)
        if not target:
            regular+=1
            continue
        pure+=1
        for n,b in r['fs']:
            assert term(c,n)==b,(c,n,b)
            steps+=1
    print(dict(pure=pure,regular=regular,steps=steps))
    assert pure>=200 and regular>=200
if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'cases.jsonl',encoding='utf-8') as f: run(f)
