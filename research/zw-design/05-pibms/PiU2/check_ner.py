"""Run python -B check_ner.py, then node check_ner.cjs.
The digest is produced only by the independent list-based rule.py."""
import sys,hashlib,json
import rule
assert __debug__
def label(A):
    if A is None:return 'TOP'
    digits=[]
    for x in A:
        d=0
        while x is not None:
            d+=1
            x=rule.step(x,0)
        digits.append(str(d))
    return ','.join(digits) or '0'

H=hashlib.sha256()
tested=0
seen=set()
def check(A):
    global tested
    a=label(A)
    seen.add(a)
    T=[label(rule.fs(A,i)) for i in range(6)]
    H.update((' '.join([a]+T)+'\n').encode())
    tested+=1
def visit(A,k):
    check(A)
    if k:
        for i in range(4):
            visit(rule.fs(A,i),k-1)
visit(None,0)
for j in range(1,8):visit(rule.fs(None,j),4)
for path in ['355','455','535','654','754','62222','44333','53423','63222','73223','433422','65511','92332','5222222','423333','322231']:
    A=None
    for i in path:A=rule.fs(A,int(i))
    check(A)
result={'tests':tested,'distinct':len(seen),'digest':H.hexdigest()}
print(json.dumps(result),flush=True)
