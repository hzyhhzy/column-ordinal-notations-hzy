"""ZW-h with a single signed integer list for each column."""
def fs(a, n):
    if a is None: return [(h, []) for h in range(1, n+1)]
    *b, (h,q) = a or [(1, [])]
    if h == 1 or n == 0: return b
    if h > 2: return b + [(h-1, q+[h-1]*j) for j in range(n)]

    tables, cuts = [[]], []
    for t,c in enumerate(q):
        W = tables[t]
        if c > 0:
            i = cuts[-1]+1 if t and q[t-1]==c else -1
            tables.append(W + [(t,range(len(W)))])
        else:
            s,f = W[~c]
            V,i = tables[s],cuts[s]
            p = {r if r<i else x:r for r,x in enumerate(f) if r<i or q[V[r][0]]<q[V[i][0]]}
            tables.append(V + [(k,[p.get(x,len(V)+x) for x in m]) for k,m in W])
        cuts.append(i)
    block = [(1, [])]
    for j,(s,f) in enumerate(tables[-1]):
        V,i = tables[s],cuts[s]
        live = i>=0 and f[i]==i==len(tables[V[i][0]])
        block.append((q[s], q+[~j] if live else q[:s]))
    return b + block*n
