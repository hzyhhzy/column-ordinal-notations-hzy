"""iBLP. Row zero lists the step lengths. Each mask contains marked entries."""


class Pattern:

    def __init__(self, rows, mask=None):
        self.rows = [list(r) for r in rows]
        self.mask = [set() for _ in self.rows] if mask is None else [set(s) for s in mask]
        if self.mask:
            self.mask[0] = set()

    def clone(self):
        return Pattern(self.rows, self.mask)

    def is_zero(self):
        return len(self.rows) == 1 and not self.rows[0]

    def is_succ(self):
        return (not self.is_zero()) and len(self.rows[-1]) == 2 and self.rows[-1][0] == 0

    def cut(self):
        if not self.is_zero():
            self.rows[0].pop()
            self.rows.pop()
            self.mask.pop()


initial_rows = [
    [1, 1, 2, 2, 2],
    [0, 1],
    [0, 1, 2],
    [0, 1, 2, 3],
    [0, 1, 2, 3, 4],
    [2, 3, 4, 5],
]
initial_mask = [set() for _ in initial_rows]
initial_mask[4] = {3}


def limit(n): return expand(Pattern(initial_rows, initial_mask), n)


def kind(A):
    if A.is_zero(): return "zero"
    return "successor" if A.is_succ() else "limit"


def pred(A):
    B = A.clone()
    B.cut()
    return B


def expand(A, n):
    r = len(A.rows) - 1
    if not n or A.is_zero() or A.is_succ():
        return pred(A)
    try:
        B = copy_rows(A, first_only=(n == 1))
    except ValueError:
        return pred(A)
    if n == 1:
        for _ in range(_native_completion(B, r, {})):
            B.cut()
        return B
    for _ in range(n - 2):
        B = copy_rows(B)
    B.cut()
    record = {}
    while r < len(B.rows):
        _mark_completion(B, r, record)
        r += 1 + _native_completion(B, r, record)
    return B


def copy_rows(A, first_only=False):
    f, n, base, last, L, p, a = _f(A)
    B = A.clone()
    B.cut()
    for i in range(p, p + 1 if first_only else n + 1):
        row = set(map(f, A.rows[i]))
        pre = {f(x): x for x in A.mask[i]}
        if None in row or None in pre:
            raise ValueError("undefined copy")
        row = sorted(row)
        marks = _copy_mark_filter(
            A, p, a, last, L, i, base[i - 1], A.rows[i], row, set(pre), pre
        )
        B.rows[0].append(base[i - 1])
        B.rows.append(row)
        B.mask.append(marks)
    return B


def _find(a, x):
    return a.index(x) if x in a else -1


def _tr(pat: Pattern, i: int, k1: int):
    L = pat.rows[0][i - 1]
    row = pat.rows[i]
    if k1 <= L:
        return None
    j = row[k1 - 1]
    thr = row[k1 - L - 1]
    seq, cur = [j], j
    while cur > thr:
        if cur <= 0 or cur >= len(pat.rows):
            return None
        Lc = pat.rows[0][cur - 1]
        rc = pat.rows[cur]
        if len(rc) < Lc + 1:
            return None
        cur = rc[-Lc - 1]
        seq.append(cur)
    return seq if cur == thr else None


def _f(A: Pattern):
    n = len(A.rows) - 1
    base, last = A.rows[0], A.rows[n]
    Ln = base[n - 1]
    pn = last[-Ln - 1]
    a1 = last[0]

    def f(x):
        if x < a1:
            return x
        if x >= pn:
            return x + (n - pn)
        i = _find(last, x)
        if i < 0:
            return None
        j = i + Ln
        return None if j >= len(last) else last[j]

    return f, n, base, last, Ln, pn, a1


def _copy_mark_filter(A, pn, a1, last, Ln, src_i, src_L, src_row, dst_row, dst_marks, pre):
    if not dst_marks:
        return dst_marks
    kept = set()
    for x_dst in dst_marks:
        y_src = pre.get(x_dst)
        if y_src is None:
            continue
        ksrc = _find(src_row, y_src)
        if ksrc < 0:
            continue
        tr = _tr(A, src_i, ksrc + 1)
        if not tr or len(tr) < 2:
            continue
        if tr[-2] >= pn:
            kept.add(x_dst)
            continue
        y0 = next((t for t in tr if t < pn), None)
        if y0 is None or y0 < a1:
            kept.add(x_dst)
            continue
        j = _find(last, y0)
        if j < 0:
            continue
        jj = j + Ln
        if jj >= len(last):
            continue
        if last[jj] in A.mask[len(A.rows) - 1]:
            q = _find(dst_row, x_dst)
            if q < 0:
                continue
            check_pos = (q + 1) - src_L
            if check_pos >= 1 and dst_row[check_pos - 1] <= a1:
                kept.add(x_dst)
    return kept


def _mark_completion(B: Pattern, r: int, record: dict):
    row0 = B.rows[r]
    marked = sorted(x for x in B.mask[r] if x in row0)
    if not marked:
        return
    for b in marked:
        row = B.rows[r]
        kb = _find(row, b)
        trb = _tr(B, r, kb + 1) if kb >= 0 else None
        if not trb or len(trb) < 2:
            continue
        t = trb[-2]
        s = record.get(t)
        if not s:
            continue
        ok = True
        for j in range(3, len(trb) + 1):
            need = trb[-j + 1] + 1
            rr = trb[-j]
            if rr <= 0 or rr >= len(B.rows) or need not in B.rows[rr]:
                ok = False
                break
        if not ok:
            continue
        add_s = list(s)
        add_m = list(range(b + 1, b + len(s) + 1))
        B.rows[r] = sorted(set(B.rows[r] + add_s + add_m))
        B.mask[r].difference_update(add_s)
        B.mask[r].update(add_m)
        B.rows[0][r - 1] += len(s)


def _native_completion(B: Pattern, r: int, record: dict):
    base = B.rows[0]
    Lr = base[r - 1]
    row_r = B.rows[r]
    if len(row_r) > 2 * Lr:
        return 0
    pr = row_r[-Lr - 1]
    a = row_r[-Lr]
    s, cur = [], a
    while True:
        nxt = B.rows[cur][-2]
        if nxt <= pr:
            break
        s.append(nxt)
        cur = nxt
    t = len(s)
    if not t:
        return 0
    record[r] = s[:]
    for i in range(r + 1, len(B.rows)):
        B.rows[i] = [x + t if x > r else x for x in B.rows[i]]
        B.mask[i] = {x + t if x > r else x for x in B.mask[i]}
    record2 = {}
    for k, v in record.items():
        nk = k + t if k > r else k
        record2[nk] = [x + t if x > r else x for x in v]
    record.clear()
    record.update(record2)
    s2 = [x + t if x > r else x for x in s]
    old_row, old_marks, old_L = B.rows[r][:], set(B.mask[r]), base[r - 1]
    mid = len(old_row) == 2 * old_L
    base[r - 1 : r - 1] = [0] * t
    B.rows[r + 1 : r + 1] = [[] for _ in range(t)]
    B.mask[r + 1 : r + 1] = [set() for _ in range(t)]
    row_t = sorted(set(old_row + s2 + list(range(r + 1, r + t + 1))))
    marks_t = set(old_marks)
    marks_t.update(range(r, r + t))
    marks_t.discard(r + t)
    marks_t.difference_update(s2)
    rows_seg = [None] * (t + 1)
    marks_seg = [None] * (t + 1)
    steps_seg = [None] * (t + 1)
    rows_seg[t], marks_seg[t], steps_seg[t] = row_t, marks_t, old_L + t
    start_i = t
    if mid:
        rows_seg[t - 1] = [x for x in rows_seg[t] if x != (r + t)]
        marks_seg[t - 1] = set(marks_seg[t])
        marks_seg[t - 1].discard(r + t - 1)
        steps_seg[t - 1] = steps_seg[t]
        start_i = t - 1
    for i in range(start_i, 0, -1):
        cur_row, cur_marks, cur_L = rows_seg[i], marks_seg[i], steps_seg[i]
        x1 = r + i
        tmp = [x for x in cur_row if x != x1]
        tmp_marks = set(cur_marks)
        tmp_marks.discard(x1)
        if not (mid and i == t):
            x2 = cur_row[-cur_L]
            tmp = [x for x in tmp if x != x2]
            tmp_marks.discard(x2)
            nxt_L = cur_L - 1
        else:
            nxt_L = cur_L
        tmp_marks.discard(r + i - 1)
        rows_seg[i - 1], marks_seg[i - 1], steps_seg[i - 1] = tmp, tmp_marks, nxt_L
    for j in range(t + 1):
        B.rows[r + j] = rows_seg[j]
        B.mask[r + j] = marks_seg[j]
        base[r + j - 1] = steps_seg[j]
    return t
