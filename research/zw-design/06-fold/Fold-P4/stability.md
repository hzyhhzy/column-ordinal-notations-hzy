# Observations with a fixed suffix · [中文版](stability.zh-CN.md)

[Overview](README.md) · [One level](single.md) · [Checker](suffix.cjs) · [The repetition problem](repetition.md)

The [script](suffix.cjs) fixes a parent $S$ and a short positive suffix. It aligns the active ends of $S[n]$ and $S[n+1]$, skipping the extra column in the longer word. It compares the remaining counts after each move, stopping at the first ordinary pairing. A special test compares `[8][9][1][1]` with `[9][9][1][1]`.

The session recorded 1,360 passing cases, including 339 special tests. The script skips out-of-range cases and handles inactive starting columns separately. See also the [core checks](verify.py), [NER comparison](verify.cjs), [views](views.cjs) and [call tests](calls.py).

For one level and positive $n,k,l$, [direct calculation](single.md) gives
$$
a(4[4][n][k][l])=\omega^{n+1}k+\omega^n l.
$$
At $k=l=1$, increasing $n$ from 8 to 9 increments each exponent by one. This formula concerns the displayed path.

In [REP](repetition.md) the suffix itself gets longer with the repetition count. Identical digits need not imply equal arguments, cuts or internal states. The checks above give no bound on that repetition count.
