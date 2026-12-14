# Two repetitions that resemble infinite descent · [中文版](repetition.zh-CN.md)

[Overview](README.md) · [Rules](rule.md) · [Reader](reader.py) · [NER](Fold-P4.ne-rewritten.js)

These are observations from the point where research paused. Every digit in the short words below represents one column. Powers of parenthesized words repeat digits by concatenation. Square brackets request a fundamental-sequence term.

## 1. A short prefix followed by repeated 12

The shorter input was

~~~text
5,5,4,4,3,3,3,2,1,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2
~~~

It consists of `55443332122` followed by eleven copies of `12`. Append one further 2 to examine the transition from a suffix `122` to `12122`. Write
$$
T_k=\mathtt{55443332122}\,(\mathtt{12})^k\,\mathtt{2}.
$$

Then $T_0$ is `REP`, also written `6[3][3][4][2][3]`. The input above with the extra 2 is $T_{11}$.

~~~text
T0     55443332122             2
T1     55443332122 12          2
T2     55443332122 12 12       2
T3     55443332122 12 12 12    2
~~~

The session observed $T_k[2]=T_{k+1}$ at many sample points, including around 130, 131, 132 and 620. Try `REP[2]^11`. A change of internal cut can be invisible in the printed word.

| $k$ | Recorded cut path | Replacement for the last digit |
|---:|---|---|
| 130 | `3` | `1,2,2` |
| 131 | `2 → 3` | `1,2,2` |
| 132 | `2 → 3 → 4` | `1,2,2` |

The path changes near 131 while the same pattern continues. If the paper arguments for well-ordering and strict descent hold, this cannot continue forever. The first failure is unknown.

**Withdrawn estimates.** Earlier estimates involving $2^{93}$ or bounds with five up-arrows and arguments 131 and 132 used the updated lower slot where the earlier saved table was needed. A proposed correction involving 128 and 42 was never verified. None of these figures supplies a bound.

## 2. The longer prefix and repeated 122222

~~~text
B = 554433321222212122222221222222122222222122222212222
C = 122222
~~~

With this cut, the displayed input began with $BC^4$. The session read back $BC^k$ for $k=0$ through 30. An internal saved quantity went from 467 to 934 between 6 and 7. The input word itself changed length.

Three questions remain separate. When does a manually extended word first fail to parse? When can one expansion first write many copies of $C$? When does repetition under a prescribed sequence of moves first change?

Once the relevant ordinary copying rule applies, the terminal 1 followed by six 2s has stride 6 and an `[n]` step can append $n$ copies of `122222`. Five 2s give stride 5 in the analogous configuration. This local description leaves the first transition from the given prefix open.

[Fixed-suffix checks](stability.md) address a different family. These samples establish neither an infinite descending chain nor a reliable numerical estimate for the first failure.
