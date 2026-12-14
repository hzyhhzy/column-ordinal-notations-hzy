# ZW 的压缩 · [English](README.md)

[总览](../README.zh-CN.md) · [各版横向索引](../browse.zh-CN.md) · [路线](../history.zh-CN.md) · [典型例子](../cases.zh-CN.md)

普通词、切口和字典序。r 是 h 的改写，保留原来的 regular 子目录，便于核对证明引用。

## ZW-simple

[原稿](ZW-simple/README.zh-CN.md) · [上界](ZW-simple/upper.zh-CN.md) · [下界](ZW-simple/lower.zh-CN.md) · [增长](ZW-simple/growth.zh-CN.md) · [逐层定标](ZW-simple/exact.zh-CN.md) · [first-four](ZW-simple/first-four.zh-CN.md) · [layers](ZW-simple/layers.zh-CN.md)

规则及相关实现　[zw.py](ZW-simple/zw.py)

NER　[ZW](ZW-simple/ZW.ne-rewritten.js)

其他源码与文本　[bench.py](ZW-simple/bench.py) · [check_five.py](ZW-simple/check_five.py) · [check_growth.py](ZW-simple/check_growth.py) · [check_ner.py](ZW-simple/check_ner.py) · [check_transfer.py](ZW-simple/check_transfer.py) · [check_zw.py](ZW-simple/check_zw.py) · [digits.py](ZW-simple/digits.py)

## ZW-s

[原稿](ZW-s/README.zh-CN.md) · [上界](ZW-s/upper.zh-CN.md) · [下界](ZW-s/lower.zh-CN.md) · [增长](ZW-s/growth.zh-CN.md) · [linear](ZW-s/linear.zh-CN.md) · [mixed](ZW-s/mixed.zh-CN.md) · [ranks](ZW-s/ranks.zh-CN.md)

规则及相关实现　[zws.py](ZW-s/zws.py)

NER　[ZW-s](ZW-s/ZW-s.ne-rewritten.js)

其他源码与文本　[bench.py](ZW-s/bench.py) · [check.py](ZW-s/check.py) · [check_batch.py](ZW-s/check_batch.py) · [check_growth.py](ZW-s/check_growth.py) · [check_ner.py](ZW-s/check_ner.py) · [check_path.py](ZW-s/check_path.py) · [check_probe.py](ZW-s/check_probe.py) · [check_ranks.py](ZW-s/check_ranks.py) · [check_runs.py](ZW-s/check_runs.py) · [check_seven.py](ZW-s/check_seven.py) · [check_stream.py](ZW-s/check_stream.py) · [check_transfer.py](ZW-s/check_transfer.py) · [digits.py](ZW-s/digits.py) · [path.py](ZW-s/path.py) · [probe.py](ZW-s/probe.py) · [stream.py](ZW-s/stream.py)

## ZW-h

[原稿](ZW-h/README.zh-CN.md) · [定义](ZW-h/definition.zh-CN.md) · [上界](ZW-h/upper.zh-CN.md) · [下界](ZW-h/lower.zh-CN.md) · [第四项](ZW-h/S4.zh-CN.md) · [计数](ZW-h/counts.zh-CN.md) · [forms](ZW-h/forms.zh-CN.md) · [frontier](ZW-h/frontier.zh-CN.md) · [linear](ZW-h/linear.zh-CN.md) · [mixed](ZW-h/mixed.zh-CN.md) · [origins](ZW-h/origins.zh-CN.md) · [phase](ZW-h/phase.zh-CN.md) · [size](ZW-h/size.zh-CN.md) · [threshold](ZW-h/threshold.zh-CN.md)

规则及相关实现　[mini.py](ZW-h/mini.py) · [zwh.py](ZW-h/zwh.py)

NER　[ZW-h](ZW-h/ZW-h.ne-rewritten.js)

其他源码与文本　[bare.py](ZW-h/bare.py) · [brackets.py](ZW-h/brackets.py) · [check.py](ZW-h/check.py) · [check_brackets.py](ZW-h/check_brackets.py) · [check_calls.py](ZW-h/check_calls.py) · [check_counts.py](ZW-h/check_counts.py) · [check_forms.py](ZW-h/check_forms.py) · [check_frontier.py](ZW-h/check_frontier.py) · [check_mini.py](ZW-h/check_mini.py) · [check_ner.py](ZW-h/check_ner.py) · [check_path.py](ZW-h/check_path.py) · [check_phase.py](ZW-h/check_phase.py) · [check_probe.py](ZW-h/check_probe.py) · [check_runs.py](ZW-h/check_runs.py) · [check_s4.py](ZW-h/check_s4.py) · [check_s4_raw.py](ZW-h/check_s4_raw.py) · [check_stream.py](ZW-h/check_stream.py) · [check_threshold.py](ZW-h/check_threshold.py) · [digits.py](ZW-h/digits.py) · [flat.py](ZW-h/flat.py) · [path.py](ZW-h/path.py) · [probe.py](ZW-h/probe.py) · [stream.py](ZW-h/stream.py) · [tape.py](ZW-h/tape.py)

## ZW-r

[原稿](ZW-h/regular/README.zh-CN.md) · [上界](ZW-h/regular/upper.zh-CN.md) · [下界](ZW-h/regular/lower.zh-CN.md) · [计数](ZW-h/regular/counts.zh-CN.md) · [stable](ZW-h/regular/stable.zh-CN.md)

规则及相关实现　[mini.py](ZW-h/regular/mini.py) · [zwr.py](ZW-h/regular/zwr.py)

NER　[ZW-r](ZW-h/regular/ZW-r.ne-rewritten.js)

其他源码与文本　[bare.py](ZW-h/regular/bare.py) · [check.py](ZW-h/regular/check.py) · [check_calls.py](ZW-h/regular/check_calls.py) · [check_first.py](ZW-h/regular/check_first.py) · [check_layers.py](ZW-h/regular/check_layers.py) · [check_mini.py](ZW-h/regular/check_mini.py) · [check_ner.py](ZW-h/regular/check_ner.py) · [check_probe.py](ZW-h/regular/check_probe.py) · [check_stable.py](ZW-h/regular/check_stable.py) · [check_stream.py](ZW-h/regular/check_stream.py) · [digits.py](ZW-h/regular/digits.py) · [first.py](ZW-h/regular/first.py) · [probe.py](ZW-h/regular/probe.py) · [stream.py](ZW-h/regular/stream.py)

## 版本对照

[ZW-r-short](ZW-r-short.zh-CN.md) · [ZW-r-vs-PhiR](ZW-r-vs-PhiR.zh-CN.md) · [ZW-study](ZW-study.zh-CN.md)

其他源码与文本　[check_zwr_comparison.py](check_zwr_comparison.py) · [check_zwr_short.py](check_zwr_short.py) · [ZW-r-counts.txt](ZW-r-counts.txt)

## ZW-r 良序（Lean）

[原稿](ZW-h/regular/lean/README.zh-CN.md)

规则及相关实现　[Regular.lean](ZW-h/regular/lean/Regular.lean)

其他源码与文本　[Bottom.lean](ZW-h/regular/lean/Bottom.lean) · [check.py](ZW-h/regular/lean/check.py) · [Columns.lean](ZW-h/regular/lean/Columns.lean) · [Descent.lean](ZW-h/regular/lean/Descent.lean) · [Growth.lean](ZW-h/regular/lean/Growth.lean) · [lean-toolchain](ZW-h/regular/lean/lean-toolchain) · [Main.lean](ZW-h/regular/lean/Main.lean) · [Order.lean](ZW-h/regular/lean/Order.lean) · [Pairing.lean](ZW-h/regular/lean/Pairing.lean) · [Parse.lean](ZW-h/regular/lean/Parse.lean) · [Replace.lean](ZW-h/regular/lean/Replace.lean) · [Return.lean](ZW-h/regular/lean/Return.lean) · [Semantics.lean](ZW-h/regular/lean/Semantics.lean) · [Size.lean](ZW-h/regular/lean/Size.lean) · [Top.lean](ZW-h/regular/lean/Top.lean) · [Transport.lean](ZW-h/regular/lean/Transport.lean) · [Types.lean](ZW-h/regular/lean/Types.lean) · [Words.lean](ZW-h/regular/lean/Words.lean)
