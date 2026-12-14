# GWC 分级连线列 · [English](README.md)

[总览](../README.zh-CN.md) · [各版横向索引](../browse.zh-CN.md) · [路线](../history.zh-CN.md) · [典型例子](../cases.zh-CN.md)

先看原始分级连线和局部接续，再看复制块、步幅、父列、回传及增长函数。目录同名的实验稿按上级目录区分。

## GWC

[原稿](GWC/README.zh-CN.md) · [余量增长](GWC/余量增长.zh-CN.md) · [内层增长](GWC/内层增长.zh-CN.md) · [列码](GWC/列码.zh-CN.md) · [增长](GWC/增长.zh-CN.md) · [定义](GWC/定义.zh-CN.md) · [序型](GWC/序型.zh-CN.md) · [点列](GWC/点列.zh-CN.md) · [片段下界](GWC/片段下界.zh-CN.md) · [相邻级](GWC/相邻级.zh-CN.md) · [行与级](GWC/行与级.zh-CN.md) · [逐项增长](GWC/逐项增长.zh-CN.md)

规则及相关实现　[gwc.py](GWC/gwc.py) · [gwc_pairs.py](GWC/gwc_pairs.py) · [gwc_signed.py](GWC/gwc_signed.py)

NER　[GWC](GWC/GWC.ne-rewritten.js)

其他源码与文本　[check_gwc.py](GWC/check_gwc.py)

## GWC-L

[原稿](GWC-L/README.zh-CN.md) · [比较](GWC-L/比较.zh-CN.md)

规则及相关实现　[gwc_local.py](GWC-L/gwc_local.py) · [gwc_local_signed.py](GWC-L/gwc_local_signed.py)

NER　[GWC-L](GWC-L/GWC-L.ne-rewritten.js)

其他源码与文本　[check_local.cjs](GWC-L/check_local.cjs) · [check_local.py](GWC-L/check_local.py)

## GWC-B

[原稿](GWC-B/README.zh-CN.md) · [二行对照](GWC-B/二行对照.zh-CN.md) · [强度](GWC-B/强度.zh-CN.md) · [整齐性](GWC-B/整齐性.zh-CN.md)

规则及相关实现　[gwc_block.py](GWC-B/gwc_block.py) · [gwc_block_signed.py](GWC-B/gwc_block_signed.py)

NER　[GWC-B](GWC-B/GWC-B.ne-rewritten.js)

其他源码与文本　[check_block.cjs](GWC-B/check_block.cjs) · [check_block.py](GWC-B/check_block.py) · [check_bms.cjs](GWC-B/check_bms.cjs)

## GWC-R

[原稿](GWC-R/README.zh-CN.md) · [二行对照](GWC-R/二行对照.zh-CN.md) · [后续展开](GWC-R/后续展开.zh-CN.md) · [强度](GWC-R/强度.zh-CN.md) · [接续与步幅](GWC-R/接续与步幅.zh-CN.md) · [深层跨步](GWC-R/深层跨步.zh-CN.md)

规则及相关实现　[gwc_r.py](GWC-R/gwc_r.py)

NER　[GWC-R](GWC-R/GWC-R.ne-rewritten.js)

其他源码与文本　[check_bms.cjs](GWC-R/check_bms.cjs) · [check_future.py](GWC-R/check_future.py) · [check_r.cjs](GWC-R/check_r.cjs) · [check_r.py](GWC-R/check_r.py) · [check_stride.py](GWC-R/check_stride.py) · [check_top.py](GWC-R/check_top.py)

## GWC-I

[原稿](GWC-I/README.zh-CN.md) · [二行对照](GWC-I/二行对照.zh-CN.md) · [后续展开](GWC-I/后续展开.zh-CN.md) · [强度](GWC-I/强度.zh-CN.md) · [秩与步幅](GWC-I/秩与步幅.zh-CN.md)

规则及相关实现　[gwc_i.py](GWC-I/gwc_i.py)

NER　[GWC-I](GWC-I/GWC-I.ne-rewritten.js)

其他源码与文本　[check_bms.cjs](GWC-I/check_bms.cjs) · [check_future.py](GWC-I/check_future.py) · [check_i.cjs](GWC-I/check_i.cjs) · [check_i.py](GWC-I/check_i.py) · [check_ner.cjs](GWC-I/check_ner.cjs) · [check_top.py](GWC-I/check_top.py)

## GWC-J

[原稿](GWC-J/README.zh-CN.md) · [二行对照](GWC-J/二行对照.zh-CN.md) · [后续展开](GWC-J/后续展开.zh-CN.md) · [强度](GWC-J/强度.zh-CN.md) · [秩与步幅](GWC-J/秩与步幅.zh-CN.md)

规则及相关实现　[gwc_j.py](GWC-J/gwc_j.py)

NER　[GWC-J](GWC-J/GWC-J.ne-rewritten.js)

其他源码与文本　[check_bms.cjs](GWC-J/check_bms.cjs) · [check_future.py](GWC-J/check_future.py) · [check_j.cjs](GWC-J/check_j.cjs) · [check_j.py](GWC-J/check_j.py) · [check_ner.cjs](GWC-J/check_ner.cjs) · [check_top.py](GWC-J/check_top.py)

## GWC-M

[原稿](GWC-M/README.zh-CN.md) · [二行对照](GWC-M/二行对照.zh-CN.md) · [开头跨步](GWC-M/开头跨步.zh-CN.md) · [强度](GWC-M/强度.zh-CN.md) · [整齐性](GWC-M/整齐性.zh-CN.md)

规则及相关实现　[gwc_matrix.py](GWC-M/gwc_matrix.py)

NER　[GWC-M](GWC-M/GWC-M.ne-rewritten.js)

其他源码与文本　[check_bms.cjs](GWC-M/check_bms.cjs) · [check_matrix.cjs](GWC-M/check_matrix.cjs) · [check_matrix.py](GWC-M/check_matrix.py)

## GWC-S

规则及相关实现　[gwc_s.py](GWC-S/gwc_s.py)

NER　[GWC-S](GWC-S/GWC-S.ne-rewritten.js)

其他源码与文本　[check_bms.cjs](GWC-S/check_bms.cjs)

## GWC-D

[原稿](GWC-D/README.zh-CN.md) · [系数](GWC-D/系数.zh-CN.md)

规则及相关实现　[rule.py](GWC-D/rule.py) · [gwc_d.py](GWC-D/gwc_d.py)

NER　[GWC-D](GWC-D/GWC-D.ne-rewritten.js)

其他源码与文本　[check_cuts.py](GWC-D/check_cuts.py) · [check_d.cjs](GWC-D/check_d.cjs) · [check_d.py](GWC-D/check_d.py) · [check_diagonal.py](GWC-D/check_diagonal.py) · [check_ner.cjs](GWC-D/check_ner.cjs) · [check_product.py](GWC-D/check_product.py)

## GWC-E

规则及相关实现　[rule.py](GWC-E/rule.py) · [gwc_e.py](GWC-E/gwc_e.py)

NER　[GWC-E](GWC-E/GWC-E.ne-rewritten.js)

其他源码与文本　[check_cuts.py](GWC-E/check_cuts.py) · [check_diagonal.py](GWC-E/check_diagonal.py) · [check_e.cjs](GWC-E/check_e.cjs) · [check_e.py](GWC-E/check_e.py) · [check_lift.py](GWC-E/check_lift.py) · [check_ner.cjs](GWC-E/check_ner.cjs) · [check_powers.cjs](GWC-E/check_powers.cjs) · [check_product.py](GWC-E/check_product.py)

## GWC-P

[原稿](GWC-P/README.zh-CN.md) · [前九项](GWC-P/前九项.zh-CN.md) · [定义](GWC-P/定义.zh-CN.md) · [强度](GWC-P/强度.zh-CN.md) · [抬高](GWC-P/抬高.zh-CN.md) · [秩](GWC-P/秩.zh-CN.md) · [计数](GWC-P/计数.zh-CN.md)

规则及相关实现　[rule.py](GWC-P/rule.py) · [gwc_p.py](GWC-P/gwc_p.py)

NER　[GWC-P](GWC-P/GWC-P.ne-rewritten.js)

其他源码与文本　[check_cuts.py](GWC-P/check_cuts.py) · [check_diagonal.py](GWC-P/check_diagonal.py) · [check_lift.py](GWC-P/check_lift.py) · [check_ner.cjs](GWC-P/check_ner.cjs) · [check_p.cjs](GWC-P/check_p.cjs) · [check_p.py](GWC-P/check_p.py) · [check_powers.cjs](GWC-P/check_powers.cjs) · [check_rank.py](GWC-P/check_rank.py)

## GWC-Phi

[原稿](GWC-Phi/README.zh-CN.md) · [SGH](GWC-Phi/SGH.zh-CN.md) · [位置压缩](GWC-Phi/位置压缩.zh-CN.md) · [内层下界](GWC-Phi/内层下界.zh-CN.md) · [函数](GWC-Phi/函数.zh-CN.md) · [列数](GWC-Phi/列数.zh-CN.md) · [参数辨别](GWC-Phi/参数辨别.zh-CN.md) · [同源](GWC-Phi/同源.zh-CN.md) · [固定指标](GWC-Phi/固定指标.zh-CN.md) · [增长](GWC-Phi/增长.zh-CN.md) · [定义](GWC-Phi/定义.zh-CN.md) · [强度](GWC-Phi/强度.zh-CN.md) · [抬高](GWC-Phi/抬高.zh-CN.md) · [最大控制](GWC-Phi/最大控制.zh-CN.md) · [秩](GWC-Phi/秩.zh-CN.md) · [计数](GWC-Phi/计数.zh-CN.md) · [证书](GWC-Phi/证书.zh-CN.md) · [越界](GWC-Phi/越界.zh-CN.md)

规则及相关实现　[gwc_phi.py](GWC-Phi/gwc_phi.py)

NER　[GWC-Phi](GWC-Phi/GWC-Phi.ne-rewritten.js)

其他源码与文本　[check_budget.py](GWC-Phi/check_budget.py) · [check_diagonal.py](GWC-Phi/check_diagonal.py) · [check_differences.py](GWC-Phi/check_differences.py) · [check_epoch.py](GWC-Phi/check_epoch.py) · [check_index_ner.py](GWC-Phi/check_index_ner.py) · [check_lift.py](GWC-Phi/check_lift.py) · [check_maximum.py](GWC-Phi/check_maximum.py) · [check_ner.cjs](GWC-Phi/check_ner.cjs) · [check_phi.cjs](GWC-Phi/check_phi.cjs) · [check_phi.py](GWC-Phi/check_phi.py) · [check_positions.py](GWC-Phi/check_positions.py) · [check_powers.cjs](GWC-Phi/check_powers.cjs) · [check_probes.py](GWC-Phi/check_probes.py) · [phi_index.py](GWC-Phi/phi_index.py)

## GWC-Phi-Return

[原稿](GWC-Phi-Return/README.zh-CN.md) · [从返回读出序型](GWC-Phi-Return/从返回读出序型.zh-CN.md) · [位置压缩](GWC-Phi-Return/位置压缩.zh-CN.md) · [低端定位](GWC-Phi-Return/低端定位.zh-CN.md) · [内层下界](GWC-Phi-Return/内层下界.zh-CN.md) · [函数](GWC-Phi-Return/函数.zh-CN.md) · [列数](GWC-Phi-Return/列数.zh-CN.md) · [参数辨别](GWC-Phi-Return/参数辨别.zh-CN.md) · [回传与增长](GWC-Phi-Return/回传与增长.zh-CN.md) · [增长](GWC-Phi-Return/增长.zh-CN.md) · [定义](GWC-Phi-Return/定义.zh-CN.md) · [强度](GWC-Phi-Return/强度.zh-CN.md) · [抬高](GWC-Phi-Return/抬高.zh-CN.md) · [最大控制](GWC-Phi-Return/最大控制.zh-CN.md) · [短规则](GWC-Phi-Return/短规则.zh-CN.md) · [秩](GWC-Phi-Return/秩.zh-CN.md) · [计数](GWC-Phi-Return/计数.zh-CN.md)

规则及相关实现　[gwc_phi.py](GWC-Phi-Return/gwc_phi.py)

NER　[GWC-Phi](GWC-Phi-Return/GWC-Phi.ne-rewritten.js)

其他源码与文本　[check_diagonal.py](GWC-Phi-Return/check_diagonal.py) · [check_differences.py](GWC-Phi-Return/check_differences.py) · [check_index_ner.py](GWC-Phi-Return/check_index_ner.py) · [check_lift.py](GWC-Phi-Return/check_lift.py) · [check_maximum.py](GWC-Phi-Return/check_maximum.py) · [check_ner.cjs](GWC-Phi-Return/check_ner.cjs) · [check_phi.cjs](GWC-Phi-Return/check_phi.cjs) · [check_phi.py](GWC-Phi-Return/check_phi.py) · [check_positions.py](GWC-Phi-Return/check_positions.py) · [check_powers.cjs](GWC-Phi-Return/check_powers.cjs) · [check_probes.py](GWC-Phi-Return/check_probes.py) · [check_return.py](GWC-Phi-Return/check_return.py) · [check_tbms.cjs](GWC-Phi-Return/check_tbms.cjs) · [phi_index.py](GWC-Phi-Return/phi_index.py)

## GWC 试验索引

[导读](experiments/README.zh-CN.md)

## 试验 · anchor

规则及相关实现　[gwc_a.py](experiments/anchor/gwc_a.py)

NER　[GWC-A](experiments/anchor/GWC-A.ne-rewritten.js)

## 试验 · cascade

规则及相关实现　[gwc_c.py](experiments/cascade/gwc_c.py)

## 试验 · defer

规则及相关实现　[gwc_d.py](experiments/defer/gwc_d.py)

## 试验 · direct

[后续展开](experiments/direct/后续展开.zh-CN.md)

规则及相关实现　[gwc_q.py](experiments/direct/gwc_q.py)

NER　[GWC-Q](experiments/direct/GWC-Q.ne-rewritten.js)

其他源码与文本　[check_future.py](experiments/direct/check_future.py) · [check_top.py](experiments/direct/check_top.py)

## 试验 · eager

[内层增长](experiments/eager/内层增长.zh-CN.md) · [增长](experiments/eager/增长.zh-CN.md) · [定义](experiments/eager/定义.zh-CN.md) · [序型](experiments/eager/序型.zh-CN.md) · [片段下界](experiments/eager/片段下界.zh-CN.md) · [相邻级](experiments/eager/相邻级.zh-CN.md)

规则及相关实现　[gwc.py](experiments/eager/gwc.py)

NER　[GWC](experiments/eager/GWC.ne-rewritten.js)

## 试验 · exact

规则及相关实现　[gwc_e.py](experiments/exact/gwc_e.py)

## 试验 · focus

规则及相关实现　[gwc_x.py](experiments/focus/gwc_x.py)

## 试验 · forest

[前四层](experiments/forest/前四层.zh-CN.md)

规则及相关实现　[gwc_f.py](experiments/forest/gwc_f.py)

## 试验 · free

[高线步幅](experiments/free/高线步幅.zh-CN.md)

规则及相关实现　[gwc_v.py](experiments/free/gwc_v.py)

NER　[GWC-V](experiments/free/GWC-V.ne-rewritten.js)

## 试验 · fronted

规则及相关实现　[gwc_f.py](experiments/fronted/gwc_f.py)

## 试验 · guided

规则及相关实现　[gwc_g.py](experiments/guided/gwc_g.py)

## 试验 · hinge

规则及相关实现　[gwc_h.py](experiments/hinge/gwc_h.py)

## 试验 · latch

规则及相关实现　[gwc_l.py](experiments/latch/gwc_l.py)

## 试验 · notch

[反例](experiments/notch/反例.zh-CN.md)

规则及相关实现　[rule.py](experiments/notch/rule.py) · [gwc_n.py](experiments/notch/gwc_n.py)

## 试验 · parallel

[秩与步幅](experiments/parallel/秩与步幅.zh-CN.md)

规则及相关实现　[gwc_p.py](experiments/parallel/gwc_p.py)

NER　[GWC-P](experiments/parallel/GWC-P.ne-rewritten.js)

## 试验 · parent

规则及相关实现　[rule.py](experiments/parent/rule.py) · [gwc_p.py](experiments/parent/gwc_p.py)

NER　[GWC-P](experiments/parent/GWC-P.ne-rewritten.js)

## 试验 · projection

规则及相关实现　[rule.py](experiments/projection/rule.py) · [gwc_p.py](experiments/projection/gwc_p.py)

## 试验 · tree

[原稿](experiments/tree/README.zh-CN.md)

规则及相关实现　[gwc_tree.py](experiments/tree/gwc_tree.py)

NER　[GWC-T](experiments/tree/GWC-T.ne-rewritten.js)

## 试验 · triangle

规则及相关实现　[rule.py](experiments/triangle/rule.py) · [gwc_t.py](experiments/triangle/gwc_t.py)

NER　[GWC-T](experiments/triangle/GWC-T.ne-rewritten.js)

## 试验 · unary

规则及相关实现　[gwc_u.py](experiments/unary/gwc_u.py)

## 试验 · woven

规则及相关实现　[gwc_w.py](experiments/woven/gwc_w.py)
