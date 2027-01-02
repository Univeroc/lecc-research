# 任意六张三元表的三口延拓、缩图与降幂等式的 Lean 核验

2027-01-01 · 配合[初等手证](LECC_U3_DIFF_DELTA_HAND.md)与[多项式迭代输入](LECC_MONIC_POLES.md)。本页只记本地核验范围。一般静态 LECC 仍未证明。

在线检查　先读取完整的六张内表，再固定判据。选判据时不用读将来的三张口表。  
核定向检查　差向量不全相同的分支用有限代表系和 Hall。差向量全同的分支调用已形式化的[交叠矩形](LECC_U3_DIFF_OVERLAP_CHECK.md)，只在构造出的二部图里用稳定匹配。  
DP 检查　同列删除同一个自然数真名，所有使用到同名的格子共享这一名字对应的不定元。逐邻接任意对应不保留删色或真名代入。

## 1　已经过核验的陈述

以下模块均在命名空间 `U3DiffSDR` 中。

* [SDR](LECC_U3_DIFF_SDR.lean) 的 `classify` 只要求六张残表每张至少两项。若两行无法同时取互异代表且同列互异，那么某行全是同一对，或两行同一列被迫取同一真名，或六表全是二元且列差全同或交叉。这里的“列差”记录两个有向集合差。该必要条件足够用于下游，不把差全同本身当作无解条件。
* [SIGNATURE](LECC_U3_DIFF_SIGNATURE.lean) 的 `plan_of_unequal` 只读三元内表，处理三个列差不全相同的分支。将所有坏边界同时限制在同一条充分规则下。
* [CERT](LECC_U3_DIFF_CERT.lean) 的 `six` 合并两支，输入是任意六张至少三元的列表。先得到一个 $0\le r\le3$ 和三个集合 $E_i$，每个 $|E_i|+r\le3$。此后给**任何**自然数口色，只要有至少 $r$ 种不同真名未命中自己的 $E_i$，就有一份共同正常内解。$r=0$ 表示无条件延拓。
* `strict_six` 对任意外图以及实际口到三列的任意单射成立，允许外端重合。输入普通三边染色、至少三项的所有表及严格少边命题 `LECC.Ports.Smaller 3`，结论为原图一份实际列表解。`six_fewer` 核验比原图少六条边。这里的图用 `LECC.Ports.join` 直接给出两侧与割边。
* [READ](LECC_U3_DIFF_READ.lean) 的 `actual_rule` 给出[原三项规则接口](LECC_U3_DIFF_K23.lean)所需的 `PortRule`。`six_glue` 可接另一份已给出可读回最高次项的三口片。它要求另一片的证书及单射有理编码。
* `six_monic` 核验[可迭代替换 §1 式 (2)](LECC_MONIC_POLES.md)在本片上的输入。令 $\Delta=\det[V(X_i)]_{i=1}^3$，$V(X)=(1,X,X^2)^{\mathsf T}$。对任意六张至少三元的内表，存在有限降幂指标集 $T$ 与真名多项式 $W_t\in\mathbb Q[Z_0,Z_1,\ldots]$，$0\in T$，$W_0=1$，$\deg W_t\le |t|$ 对 $t\in T$ 成立。选好这些之后，对每个 $z:\mathbb N\to\mathbb Q$，有一份可读回且具备 `Leading` 的多项式 $R$，其每个系数满足
  $$
    [X^s]R=\sum_{t\in T} W_t(z)[X^{s+t}]\Delta .
  $$
  取值非零时读回的是满足原内表及三口同时避色的真实内解。这个方向本身不要求 $z$ 是单射。`six_lower` 随即给出项目原有的 `LowerSpan` 接口。

这里不包括[常数权重稿](LECC_U3_DIFF_DELTA.md)中关于每个 $R$ 能否写成真实内解多项式的常数线性组合、例外轨道与维数的断言。也不包括任意多层嵌套的形式化。

## 2　手证与 Lean 的对应

* 纸笔稿同时缩两行并逐格检查扩表。Lean 只缩一行，保留另一行原表。无重复二元表的情形，先证另一行必全是二元，交换两行即知原六表全是二元。三角形分支直接考察每个下行代表系要挡住的两份上行代表系。
* 差全同的分支，纸笔稿从坏残表计数。Lean 取每列行交集 $C_i=A_i\cap B_i$，两个固定行集为 $A_i\setminus B_i$、$B_i\setminus A_i$，然后用 `U3DiffOverlap.Rectangle.rectangle`。
* `six_terms` 给出的两个二次项参数、两个一次项参数、常数项参数都在真名多项式环中，次数上界分别为 $1,1,2,2,3$。`shifted_expansion` 把它们写成五个降幂系数。选用的非零指标依次为 $(1,0,0),(0,1,0),(0,2,0),(2,0,0),(0,1,2)$，系数依次为 $b,-a,c,-d,e$。`idx_plus` 直接核对负幂应为零的边界，不用阶乘。

## 3　编译与依赖

Lean 4.35.0，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`，x86_64-w64-windows-gnu。使用现有 mathlib。另取空的临时产物目录，将其加到 `LEAN_PATH` 首部，余下为 mathlib 和它的依赖路径。在 `audit` 对下列文件依次用 `lean -DwarningAsError=true -o <产物目录>/<模块>.olean <模块>.lean` 编译。

~~~text
GeneralListEdgeColoringSpec
LECC_STAR_PORTS
LECC_BOUNDARY_GRID
LECC_BOUNDARY_LOWER
LECC_BOUNDARY_DELTA
LECC_BOUNDARY_STAR
LECC_BOUNDARY_PRODUCT
LECC_BOUNDARY_THREE
LECC_U3_DIFF_K23
LECC_U3_DIFF_OVERLAP
LECC_U3_DIFF_COLUMNS
LECC_U3_DIFF_RECTANGLE
LECC_U3_DIFF_SHRINK
LECC_U3_DIFF_SDR
LECC_U3_DIFF_SIGNATURE
LECC_U3_DIFF_CERT
LECC_U3_DIFF_READ
~~~

本次从空目录顺序重编全部 17 项通过。逐模块在编译前后及全轮结束时核对源文件哈希，未改变。新四项共 30 个 `#print axioms` 均只显示 `propext`、`Classical.choice`、`Quot.sound`。这里的 30 是检查项数。没有把程序穷举当作 Lean 内核定理。

| 新文件 | 检查项 | SHA-256 |
|---|---:|---|
| [SDR](LECC_U3_DIFF_SDR.lean) | 8 | `A3FA443724359D77B62F27166649001A15B7BDDC5A23FBC2849F0123A1C061ED` |
| [SIGNATURE](LECC_U3_DIFF_SIGNATURE.lean) | 5 | `29590666FB74F637D7E16719226D67ACCC47E94F7A1B2516504BFC9A94D2AE26` |
| [CERT](LECC_U3_DIFF_CERT.lean) | 7 | `62860A52D80D772AE8CC1913C4C860265D7AA8AA7284E9C95DD4E740AB713FB8` |
| [READ](LECC_U3_DIFF_READ.lean) | 10 | `3DF9E6F8E8720E84F0C03A9A5B0AF597BF7DA597331266C83BD4909C891E0A64` |

检索记录与纸笔稿同轮，见[手证 §5](LECC_U3_DIFF_DELTA_HAND.md)。本地形式化由作者执行，未作独立审稿。没有断言所有极小坏图含这一片，也没有证明严格少边命题对所有边数成立。
