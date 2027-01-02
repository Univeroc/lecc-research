# 任意阶逐行私格的 Lean 核验

2027-01-01 · [纸笔稿与本轮检索](LECC_U3_DIFF_PRIVATE.md) · [原图提取](LECC_U3_DIFF_EMBED.md)

在线检查　先读取实际内表与全部口色，再指定优先处理的真名。  
核定向检查　公共格编号和局部余表长度均在二部子图上核对。  
DP 检查　不同格共用同一真名，选择与擦除均依赖真名相等。

## 已核验的命题

写 $k=n+1\ge 2$。对 $K_{n,n+1}$，每格一张 $k$ 元表。每行选择一个位置 $p_b$，要求其表与所在列的其他每张表均不交。各行指定的位置可以同列，其他格无附加条件。Lean 直接固定每行一个私格，足以涵盖每行至少有一个私格的情形。

* `U3DiffPrivate.Private.iff_clear` 对每个口色字成立。存在同时避开各列口色的内解，当且仅当没有一行的全部余表是同一个 $n$ 元集。此处已把真正的行列冲突都纳入命题。
* `Private.uniform` 只依赖内表，先选 $1\le r\le k$ 和逐列禁名集 $E_i$，满足 $|E_i|+r\le k$。任何口色字在未命中 $E_i$ 的各列上出现至少 $r$ 种名字，就可延拓。对常表行只需排除常字，非恒定行最多一个失败字。
* `Private.strict` 保留外图与实际割边，容许任意列没有割边，也容许外端重合。`Private.embedded` 只需在任意无环多重图中给出子图的顶点嵌入及每对相应端点的一条实际边。假设有普通 $k$ 边染色、每条边至少 $k$ 个候选色，内表能选取满足私格条件的 $k$ 元子表，并且严格少边命题 `LECC.Ports.Smaller k` 成立，便得到原表解。[原图提取中的 `remove_count`](LECC_U3_DIFF_EMBED.lean) 给出少 $k(k-1)$ 条实边。
* `meets_of_failure` 在相同的普通染色、表长与严格少边假设下，若原图无列表解，则对每个这样的子图和**每种**内边 $k$ 元子表选择，存在一行，其中每一格都与同列另一格的子表有交。

没有证明反例必含该子图。以上四项没有形式化纸笔稿的差积展开，也不声明其为真实内解多项式的常数线性组合。

## 模块与编译

使用 Lean 4.35.0，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`，本机 mathlib。沿用[前 17 模块的空目录编译](LECC_U3_DIFF_SDR_CHECK.md)的产物路径，然后依次编译 `LECC_U3_DIFF_EMBED` 和下表四个模块。每项在 `audit` 中执行 `lean -DwarningAsError=true -o <产物目录>/<模块>.olean <模块>.lean`。新四个文件的 24 项 `#print axioms` 均仅用 `propext`、`Classical.choice`、`Quot.sound`。检查项数不代表新增定理数量。

| 文件 | 内容 | 检查项 | SHA-256 |
|---|---|---:|---|
| [REQUEST](LECC_U3_DIFF_REQUEST.lean) | 公共格的稳定匹配、指定一行收到某色 | 7 | `D95C028BA16B49FCEDB3599375E727A6D02C474D780791DDA32CCFE595B2B09A` |
| [MATCH](LECC_U3_DIFF_MATCH.lean) | 去掉预染格之后的普通编号，紧行错排 | 4 | `F47AFF8315BA852ED8FB62E83536B3F703C887F1A2546A3C01307EA9DA154C17` |
| [PUBLIC](LECC_U3_DIFF_PUBLIC.lean) | 公共格先填，私格最后独立补齐 | 8 | `96E0319E297AF47221DBD40C7C58AC49553959AD193EA960BD2CF7720F5B9350` |
| [PRIVATE](LECC_U3_DIFF_PRIVATE.lean) | 统一标记、缩图、接回与极小坏图的必要条件 | 5 | `6FA852887D67186CD1E33138B9FD196C579E19CF40E5D7E05A9B7739E820E3CA` |
