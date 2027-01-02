# 统一标记的检查记录与纯匹配证明

接[多行余表与统一口色标记](LECC_U3_DIFF_TRIPLES.md)。本页先给出原稿引理 4 第二步的另一份手证，再按依赖顺序记录 Lean 编译结果。前面模块中保留的数学前提由后面模块逐一证明。最终结论见末节 [ROWS](LECC_U3_DIFF_ROWS.lean) 与 [COMPONENT](LECC_U3_DIFF_COMPONENT.lean)。

在线检查　匹配和所有口色标记均由完整原表决定。  
核定向检查　下文只用二部匹配、集合计数和有限下降。  
DP 检查　所有行的共同漏名必须是同一个真实名字，列、颜色对相同才算同一右点。

## 用闭集合代替行列式

固定原稿 §4 的一列 $i$。沿用第一步得到的匹配 $g$，它给 $A$ 中每行匹配了一个右点，且使用了全部 $p$ 个虚点和全部第 $i$ 列的新增对。记 $U$ 为匹配到其他列的行。则
$$
    |U|=|A|-p-|R_i(A)|.
$$
以下直接把引理 4 的第 2 类名字数量界为 $|U|$。

取这样的名字 $a$ 与见证紧集 $B$。记 $u=u_a(B)$，从紧性知道
$$
      T(B)+p-|B|=u-1.
$$
$B$ 的行可见 $T(B)+p$ 个右点，其中恰有 $u-1$ 个未被 $B$ 自己匹配使用。所有行都漏掉 $a$ 的 $u$ 列都不同于 $i$，每一列都至少有一个新增对，各列的新增对互不相交。故至少有一列 $j$ 的全部 $R_j(B)$ 对都被 $B$ 自己匹配使用。

令 $S$ 为 $B$ 中匹配到第 $j$ 列的所有行。它是 $U$ 的非空子集。对任意 $b\in U$，记 $j_b$ 为所属匹配列，定义
$$
    Y_b=\{(j_b,z): z\in Z_{b j_b}\},\qquad D_b=M_{b j_b}.
$$
有 $|D_b|=|Y_b|$。对上面得到的 $S$，每个 $b\in S$ 都满足 $Y_b\subseteq g(S)$ 且 $a\in D_b$。

称非空 $S\subseteq U$ 闭合，当它对每个 $b\in S$ 都满足 $Y_b\subseteq g(S)$。两个闭合集只要交非空，交集也闭合，因为匹配 $g$ 单射。于是所有包含极小的闭合集两两不交。每个第 2 类名字的见证 $S$ 至少含一个这样的极小集 $C$，且 $a\in\bigcap_{b\in C}D_b$。任取 $b\in C$，
$$
     \left|\bigcap_{r\in C}D_r\right|\le |D_b|=|Y_b|\le |g(C)|=|C|.
$$
把不交的极小集求和，总数不超过 $|U|$，正好给出原稿引理 4 的预算。这条证明对同列各行的新增名字如何重叠没有附加要求。

## 第一个 Lean 模块

[LECC_U3_DIFF_PROFILE.lean](LECC_U3_DIFF_PROFILE.lean) 导入[逐行频次判据模块](LECC_U3_DIFF_FREQUENCY.lean)，以下声明位于 `U3DiffPrivate.Profile` 中。原稿的 $p$ 在代码中是自然数。若全部缺额为负，直接使用 `Inactive`。

* `Witnesses` 是每个失败字给出一个非空行集和公共删名 $a$ 的假设，对应原稿 §2–§3。它使用所有真实余表上的失败，不以一种特定求解算法失败作替代。
* `Estimate` 是原稿 §4 的有限不等式。对于每个非空紧集之并，列新增名数、可能的共同漏名数及 $p$ 的和不得超过并的行数。这里分开计数，即使两类名字恰有重叠也成立。`Upper` 和 `Tight` 展开整数最大值的两个分量，无须在自然数上作截断减法。
* `Estimate.plan` 选择最小可用上界并作出一批标记。`Plan.pack` 证明每次删除一批行，最后剩余行不再给出见证。`Bound.partial` 和 `Bound.bad` 处理见证只与已移除行部分相交的情形。`Estimate.localRule` 在上述两条假设下得到 (2)。
* `Local.join` 把同列无交的两组实际配色合并，同时累加允许的标记数。`Blocks.uniform` 处理任意次这样的合并。`Blocks.embedded` 在普通 $k$ 色见证、无圈及所有严格少边实例均可解的前提下，给出含副本的整个原图的列表解。

在 `audit` 下沿用[逐行频次判据](LECC_U3_DIFF_TRIPLES.md)的依赖目录，用 Lean 4.35.0 执行
```text
lean -DwarningAsError=true -o <产物目录>/LECC_U3_DIFF_PROFILE.olean LECC_U3_DIFF_PROFILE.lean
```
通过。17 项 `#print axioms` 均只出现 `propext`、`Classical.choice`、`Quot.sound`。源码 SHA-256 为 `8E5F600B0CA6227BEF78D69AFF1685CC46667572F0DC98D0745C4792C42A5215`。此模块本身未证明 `Witnesses`、`Estimate` 自动成立，因而没有完成多行数值界的全部 Lean 证明。检索记录与文献限制沿用本轮[原稿 §8](LECC_U3_DIFF_TRIPLES.md)。

## 后续模块已消去 Estimate 前提

[DUAL](LECC_U3_DIFF_DUAL.lean) 给出两条一般匹配引理。`Dual.label_count` 在有限集上选基数最小的闭合集，删除它并对剩下的名字归纳。`Dual.realize` 在普通 Hall 和指定右点也能匹配的条件下，用额外左点补成等大两侧，额外左点只许接非指定右点，得到同时覆盖全部原左点和指定右点的匹配。

[ESTIMATE](LECC_U3_DIFF_ESTIMATE.lean) 将它们用于本问题。`Tags.Balance` 只要求各格 $|P_b\setminus L_{bi}|\le |L_{bi}\setminus P_b|$，等长时由 `Tags.balance` 自动给出。`Tags.scarce`、`Tags.matching` 证明指定右点条件并得到匹配。`Tags.saturated`、`Tags.supply` 证明每个需要计数的名字都拥有闭合集。`Tags.estimate` 合并得引理 4，完全不需要行数与列数的比例。`Tags.localRule` 和 `Tags.leaf` 已把这个结论接到原有模块上。

两个模块按此顺序在 Lean 4.35.0 的同一依赖目录用 `-DwarningAsError=true` 编译通过。全部 12 项 `#print axioms` 均只出现上述三个常规公理。

| 文件 | 检查项数 | SHA-256 |
|---|---:|---|
| [DUAL](LECC_U3_DIFF_DUAL.lean) | 4 | `1AA3AD6C4824CD0A644332972B288B2AE9A6B21D53822D4515AA8BA70F6D1FF4` |
| [ESTIMATE](LECC_U3_DIFF_ESTIMATE.lean) | 8 | `F87A565E43E561A85114D4CAC141434A50703BC00953E0B34E2C1C17EDE29DCC` |

到此原稿 §4–§6 的统一标记与分块归约，已从 `Witnesses` 和各格的大小关系推出。仅从这里的三个模块还不能推出任意 $2k>15(s-1)$ 的余表一定有上述失败见证。

## 统一删名已经形式化

[FLOOD](LECC_U3_DIFF_FLOOD.lean) 和 [NORMALIZE](LECC_U3_DIFF_NORMALIZE.lean) 消除了前述 `Witnesses` 的「同一批参考集」要求。`Normalize.Raw` 只要求任意失败字存在原稿式 (1) 的集合 $B$ 和逐行 $W_b$，可随失败字重新选择。`Normalize.normalize` 根据所有可能见证固定 $P_b$，`Compatible.cert` 把 `Raw` 推成 `Witnesses`，`Normalize.localRule` 和 `Normalize.leaf` 给出分量规则。

代码实现了一个适用范围贴近原稿的替代论证。令 $s$ 为行数，$d=s-1$。若每个候选都只能在至多 $d$ 列有多余项，两个不等核心的并决定参考集。在只含固定行的见证构成的超图中，对任一颜色 $a$ 计算每行额外项不同于 $\{a\}$ 的位置数 $f(b)$。同一见证 $B$ 内 $f$ 的差至多 $|B|$。从行 $r$ 出发逐层扩张，前层为 $U$，本层为 $V$，保留
$$
        \forall b\in V,\qquad f(b)+1\le f(r)+|U|+|V|.
$$
取初值 $U=\varnothing,V=\{r\}$。下一层新点所经见证与 $U$ 不交，且完全含于下一层，故上式归纳成立。停止时得到 $f(b)+1\le f(r)+2s$。若同一分量两行各有一个颜色的失配数至多 $2d$，则这两个颜色必相同，因为宽度条件 $4d+2s\le k$ 保证把两个失配数转到同一行以后和仍小于 $k$。这就给出统一删名。该宽度条件在 $s\ge2$ 且 $2k>15d$ 时自动满足。

两模块在正式路径按下表顺序用同一 Lean 4.35.0 与 `-DwarningAsError=true` 编译通过。9 项公理检查仅含三个常规公理。

| 文件 | 检查项数 | SHA-256 |
|---|---:|---|
| [FLOOD](LECC_U3_DIFF_FLOOD.lean) | 3 | `631AB5856529F7C5AAE5A4352CFE6C0D4BD324BDF028D3ACC8434F62CAAECBF4` |
| [NORMALIZE](LECC_U3_DIFF_NORMALIZE.lean) | 6 | `693E2E9B3A90C2BE03D22FA5D945A76540A56C854652612360293345E9A4AFFF` |

至此上述模块已覆盖原稿 §3–§6 的主要数学推理，仍以 §2 的原始见证 `Raw` 为前提。

## 从表长推出原始见证与严格缩星

[DEMAND](LECC_U3_DIFF_DEMAND.lean)、[FILL](LECC_U3_DIFF_FILL.lean)、[ROWS](LECC_U3_DIFF_ROWS.lean) 消去了 `Normalize.Raw` 前提。固定 $k=n+1$，$s$ 是所选行的行数。行类型为 `Fin n`，列类型为 `Fin (n+1)`，取任意行子集即可。每表至少有 $n$ 项的余表用 `Demand.Solved` 表示每行都在全部列得到互异代表且同列互异。`Demand.Enough` 逐个检验非空行集 $B$ 与各行 $n$ 元核心 $W_b$ 是否有
$$
      |B| \le \sum_i \left|\bigcup_{b\in B}(D_{bi}\setminus W_b)\right|.
$$
代码连空行集也检查，那里两边都为 0。

* `Demand.characterization` 在 $d\ge1$、$s\le d+1$、$2k>15d$ 和余表长度下证明 `Solved ↔ Enough`。当 $s\ge2$ 时取 $d=s-1$。
* 为避免使用未导入的 König 定理，`Demand.partial_sdr` 加 $k-t$ 个虚名，以 Hall 选出至少 $t$ 列的不同真实低频色。设某列集少 $e$ 列，若可用低频色不足 $t-e$ 种，至多有 $5d(t-e-1)$ 个可用低频位置与名字对，而至少有 $(k-e)(t-1)-td$ 对。`reserve_math` 证明矛盾。`Demand.prepaint` 沿预选数递增的次序处理，`Demand.complete` 逐行补完。`complete_math` 给出大缺额行的低频色计数。`Demand.necessary` 证明反方向。
* `Demand.raw` 从失败余表得到上述核心。`Demand.localRule` 输入每格 $k$ 项原表、$s\ge2$ 和 $2k>15(s-1)$，直接返回统一标记结论。这里已不需要假定 `Raw`、`Witnesses`、`Estimate`、预先给定的一份列表解或严格少边归纳假设。
* [COMPONENT](LECC_U3_DIFF_COMPONENT.lean) 以没有内部非平凡分割且与外面同列无交定义相交图的连通分量。`Profile.triples` 专门给出 $k\ge16$ 的三行定理。若 $k\ge8$ 且每个分量都满足 $2k>15(s-1)$，`Profile.Small.uniform` 给出整片统一标记，`Profile.Small.embedded` 在普通 $k$ 色见证和所有严格少边实例均可解的前提下给出原图列表解。`Profile.large_component` 推出最少边坏图的每个这类副本、每种 $k$ 项内子表选择都必须有一个分量满足 $2k\le15(s-1)$。以上命名空间的共同前缀为 `U3DiffPrivate`，`Demand` 在 `Profile` 内。

| 文件 | 检查项数 | SHA-256 |
|---|---:|---|
| [DEMAND](LECC_U3_DIFF_DEMAND.lean) | 5 | `4DAE0B214B044987670F397FBB99927A92ECC5524E2A9B3DAC2E0CE75115309D` |
| [FILL](LECC_U3_DIFF_FILL.lean) | 8 | `F018EAAA7E95DAB2F2ECE15FD2766462F3005EE4EC1E882948A2B519D4B8A874` |
| [ROWS](LECC_U3_DIFF_ROWS.lean) | 11 | `B71F75E5B4041A0BA159A823926A165375515839B8619E7BC5FFE7C74D1254A1` |
| [COMPONENT](LECC_U3_DIFF_COMPONENT.lean) | 6 | `1009D366A5DBBF2C1F05A4F15753943ADABD7C37E12880121E77677778D6BFCC` |

这四个模块按表中顺序以同一编译设置通过。合计从 FREQUENCY、PROFILE、DUAL、ESTIMATE、FLOOD、NORMALIZE 到上述四个，共 10 个模块、77 项 `#print axioms` 检查，仅有 `propext`、`Classical.choice`、`Quot.sound`。77 是检查项数，不能作为独立研究成果数目。每个源码都在正式路径编译，已比对源码哈希与产物时间。

**本阶段边界。** 这里的 Lean 已验证原稿定理 1、定理 2 以及分量都满足数值界时的原图归约。原稿 §6 同时允许某些超出数值界但带私格的分量，当前列出的十个模块未将混合条件的加强版写成一个总定理。没有证明任意极小坏图一定包含 $K_{k-1,k}$，也没有排除大分量，因而没有一般静态 LECC 的形式证明。
