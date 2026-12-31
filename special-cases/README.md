# 两类完整染色定理 · Two special cases of static list edge-colouring

[返回项目](../README.zh-CN.md) · [Project home](../README.md) · [English](#en) · [复核 / Reproduce](#run)

给定每条边的三元表，下面两类条件都能保证**全图每条边取到表内颜色，且共端的不同边异色**。第一类限制列表的分布，第二类限制图的构造。两类各自成立，使用时无需同时满足。

<a id="six"></a>
## 一　某个颜色只在匹配上缺席

设有限三正则无自环多重图有普通三边染色。平行边分别计。若存在颜色 $a$，使不含 $a$ 的边组成匹配 $D$，并且删去 $D$ 后的**每个连通分量最多含六个 $D$ 的端点**，则整图有正常列表边染色。按顶点计数，一条缺席边的两端在同一分量内时计两个。全图缺席边总数可以任意大。

证明把缺席边的端点分组，先用 Hall 定理为每条缺席边选一个接收端，再按选中的端点调整普通三边染色。给一行边统一用 $a$，余两行分成路和偶圈。先选好各条接收路的起色，沿路染色时为缺席边保留可用色，最后一起补回。

| 结果 | 证明 | Lean 4.35.0 |
| --- | --- | --- |
| 每分量六端点及更宽的逐分量条件 | [六端点定理](LECC_SIX_TERMINALS.md) | [sixTerminals、Board.adaptive](lean/LECC_OMIT_SIX.lean) |
| 每分量四端点与普通行选择 | [四端点论证](LECC_OMITTED_PORTS.md) | [fourTerminals](lean/LECC_OMIT_ROOM.lean) |
| 次三度图的两行条件，含缺席匹配至多四条的情形 | [两行论证](LECC_MATCHING_OMISSIONS.md) | [thinOmissions、fourOmissions](lean/LECC_MATCHING_OMISSIONS.lean) |

这里的次三度版本仍要求有普通三边染色。六端点定理没有证明任意缺席匹配都能处理。[九端点例子](LECC_SIX_TERMINALS.md#limit)说明固定分组的局限，例图本身可染。

<a id="diamonds"></a>
## 二　三张种子图上任意多条菱形链

从 [8、10、16 点的三张指定三正则图](LECC_DIAMOND_SEEDS.md#graphs) 中任选一张，对每一条原边各自选任意非负长度，换成相应长度的菱形链。允许相邻边同时替换，也允许全选。得到的图对**任意静态三元表**都有正常列表边染色。因此列表边色数与普通边色数都为三。

[定理与证明](LECC_DIAMOND_TRANSFER.md) · [中文导读](LECC_DIAMOND_TRANSFER.md#zh) · [种子证明](LECC_DIAMOND_SEEDS.md) · [传递证书](verification/diamond_transfer.txt) · [局部 Lean 证明](LECC_DIAMOND_LOCAL.md#zh)

这是手证和有限程序核验结合的无限族定理。Lean 已核验四颗新星的局部恒等式和模三行空间的传递，整条图论证明尚未形式化。单次替换使用 Galié 的定理。本文给出多条原边连续替换时，如何把删边后的短表证书传到下一步。没有要求任何指定颜色在大部分列表中出现。

**一般静态 LECC 和任意普通三边可染三正则图的三列表问题仍未解决。**

<a id="en"></a>
## English guide

These are two ways to guarantee a colouring of **every edge** from its prescribed list. They have separate hypotheses.

1. **A restriction on the lists, with a Lean proof.** Let a finite loopless cubic multigraph admit an ordinary proper three-edge-colouring. Give each edge a three-element list. Suppose the edges omitting some colour $a$ form a matching $D$. If each component of $G-D$ contains at most six vertices incident with $D$, the lists admit a proper edge colouring of $G$. Both ends count if a deleted edge lies within one component. There is no global bound on the size of $D$. The [Lean statement](lean/LECC_OMIT_SIX.lean) is `LECC.OmitRows.sixTerminals`. Its proof first chooses receiving endpoints by Hall's theorem, then adjusts the ordinary colour classes in each component. One class gets $a$. The other two form paths and even cycles on which the starting colours can be coordinated before the matching is restored.
2. **A restriction on the graph, with arbitrary lists.** In each of [three specified cubic seeds](LECC_DIAMOND_SEEDS.md#graphs), independently replace every original edge by a chain of any nonnegative number of diamonds. [The theorem](LECC_DIAMOND_TRANSFER.md#statement) gives list chromatic index three throughout these infinite families. The [seed calculation](LECC_DIAMOND_SEEDS.md#counts) and [102 deletion witnesses](verification/diamond_transfer.txt) concern finite data. The transfer and induction for arbitrary lengths are on paper.

The [two-row variant](lean/LECC_MATCHING_OMISSIONS.lean) allows any finite loopless multigraph with an ordinary three-edge-colouring. It suffices that $D$ is a matching and two ordinary colour classes each meet it in at most one edge. Another sufficient condition is that $D$ is a matching of size at most four. These theorems leave general static LECC and the unrestricted cubic case open.

<a id="run"></a>
## 复核 · Reproduce

Run the following commands from the repository root with Elan, Git and Python 3.11 or later. The Lean package here pins Lean and Mathlib to 4.35.0. Its own directory matters because the repository root uses another version.

~~~sh
cd special-cases
lake update
lake exe cache get
lake build
lake env python scripts/check.py
~~~

The [audit script](scripts/check.py) recompiles the 38 modules into an empty temporary directory and checks 95 distinct declarations. The [record](verification/build.txt) includes source hashes and printed axioms. The first three modules and their twelve reports are shared with the [candidate package](../candidates/README.md). A prebuilt Mathlib tree was used for the recorded run. Only subsets of `propext`, `Classical.choice` and `Quot.sound` are allowed.

The [diamond supplement](LECC_DIAMOND_LOCAL.md) is a standalone Lean file with only the standard library. In the same directory run

~~~sh
lean -DwarningAsError=true LECC_DIAMOND_LOCAL.lean
~~~

The [42 additional reports](verification/diamond_lean.txt) cover the four local factors, the transport of row combinations with arbitrary exterior weights and the linear implication of the support equations. The derivation of those equations, the conversion from graphs to exterior data, the finite seed calculations and the graph induction remain outside this file.

The finite checks need only the Python standard library. Run them from `special-cases`.

~~~sh
python -I scripts/check_diamond_seeds.py --grid
python -I scripts/check_diamond_transfer.py --cross-check --show
python -I scripts/check_omitted_pairing.py
~~~

- [Seed verification](verification/diamond_seeds.txt) covers 1,246 matching certificates, six repeated-star cases and 6,676 coefficient evaluations checked by two methods.
- [Transfer verification](verification/diamond_transfer.txt) compares 34,176 integer entries and prints each row combination modulo three. The proof explains the four new vertex factors and six pinned triples.
- [Pairing output](verification/pairing.txt) concerns a limitation of one strategy on a larger component. The six-terminal theorem does not depend on that example.

The Lean record covers the omission theorems. The diamond-chain theorem in this package is a computer-assisted mathematical proof. For the full distinction see the [verification notes](../VERIFICATION.md#special-cases).
