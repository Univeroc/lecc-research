# 三项候选归约 · Three candidate reductions

**陈冯鹏宇（Univeroc）** · 2026-12-26 · OpenAI Codex 辅助研究与形式化

[中文首页](../README.zh-CN.md#candidates) · [English](../README.md#candidates) · [核验范围](../VERIFICATION.md#candidates) · [四项已列 A 的归约](../reductions/README.md)

这里的“候选”指项目内部的贡献评级仍待确定。V4 指所列 Lean 命题已通过内核检查，V1 指已有作者自查。三项不加入正式 A 级计数。前两项共用一条证明链，第三项是另一份手证。

| 题目 | 能从一般证明中去掉的情形 | 证据 |
| --- | --- | --- |
| [局部色数上界](LECC_LOCAL_STAR.md#theorem) | 普通 $k$ 边可染、每表恰 $k$ 项时，$k\ge3$ 可只处理每点关联表总共至多 $\lfloor k^2/2\rfloor$ 色的图。三列表时每点至多四色，全图色名不限。 | 候选 A / V4，[LocalStar](lean/LocalStar.lean) |
| [等量分组](LECC_PALETTE_BLOCKS.md#remaining) | 在局部上界内，可再排除存在一个真色集、与每张表都恰交 $a$ 项的实例，其中 $0<a<k$。两组不要求等大。 | 候选 A / V4，[PaletteBlocks](lean/PaletteBlocks.lean) |
| [指定空边跨表](LECC_CROSSING_TRANSFER.md) | 若 $T_k$ 失败，则能选出一张满足正文条件的坏图和一个起点。对该边的每份删边解，都能在 $8(4k+1)$ 步内把空位移到不同列表。 | 候选 A / V1，[八点构件核对程序](scripts/check_transfer.py)和[输出](verification/transfer.txt) |

前两项形式化的是**等价归约**。缩小后的全称命题仍需证明。第三项允许换图，不保证原图阶数最小，移动后仍有一条边未染。

## What the proofs establish

Let $T_k$ denote the static list edge-colouring assertion for finite loopless multigraphs with an ordinary proper $k$-edge-colouring and exactly $k$ colours per list. Parallel edges have distinct identities.

1. **Local palettes.** In proving $T_k$ for $k\ge3$, it suffices to bound the union of the incident lists at each vertex by $\lfloor k^2/2\rfloor$. This does not bound the union over the entire graph.
2. **Splitting the palette.** The full target is equivalent to the remaining cases with $k\ge3$ satisfying the local bound and admitting no set of colours that meets every list in exactly $a$ entries for a common $0<a<k$. The proof uses the first reduction and induction on $k$.
3. **Moving an uncoloured edge across a list change.** If $T_k$ fails for $k\ge3$, there is a simple triangle-free counterexample with the local bound, colourable after deletion of any edge. One can specify a starting edge at a vertex of degree $k-1$ before choosing the deletion colouring. From every such colouring a sequence of at most $8(4k+1)$ unique-blocker moves reaches an edge with a different list. The construction gives separate starts for each list at each mixed vertex. A move preserves the number of uncoloured edges.

## Reproduce the checks · 复核

This directory is a self-contained Lake project pinned to **Lean and Mathlib v4.35.0**. The parent project uses Lean 4.14.0. With Elan, Git and Python 3.11 installed, run the following commands from the repository root.

~~~sh
cd candidates
lake update
lake exe cache get
lake build
lake env python scripts/check.py
python scripts/check_transfer.py
~~~

The [Lean log](verification/build.txt) records **12 distinct axiom reports** across the [general specification](lean/GeneralListEdgeColoringSpec.lean), [local bound](lean/LocalStar.lean) and [palette split](lean/PaletteBlocks.lean). The main equivalences are `LECC.LocalStar.target_iff_local` and `LECC.PaletteBlocks.target_iff_remaining`. Supporting statements include the cubic specialization, smaller parameters, and single-edge requests under additional hypotheses.

The [Python check](scripts/check_transfer.py) uses the standard library with assertions enabled. It compares two enumerations of a fixed eight-vertex gadget and checks six paths. Its [output](verification/transfer.txt) covers the finite calculations only. There is no Lean verification of the full third reduction here.
