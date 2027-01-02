# Verification record · 核验范围

The Lean checks in the root package cover the local formalizations accompanying the 30 December 2026 manuscripts. The source files were rechecked on 31 December in a separate build directory using Lean 4.14.0 (410fab728470) with Mathlib v4.14.0. The finite version of Hall's theorem came from that Mathlib source tree. The ten project modules compile with warnings treated as errors.

[Raw axiom reports and source hashes](verification/build.txt) · [Rebuild script](scripts/check.py) · [Main page](README.md)

<a id="nested-triangles"></a>
## Iterated triangle expansions · 任意层三角形展开

The [manuscript](research/audit/LECC_NESTED_TRIANGLES.md) concerns subcubic bipartite base multigraphs. To reproduce its finite lemmas from the repository root with Python 3.11 and assertions enabled, run

~~~sh
cd research
python -I -B audit/verify_nested_triangles.py
python -I -B audit/check_nested_sets.py
python -I -B verify_archive.py
~~~

The [recorded output](research/audit/verification_nested_triangles.txt) distinguishes 417 three-line inputs, 103 symmetry classes and 24 exceptional labelled transitions in the marked case. The set implementation enumerates 2,971 list-equality patterns and rechecks the template transitions. Both scripts use the same template data. The second does not repeat the initial 417-input classification. Neither checks the full graph induction or the proof using stable matchings. The last command checks the archive files only.

[两份程序的分工](research/AUDIT_LOG.md#nested-triangles-jan02)及[档案清单](research/MANIFEST.tsv)分别记录计算的数学含义和文件内容。整证尚未独立审稿，未作 Lean 形式化。此次发布没有为历史源码重新编译全部 Lean 工程。

<a id="two-factorizations"></a>
## Two 1-factorizations · 两份完美匹配分解

The [v0.5.0 manuscript](papers/two-factorizations/LECC_TWO_FACTORIZATIONS.pdf) gives a hand proof for all $k\ge 3$ under the stated factorization hypothesis. It awaits independent review. There is no Lean verification of the full proof.

The [Python script](papers/two-factorizations/check_two_factorizations_table.py) checks the root-of-unity averages and table entries in Section 4 for each $k$ from 3 through 20. It fixes one node by rotation, enumerates the other nodes used by each term and reduces integer polynomials modulo the corresponding cyclotomic polynomial. Run from the repository root with Python 3.10 or later and assertions enabled.

~~~
python papers/two-factorizations/check_two_factorizations_table.py
~~~

程序只检查指定次数下的单位根平均值和表项。任意 $k$ 的恒等式及其在图上的应用由正文手证，整篇尚未独立评审或完整形式化。

<a id="special-cases"></a>
## Two special cases · 两类完整染色结论

The [special cases package](special-cases/README.md) in v0.4.0 has a separate build and two independent sets of hypotheses.

| Proof | Scope | Evidence |
| --- | --- | --- |
| [Six endpoints per component](special-cases/LECC_SIX_TERMINALS.md) | A matching omits one colour. Each component of the remaining graph has at most six endpoints. The graph is loopless, cubic and ordinarily three-edge-colourable. | [Lean 4.35.0 theorem](special-cases/lean/LECC_OMIT_SIX.lean), [38 modules and 95 axiom reports](special-cases/verification/build.txt) |
| [Two-row and four-omission variants](special-cases/LECC_MATCHING_OMISSIONS.md) | Ordinary three-edge-colouring required. The graph may be subcubic. The missing edges must form a matching. | [Lean declarations](special-cases/lean/LECC_MATCHING_OMISSIONS.lean) in the same 38 modules |
| [Independent diamond chains](special-cases/LECC_DIAMOND_TRANSFER.md) | Arbitrary three-element lists on three specified seed families. The lengths are unrestricted. | Hand proof with [finite H1 checks](special-cases/verification/diamond_seeds.txt) and [H2 witnesses](special-cases/verification/diamond_transfer.txt) |

The [Lean audit](special-cases/scripts/check.py) rebuilt every module in a fresh directory using prebuilt Mathlib v4.35.0. The 95 reports include the candidate package's 12. Only subsets of the three standard axioms were accepted. The [finite pairing example](special-cases/LECC_SIX_TERMINALS.md#limit) is outside the Lean proof.

The diamond verifiers compare two coefficient algorithms on 6,676 seed calls and 34,176 deletion entries. These are cross-checks in the same project. The passage to arbitrary chain lengths uses a proof by induction and Galié's one-diamond theorem. The [v0.4.1 supplement](special-cases/LECC_DIAMOND_LOCAL.md) formalizes the local expansion of the four stars, the transfer of row certificates for arbitrary exterior data, and the linear contradiction given the support equations. The [standalone file](special-cases/LECC_DIAMOND_LOCAL.lean) imports only Std. Its [42 reports](special-cases/verification/diamond_lean.txt) are separate from the 95 omission reports. Identifying the graph with the exterior data, deriving the support equations, checking the seed graphs and proving the induction on graphs remain outside that file. The diamond result has no complete Lean proof in this version. [Commands and coverage](special-cases/README.md#run).

<a id="reductions"></a>
## Hand-checked reductions · 四项结构归约的核验范围

The four [structural reductions](reductions/README.md) in v0.2.0 are hand proofs. The internal grade A describes the contribution to a proof strategy. V2 describes a step-by-step review of the reasoning and hypotheses within the project. These grades carry no external peer-review or Lean certification. The original numbering is retained in edited excerpts. Their supporting arguments do not add to the count of four.

| 结果 | 项目内逐步核对的范围 | 限制 |
| --- | --- | --- |
| [无非平凡紧奇割](reductions/LECC_TIGHT_CUT_REDUCTION.md#statement) | §§1–4 的补度、四口件、实际列表的双向传递及逐割计数 | 不保留最少边反例的阶。一般度数允许小偶割。 |
| [三列表放大](reductions/LECC_KELSHI_PACKING.md#cubic) | 定理二的六口传色、割界、围长与所有极大匹配共用的坏块计数 | [外部存在性输入](reductions/LECC_KELSHI_PACKING.md#snark)取自 Karabáš 等的论文。定理一使用另一类序列。 |
| [先染二部本体](reductions/LECC_RESERVE_F_LAST.md#reachability) | 全部接线版本的费用等式、起点任意性、三色及六个端点的计数 | 未证明未变换本体可无损染满。没有单调性结论。 |
| [逐色扩张与读回](reductions/LECC_DISTANT_JUNCTIONS_expansion.md#original) | 定理 1、任删同岸边后的扩张、指定空位、[定理 3 的星记录](reductions/LECC_DISTANT_JUNCTIONS_ports.md#ports) | 距离门槛须事先固定。初次整理可能涉及全图。此后单次改星才有统一改边上界。 |

The [three-layer argument](reductions/LECC_SIX_PORT_LIFT.md) is a technical input. The [cut](reductions/LECC_DISTANT_JUNCTIONS_cut_check.md) and [incidence](reductions/LECC_DISTANT_JUNCTIONS_incidence_check.md) notes examine specific steps given the stated construction. None of the four reductions are counted in the 74 axiom reports below.

<a id="candidates"></a>
## Candidate reductions · 候选归约

The [candidate package](candidates/README.md) in v0.3.0 uses Lean 4.35.0 (eb6cafb7290e) and Mathlib v4.35.0 (56a005855ea1). The [script](candidates/scripts/check.py) rebuilt all three files in a fresh directory against a prebuilt Mathlib tree, treating warnings as errors. The [12 reports](candidates/verification/build.txt) list only the three standard axioms used in the root project. An internal V4 label refers to the precise formalized statements.

| 文件 | 声明报告 | 检查内容 |
| --- | ---: | --- |
| [GeneralListEdgeColoringSpec](candidates/lean/GeneralListEdgeColoringSpec.lean) | 1 | 使用普通色数最优值的题面和给定普通染色见证的题面等价。 |
| [LocalStar](candidates/lean/LocalStar.lean) | 2 | 局部色数上界的全称等价与三列表特化。 |
| [PaletteBlocks](candidates/lean/PaletteBlocks.lean) | 9 | 剩余命题与一般目标等价，以及分组、基例和有条件的单边请求。 |

The [crossing manuscript](candidates/LECC_CROSSING_TRANSFER.md#check) is V1, a hand proof with author checks. The [finite program](candidates/scripts/check_transfer.py) in the public package matched both enumerations and verified all six paths. See the [recorded output](candidates/verification/transfer.txt). No claim about arbitrary graph sizes follows from that computation alone. The proof for general parameters is in the manuscript.

## What was checked in the Lean 4.14.0 project

Each row counts distinct declarations named by `#print axioms`. The count measures the scope of this audit. Some declarations are intermediate lemmas. Their precise hypotheses are in the source.

| Lean source | Reports | Statement checked at this level |
| --- | ---: | --- |
| [STAR_SCREEN](lean/LECC_STAR_SCREEN.lean) | 12 | Matching and deletion criteria, single-hole Hall obstructions and capacity inequalities |
| [STAR_SCREEN_LIMIT](lean/LECC_STAR_SCREEN_LIMIT.lean) | 7 | Local constraints for the family illustrating the limit of a deletion test |
| [STAR_SCREEN_PANEL](lean/LECC_STAR_SCREEN_PANEL.lean) | 6 | Regular bipartite panels, profiles with repeated colours and reconstruction from capacities |
| [ALL_ROOT_ASSIGNMENTS](lean/LECC_ALL_ROOT_ASSIGNMENTS.lean) | 10 | Joint requests and the constraints for mixing two choices |
| [ROOT_AGREEMENT](lean/LECC_ROOT_AGREEMENT.lean) | 6 | Per-arm witnesses and agreement on a common exterior |
| [ROOT_TRIANGLE](lean/LECC_ROOT_TRIANGLE.lean) | 3 | The local matching problem on the indicated triangle |
| [ROOT_EVEN_PATH](lean/LECC_ROOT_EVEN_PATH.lean) | 5 | Forced chains, parity and alternatives for endpoint requests |
| [ROOT_BRANCHES](lean/LECC_ROOT_BRANCHES.lean) | 8 | Relations at branch vertices and a two-choice restriction |
| [ROOT_UNIQUE](lean/LECC_ROOT_UNIQUE.lean) | 9 | Matching and recursive uniqueness on the stated interface |
| [ROOT_CYCLES](lean/LECC_ROOT_CYCLES.lean) | 8 | Conditional transfer and bounds on recorded segments |
| **Total** | **74** | **25 on the local deletion model and 49 on joint requests** |

For each report the script accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. It checks declaration names against the source, checks the count per module and rejects duplicate names. SHA-256 digests use LF line endings. The build log can be regenerated with `lake env python scripts/check.py --write`.

The supplied log was generated using a local prebuilt Mathlib environment. The formal files are identical in mathematical content to the project sources of 30 December. The public notes have updated navigation and scope markings. References to earlier unpublished project notes are contextual, and arguments relying on those notes require their stated assumptions.

## 手证与形式化的界线

- [单点判据第 8 节](notes/LECC_STAR_SCREEN.md#checks)区分局部匹配条件与图上构造。[收缩稿末节](notes/LECC_STAR_SCREEN_CUTS.md#end)说明哪些读回条件必须先提供。
- [根色比较第 7 节](notes/LECC_ALL_ROOT_ASSIGNMENTS.md#checks)列出图论推理和局部形式化之间仍需手证的步骤。尤其是将分歧树变成递归接口、证明所有极小图都能提供所需外侧，不由局部源码保证。
- 单空改色、全长表极小反例的桥界、边界表、两行避色和条件证明图均按手证或待证目标阅读。本文档没有把它们计入 74 项检查。验证声明的公理依赖也无法替代对题目翻译的独立审查。

<a id="scope"></a>
## 适用范围和更正

1. 从给定两端口解逐边混合，可能保留全部需要改变的固定臂。不能由这些解本身推出指定循环外还有解。见[逻辑依赖](notes/LECC_D4_DEPENDENCIES_2026-12-30.md#audit)。
2. 全部试探受阻和全部试探可换没有穷尽情形，部分受阻仍需处理。即使一组试探都能交换，也要另核树定理的前提。见[交换的限制](notes/LECC_ROOT_SWITCHES.md#gap)。
3. [普通行稿第 9 节](notes/LECC_EARLY_ROWS.md#splitports)扩大了可用位置，但其非空删边前提已允许直接归纳。它没有对最少边反例给出新的排除。
4. [全长表手稿中的反例](notes/LECC_FULL_DOSSIER.md#maxcut-note)撤回局部最大割与该端点排序必然成功的判断。局部方法失败的图可能仍可正常列表染色。

The original project uses the word “row” for a colour class of an ordinary edge-colouring. An ordinary row label and a true colour in a given list play different roles throughout.
