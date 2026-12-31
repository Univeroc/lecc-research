# Verification record · 核验范围

This record covers the 30 December 2026 manuscripts. The source files were rechecked on 31 December in a separate build directory using Lean 4.14.0 (410fab728470) with Mathlib v4.14.0. The finite version of Hall's theorem came from that Mathlib source tree. The ten project modules compile with warnings treated as errors.

[Raw axiom reports and source hashes](verification/build.txt) · [Rebuild script](scripts/check.py) · [Main page](README.md)

## What was checked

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
