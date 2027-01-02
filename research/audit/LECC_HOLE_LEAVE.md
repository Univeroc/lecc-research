# 同一单空轨道在任意两行之外至少有两条边

2026-12-31，主对话。接[整份行外解的限制](LECC_HOLE_COVERED.md)和[同图跨表](LECC_HOLE_JUNCTION.md)。陈冯鹏宇提出一般猜想及对严格下降的要求，Codex 推导与形式化。一个必要条件，未证明一般 LECC 或三列表 LECC。

在线检查　先读完整套静态表及一份真实删边解，允许撤回已有颜色。  
核定向检查　只在已知有两条普通行的子图上使用二列表可染性。  
DP 检查　移动路径传递同名真色。平行边有不同身份，颜色不能在两端另作对应。

<a id="statement"></a>
## 1　结论与量词

有限无自环多重图有普通正常 $k$ 边染色，每张列表恰有 $k$ 项，假定没有全图列表解。任意指定一份单空解 $(e,c)$，即除了实边 $e$ 以外已经正常按表染好。若空边的一个表色恰被一条邻边占用，把此色移给空边并擦掉供色边。记所有有限次移动中曾经空过的实边集为 $S$。以下所有可达性都从这一份解开始。

**定理。** 若 $S$ 中出现两张不同的表，则对任意可普通分成两条匹配的实边集 $T$，有
$$
 |S\setminus T|\ge 2. \tag{1}
$$
$T$ 可由另一份普通分解取得，也可只在 $T$ 内给出分解。另一个足够前提是有一份可达状态存在三种或更多可移动色。此时即使没有异表也成立。

**保留其余位置。** 可以在第一次到达 $T\cup\{e\}$ 以外的实边 $i$ 时停下，取得一份只空 $i$ 的真实解。$T\cup\{e,i\}$ 外每个原色不变。对三列表，任选一份普通三行及其中一行 $R$，取 $T=E\setminus R$，就能将空位送到 $R$ 中与原空边不同的一条边，保留 $R\setminus\{e,i\}$ 全部真色。特别地，$e\in R$ 时，可在不动该行任何其他已定位置的条件下填好 $e$ 并擦去同一行的另一条边。转移后仍有同一个 $S$。这里 $i$ 由转移取得，不能随意指定，也不能要求不回到上一步。

**与极小性的衔接。** [既有的同图极小反例](LECC_HOLE_JUNCTION.md)在每个异表点的每种表都有一对真实跨表冲突。擦任意一侧都在同一轨道，故在同一 $S$ 上同时有至少三种移动的状态和 (1)。如果只在 $S$ 上重新作普通三边染色，每一行仍至少两条。三列表还有一个逐起点版本，若 $e$ 的表在某端只出现一次，任一 $G-e$ 解从这一端取得一步跨表，因而均满足以上结论。

[两行之外](LECC_HOLE_LEAVE.lean) · [重选起点](LECC_HOLE_REBASE.lean) · [同一极小反例](LECC_HOLE_UNIVERSAL.lean) · [第一次到达行内](LECC_HOLE_FIRST.lean)

## 2　固定一个起点，反设去掉它只需两行

只需证明如下断言。

> 若 $S\setminus\{e\}$ 可以普通分成两行，则从 $(e,c)$ 可达的每份状态都恰有两种可移动色。

每一步可逆，移动回去后原空边上存放什么数都无关。故可在同一轨道重选任意空边为起点。若 (1) 失败，就把唯一的行外边选为 $e$，没有行外边时选任一可达边。用上段断言和[两种移动的同表引理](LECC_HOLE_EXIT.lean)即得结论。重选起点未改变其他已染边上的值。

以下假定 $B=S\setminus\{e\}$ 有两行。把 $e$ 的两端称为根端。$B$ 在每点至多有两条边。在 $S$ 外从未擦掉的边始终固定，记它们在点 $x$ 用的色集为 $C_x$。对 $i=xy\in S$ 记
$$
 K_i=L_i\setminus(C_x\cup C_y).
$$
称 $|K_i|=2$ 为紧，其余称为宽。一个位置取色时只能取 $K_i$ 中的色。

空 $i=xy$ 时，每端都能供色。另一端已用不超过 $k-1$ 色，取该端没用的表色，无解迫使它在本端恰由一条边使用。这条边不接另一端。两端给出不同色，故 $|K_i|\ge2$。一切能供色的边都属于 $S$。恰两种色能移动时，两个端点各用了原表中的 $k-1$ 色，不能移动的 $k-2$ 种表色恰在两端重复。见[端点引理](LECC_HOLE_RIMS.lean)。

**每个 $t\in K_e$ 必出现在某条紧邻边的剩余表里。** 否则令 $e$ 用 $t$，从 $B$ 中所有邻边的 $K_i$ 里扣掉 $t$ 后仍各有两项。两条普通行组成路和偶圈，二列表可染，连同固定外侧即得全图解，矛盾。这个论证允许 $t$ 现在正被邻边占用。[Lean](LECC_HOLE_SPACE.lean)

## 3　沿路走到下一个根端

如果一条空边 $i$ 有一端 $x$ 不是根端，那么 $x$ 只有一条其他 $S$ 边，必能供色。$K_i$ 中的每个色都能移动，因为若仍被重复阻挡，两端都有一条 $S$ 边用它，违反 $x$ 处的唯一供色。于是

1. 两端都不是根端时恰有两种移动，两端固定色集相等。事实上，两端除各自唯一供色以外，其他 $k-2$ 色均由固定边使用。
2. 只有一端是根端时称这条边为端边。空端边若宽，两根侧候选和远端唯一候选都能动。若紧，根侧只有一个能动。若 $e$ 在根侧能动，根侧另一条 $B$ 边的颜色必在 $L_i\setminus K_i$ 内，也必在远端固定色集中。空端边时 $L_i\setminus K_i$ 全部出现在根侧。因此在所有从 $e$ 经该紧端边出发的状态里，根侧另一条 $B$ 边若存在，颜色恒定。因为 $S$ 外占位恒定，$e$ 刚接过的是可移动色，剩下只有这一个位置能容纳那个重复色。

空 $e$ 时选能供色且不平行于 $e$ 的端边 $f$，取 $t$ 给 $e$。沿 $B$ 走，遇到非根端顶点就从另一条边取得唯一供色。因每个这样的点度至多二，不会在回到根端之前重复进入。最终到另一条端边 $h$。$f$ 远端的固定色集没有 $t$，沿途这个集合不变，所以在 $h$ 处能把 $t$ 从 $e$ 移给 $h$。确实，若 $e$ 不能供色，只能是两种移动模式，此时 $t$ 必被 $h$ 远端的固定边重复。这个证明也允许路只有两条边。我们称这一串实际移动为一次返回。

返回后 $e$ 又空，$h$ 取原 $f$ 色，$f$ 的色也变了。相邻 $e$ 的其他边全没动。整段可以反走。从根端切开 $B$，不同路段不交，故给定 $f$ 的另一端边 $h$ 是确定的，不依赖真色。形式化用有限边集合逐步延长和双向封闭性，见 [Strand](LECC_HOLE_STRAND.lean)、[Trace](LECC_HOLE_TRACE.lean)、[Return](LECC_HOLE_RETURN.lean) 和[固定色集](LECC_HOLE_WALL.lean)。

**不可能折回同一个根端。** 否则 $f,h$ 共一个根端，二者的远端固定色集相同。若 $f$ 紧，出发时 $h$ 色就在这个集合内，与 $h$ 的合法性冲突。反走说明 $h$ 也不紧。另一根端也能出发，且这次只能折回该端，因为第一侧的两个位置都已占用。四个位置于是全宽，违反第 2 节的紧邻边要求。[Lean](LECC_HOLE_OPPOSITE.lean)

## 4　空原边时只有一段路能向它供色

取一次从 $f$ 到 $h$ 的返回，根端依次为 $u,v$。出发时 $f$ 用 $t$，返回后 $h$ 用 $t$。至少一头紧。否则，出发时把 $t$ 给 $e$ 后，若 $u$ 侧存在紧邻边 $p$，必可把 $p$ 的色移给宽的 $f$。此时 $p$ 为空，$u$ 侧 $f$ 可供色，另一端也有一条不经过 $u$ 的供色边。这已用完两个选择，$e$ 上的 $t$ 不属于 $K_p$。这段论证也适用于 $p$ 与 $e$ 平行的情形。反走在 $v$ 侧同样排除所有紧邻边包含 $t$，与第 2 节矛盾。[Lean](LECC_HOLE_CROSSING.lean)

在同一份空 $e$ 的状态下，假定还有另一段路可供色。走完第二段，$f,h$ 没变。原来的 $f$ 若不能再供色，原 $t$ 必已被 $v$ 侧一个新颜色重复。那条重复边也不能供色，$v$ 侧必须另有非平行的供色边，只能是 $h$。所以第一段始终至少一头可向 $e$ 供色。

选第一段的紧端。无论从哪头进入第一段，必要时作一次返回就能让紧端向 $e$ 供色，且不影响第二段。由第 3 节，在紧端那个根端，第二段的端边颜色应恒定。但走第二段恰好改变了它，矛盾。故原来只有第一段可供色，两端都必须能供。这里先只比较非平行端边。[固定取色](LECC_HOLE_FIXED.lean) · [可移动性](LECC_HOLE_PARTNER.lean) · [唯一一段](LECC_HOLE_UNIQUE.lean)

## 5　两头都紧，且没有平行的可达边

若 $f$ 宽，则 $u$ 处必另有一条 $B$ 边 $p$，否则端边空时凑不出三个不同供色者。比较上述返回前后的两份状态。两次都可以从 $f$ 把色给 $e$，再从 $p$ 把色给 $f$。得到两份空 $p$ 的状态。此时 $e$ 上颜色不同。

* 若 $p$ 不与 $e$ 平行，它在另一段上。除 $e$ 外，$p$ 相邻的所有边在这两份状态中颜色相同。根侧的 $f$ 接到了同一个 $p$ 色，远端若能碰到返回路径则 $p$ 也在该路径上。若第一份状态里 $e$ 的颜色能给 $p$，它在第二份状态中已解除阻挡，可直接补上。否则 $p$ 只有两个可移动色，$e$ 色在 $L_p\setminus K_p$ 中。该集合在两份状态中都必须出现在 $u$，其他根侧位置都没变，故 $e$ 也不能变色。两种都矛盾。[Lean](LECC_HOLE_SURPLUS.lean)
* 若 $p$ 平行于 $e$，另一头 $h$ 紧。在第一份空 $p$ 的状态里，$v$ 侧不经过 $u$ 的那条供色边只能是 $h$。取它的色给 $p$，空 $h$。此时 $p$ 能移回，远端也有供色边，故 $e$ 上的 $t$ 不能在 $K_h$ 里。但原返回已让 $h$ 合法使用过 $t$，矛盾。[Lean](LECC_HOLE_TWIN.lean)

由此 $f$ 紧。逆向看 $h$ 也紧。若 $B$ 中还有与 $e$ 平行的边 $p$，设它在出发时用 $w$。由两头都紧及第 3 节，$w$ 不在 $K_f,K_h$ 中。临时把 $B$ 中 $p$ 的表设为出发时 $f,h$ 的两色，其余边用 $K$，每边至少两项，故可染。把临时 $p$ 色给 $e$，再把 $p$ 恢复为 $w$。因为临时色是 $e$ 可移动的颜色之一，区别于 $w$，且 $B$ 中除 $p$ 外只有 $f,h$ 碰到这两个根端，所以一切合法，矛盾。故没有这样的 $p$。[Lean](LECC_HOLE_PARALLEL.lean)

## 6　覆盖全部移动

空 $e$ 时恰有两个选择。从此开始保持下述条件。只要当前空边 $i$ 不等于 $e$，$e$ 上的色就不在 $i$ 的任一非根端固定色集中。刚从 $e$ 出发时成立。若 $i$ 不接根端，沿固定色集相同的内点前进即可。若 $i$ 接根端，则它可以向 $e$ 返回空位，理由同第 3 节。反过来看得到一次以 $i$ 为出发端的返回，故 $i$ 紧。它的两个选择是回到 $e$ 或从非根端继续走，不可能横移到另一个根侧位置。条件在每一步保持，由此任意长序列都只会遇到恰有两种移动的状态。第 2 节的断言得证。

<a id="limit"></a>
## 7　边界与核对

旧稿[可达区域定理](../A53/LECC_HOLE_PROPAGATION.md)在简单图上要求每个圈经过受阻点，另对从缺度点出发的无三角形三列表图给出分支下界。本稿允许平行边、没有缺度要求和三角形限制，结论是每份给定单空解对应的两行之外的计数。没有声称它比旧稿的所有结论强。仅有至少三个移动选择时，下一次移动仍可退回。若 $S$ 没有异表也没有三种移动，定理不作断言。未证明所有单空轨道都跨表。

**本轮查新。** 查过一般静态猜想和行外重选、指定颜色、Kempe 交换、路圈、匹配与可变列表，[arXiv 美式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20coloring%22)与[英式](https://export.arxiv.org/api/query?search_query=all:%22list%20edge%20colouring%22)、Palomar [英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)和[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)及近期条目、GitHub 目录和相关代码。对照 [Goldbach 的单空转移](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring/OneHoleTransfer.lean)等 23 份直接源码、[Goel 的交叉与圈稿](https://github.com/david44hello/paper_three_list_edge_colouring_crossings_cycles/tree/4edef65eb7eff20cd71583ea46e089a5bd43a8e9)等。未发现可直接援引的一般静态解。未复编所有外部代码，检索可能有遗漏。

**Lean 主声明。** 统一在 LECC.Hole 下。Instance.leaveTwo、Instance.leaveFork 给出原空边之外的一次可达性。Instance.pairOutside 给出 (1)，Instance.everyRow 允许区域内的独立三行，Instance.rowFromSingle 是表只出现一次的版本。Junction.Least.doubleReach 保留原极小反例的选取权限。Instance.firstOutside、Instance.rowTransfer 保持行外位置和同一可达区域。最后两条返回的解只保证存在并满足保留条件，没有要求所有同一空边的解均可互相到达。

按[原一般规格](GeneralListEdgeColoringSpec.lean)编译。Lean 4.35.0，Mathlib v4.35.0。将空输出目录及依赖的预编译目录加入 LEAN_PATH，在本目录对每个模块顺次运行 `lean -DwarningAsError=true -o <输出目录>/<模块名>.olean <模块名>.lean`。

```text
GeneralListEdgeColoringSpec
LocalStar
PaletteBlocks
LECC_STAR_PORTS
LECC_LOCKED_PAIR
LECC_HOLE_RIMS
LECC_HOLE_ORBIT
LECC_HOLE_EXIT
LECC_HOLE_FORK
LECC_HOLE_JUNCTION
LECC_HOLE_COLLISION
LECC_HOLE_CROSS
LECC_HOLE_LEAST
LECC_HOLE_SPACE
LECC_HOLE_LANES
LECC_HOLE_WALL
LECC_HOLE_STRAND
LECC_HOLE_TRACE
LECC_HOLE_RETURN
LECC_HOLE_CROSSING
LECC_HOLE_FIXED
LECC_HOLE_OPPOSITE
LECC_HOLE_PARTNER
LECC_HOLE_UNIQUE
LECC_HOLE_SURPLUS
LECC_HOLE_TWIN
LECC_HOLE_PARALLEL
LECC_HOLE_LEAVE
LECC_HOLE_REBASE
LECC_HOLE_UNIVERSAL
LECC_HOLE_FIRST
```
