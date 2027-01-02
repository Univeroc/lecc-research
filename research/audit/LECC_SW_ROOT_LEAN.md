# 静态 LECC 的连通短星归纳入口

2027-01-01 北京时间 · SW_ROOT_LEAN · Lean 4.35.0 · 结果为归约和小图取解权限。一般静态列表边染色猜想仍待证。

## 已完成

**一般规格与对所有行数成立的连通正度短星命题等价，两个方向都已在 Lean 中接通。** 取任意固定的普通行数 $k$。若有 $m$ 条实边的全长坏例，就有同一 $k$ 的连通短星坏例，在所有这类坏例中实边数最少，且边数至多 $(4k+2)m$。若输入已经连通并有正度缺度点，上界直接是 $m$。重新取最小时允许换图、换根、换表。前一个界的扩图不能用于同阶边数归纳。

| 交给主线的 Lean 接口 | 作用 |
|---|---|
| [主文件](LECC_SW_ROOT_LEAN.lean)的短星定义与小图权限 | 命名空间 `LECC.SWRoot`。`of_full_bad` 从带缺度根的全长坏例进入，`Least.restrict`、`Least.near`、`Least.avoid`、`Least.arm` 分别交付真边子集、删一边、单邻点逐边避色、单臂指定色的解 |
| [四口件](LECC_SW_ROOT_LEAN_PORT.lean) 的 `Port.from_bad` | 输入仅用项目规格中的无自环、普通 $k$ 行、表长至少 $k$ 和无解。去掉连通和缺度前提。`Port.target_iff_no_least` 将原始 `Target` 等价为对所有 `k, cap` 都有 `¬ HasLeast k cap` |
| [有限顶点和双副本接口](LECC_SW_ROOT_LEAN_LINK.lean) 的 `Least.finite` 与 `below_iff_twin` | 去掉闲置顶点标签，保留边类型、表和全部正常染色。严格少于 $n$ 边的 `Below k n` 与 `LECC.Twin.Small k n` 同界等价。拿到 `H : Least k g p L` 后可直接用 `H.smaller.twin` |

`target_iff_twin` 的完整结论为 `LECC.General.Target ↔ ∀ k n, LECC.Twin.Small k n`。它没有给出右侧的无条件证明。

## 查重、查新和适用范围

查阅了 [进度表](../PROJECT_STATUS.md) 12 月 31 日三角形与两种归纳条目、任务占用、[短星归纳定义](LECC_D4_DEPENDENCIES_2026-12-30.md#root) 和 [复制接线稿第 3.2、4.1 节](../A53/LECC_STRICT_GAME.md)。[原规格](GeneralListEdgeColoringSpec.lean) 按独立边身份计数，`ends : E → Sym2 V`，允许平行边。旧 [`LECC_SHORT_REDUCTION.lean`](LECC_SHORT_REDUCTION.lean) 已有 `fanOrdinary`、`fanRead`、`shortOfFull`、`target_iff_short`。本轮的 `below_of_target` 使用原结论，没有重写接线构造。旧 `Shorter` 允许在不连通图上用孤立根，不能直接当成连通正度短星的同界归纳假设。

本轮请求了 arXiv 的 [colouring](https://arxiv.org/search/?query=%22list%20edge%20colouring%22&searchtype=all) 和 [coloring](https://arxiv.org/search/?query=%22list%20edge%20coloring%22&searchtype=all) 检索，另查 short lists、deficient、critical、Petersen 与 multipoles。两种精确短语分别返回 7、29 项，短表专项交叉查询未命中。[2608.22895](https://arxiv.org/abs/2608.22895) 的摘要主张若干完全图族和删匹配情形。核查了 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20colouring)、[美式](https://data.palomar-registry.org/api/v1/results?q=list%20edge%20coloring) 与短表检索，以及 GitHub 两种拼写的仓库检索。未从这些结果确认一般证明或反例，检索范围不保证穷尽。

- [OMA 原规格](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean) 留有占位，[R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wpc-list-edge-colouring-conjecture.R3.lean) 带有两个前提。没有引入这两个文件作为 Lean 依赖。
- Goldbach LECC 目录 API 返回 403。实际取回 [OfflineParentConnector](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean#L246-L272)，并查看主线缓存的 [RigidObstructionReduction](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/RigidObstructionReduction.lean#L326-L354)。前者的 `First` 在给定实边类型内比较，后者 `Short` 选的是匹配。这些定义不能直接提供这里跨图换根的最少边权限。仅阅读相关源码，未重编外仓。
- [Goel 原 TeX 的归约](https://github.com/david44hello/paper_list_edge_colouring_colour_supports/blob/70d09eb74d3ef8707bd62435a8acb0dbb3fea9ac/paper/list_edge_colouring_colour_supports_v1.tex#L7987-L8058) 以坏表存在为前提，目标包含正则化。本轮不借外稿的结论。上述外部工作按原作者主张记录。

在线检查　缩表和全图取解需要完整的静态列表。[G8 源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/main/OnlineListEdgeColouring/Main.lean#L74) 区分静态与在线指标。  
核定向检查　只使用普通边染色、实边限制、有限集计数与逐边接回，不要求核完美定向。  
DP 检查　四口件两端比较的是同一对真色，任意对应不保留这一步。[Bernshteyn–Kostochka](https://arxiv.org/abs/1705.04883) 的正则图下界也阻止直接推广。

## 已经由 Lean 检查的蕴含

以下文字解释源码中的定理。四口件的图形动机取自项目既有手稿。这里逐边替换，直接核对四个色对，没有把旧手稿当作公理，也未另计新的纸面归约。

### 一　根与极小性的量词

`Short k g p L` 要求无自环、存在一份普通正常 $k$ 行染色、实边支撑连通，且

$$
0 < d(p) < k,\qquad
|L(e)|=\begin{cases}
k-1 & p\in g(e),\\
k & p\notin g(e).
\end{cases}
$$

`Linked` 用任意非平凡实边二分都存在跨部共端边对表示连通。`Short.finite` 用 `Sym2.attachWith` 将顶点限制到所有实边端点的并集，形式化地得到有限顶点、从根可达的版本。`degree_iff` 在已有正常普通行的前提下，把 $d(p)<k$ 与至少缺一行互换。`Below.solve` 可把下界表逐边缩至所需长度。

`Failure k n` 在存在量词下选择顶点类型、边类型、端点函数、根和表。`least_of_failure` 用 `Nat.find` 取同一 $k$ 的最少实边数。`Least` 除了自身无解，恰好提供 `Below k (Fintype.card E)`。它不声称旧图的特殊形状、最大色数、最大能量或原指定色会保留。

### 二　从不带缺度假设的输入进入

`Port.from_bad` 先逐边选 $k$ 元子表，子表仍坏。$k\le2$ 调用 [`PaletteBlocks.smallDegree`](PaletteBlocks.lean) 排除。$k\ge3$ 时，将每条实边独立换成前后两条各五边的路径，后路径的两端为新叶。前路径两端接原端点。前路径的四个内点依次为 $a,b,c,d$，后路径的四个内点依次为 $b,d,a,c$，同名内点间各有 $k-2$ 条带身份的平行边。每条新边使用原来的同一张 $k$ 元子表。故每条旧边变为 $10+4(k-2)=4k+2$ 条实边。

普通行先让两路径交替使用 $0,1$，每束平行边取 $2,\ldots,k-1$。再在每件中把 $0$ 与原边的行号交换，外部两个接头都继承原行。`ordinary_ok` 逐端点核对了正常性。

记两路径真色依次为 $x_0,\ldots,x_4$ 与 $y_0,\ldots,y_4$。每束平行边在其两个端点留下同一对未用色，故 `pair_at` 和 `transmit` 使用下列四个等式，每个色对内部两色互异。

$$
\begin{aligned}
\{x_0,x_1\}&=\{y_2,y_3\},&
\{x_1,x_2\}&=\{y_0,y_1\},\\
\{x_2,x_3\}&=\{y_3,y_4\},&
\{x_3,x_4\}&=\{y_1,y_2\}.
\end{aligned}
$$

对每一对分正序和反序后推出 $x_0=x_4$。`readback` 将任意扩图列表解读回原图，故扩图无解。`every_piece` 还证明任意非空保留边集都含正度缺行点。若没有，保留集在共端关系下闭合，因为少掉一条相邻边便缺它的普通行。叶边不能保留，从叶边沿后路径、平行束和前路径传播缺失，所选件内一条边也不能留下。`badPiece` 提取连通坏子集，`of_every_piece` 在其中缩表并重新取最小。此处用到 $k-2\ge1$。

### 三　严格少边权限与可直接使用的下界

| 在同一个 `Least` 实例内 | Lean 已保证的量词 |
|---|---|
| 真边子集 $T$ | `Below.restrict` 先在假想失败的 $T$ 中提取连通坏块。若原根仍有边，沿用该根。若坏块不含根，则其表全长，跨割处另取缺行点。`Least.restrict` 得到 $T$ 的原表解，允许不连通 |
| 任意删一条边 | `Least.near` 返回项目中实际的 `LECC.Hole.Near`，无论删根边还是外边 |
| 删根星得外图 $H$，指定一条根边 $pq$ | `Least.avoid` 对任意函数 `ban : E → ℕ` 得到一份 $H$ 解，在 $q$ 的每条关联外边 $i$ 都避开 `ban i`。允许 $q$ 在外图中孤立 |
| 把一条根边接回 | `Least.arm` 对它表内的任一色，能同时解外图与这一臂。`Least.two` 因此得到 $2\le d(p)<k$ |
| 指定删边 $e=pq$ 的任一解 $c$ | `Least.exterior_load` 给出下式，`Least.exterior_nonempty` 推出外图有边。重复邻点不会使同束的根边被算作外边 |

$$
\left|L(e)\cap\{c(f): f\in E(H),\ q\in g(f)\}\right|
\ \ge\ k-d(p).
$$

原因是 $L(e)$ 的 $k-1$ 种色都被挡住，根侧其余 $d(p)-1$ 条边至多挡住这么多种。剩余颜色必须出现在 $q$ 的外图边上。此不等式针对每一份指定删边解成立。

## 尚缺的蕴含

单点避色是先选一个邻点和逐边禁色，再存在一份外图解。不同邻点的见证可以不同。仍需在同一份外图解中让全部根边的剩余色集同时有互异代表，或用一个享有严格少边权限的构造排除做不到这一点的余例。`Least.exterior_load` 只给必要下界，不能合并各臂的见证。未证明 `Below k n` 对所有 $k,n$ 无条件成立。无待跑枚举。

## Lean 核验与复现

Lean 4.35.0，Windows x86_64，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。首次编译使用主线依赖目录。随后另建空目录，`LEAN_PATH` 仅含该空目录及 Mathlib 和其包的编译目录，从原规格开始顺序重编下面清单中的全部 13 个文件。每次使用 `-DwarningAsError=true`，所有项目模块均成功。仅把 `.olean` 和日志写入独立临时目录。

本轮 3 个文件分别有 17、18、8 条定理，逐条 `#print axioms`。其中 42 条仅含 `propext`、`Classical.choice`、`Quot.sound`，`Port.rank_lt` 仅含第一及第三项。没有占位证明、自设公理、原生求值绕过或关闭警告。此处为本分支本机 Lean 编译和公理依赖检查，没有独立人工审稿。

下列命令在项目根目录的 PowerShell 执行。附录内嵌本轮全部新增源码。复编仍需清单中的 10 个项目依赖和本机 Mathlib，未复制其他组的源码。

```powershell
# Activate the local toolchain before running these commands.
$env:LEAN_NUM_THREADS = '1'
$mb = '<mathlib>\.lake'
$out = (New-Item -ItemType Directory -Path (Join-Path $env:TEMP ("LECC-SW-" + (New-Guid)))).FullName
$paths = @($out, "$mb\build\lib\lean") + @(Get-ChildItem "$mb\packages" -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' })
$env:LEAN_PATH = $paths -join ';'
$modules = @(
  'GeneralListEdgeColoringSpec', 'LECC_LOCKED_PAIR', 'LECC_HOLE_RIMS',
  'LECC_STAR_PORTS', 'LECC_STAR_VARY', 'LECC_PIN_PORT', 'LECC_SHORT_REDUCTION',
  'LocalStar', 'PaletteBlocks', 'LECC_U3_TWIN', 'LECC_SW_ROOT_LEAN',
  'LECC_SW_ROOT_LEAN_PORT', 'LECC_SW_ROOT_LEAN_LINK'
)
Push-Location -LiteralPath audit
try {
  lean --version
  foreach ($name in $modules) {
    lean -DwarningAsError=true -o "$out\$name.olean" "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
  }
} finally {
  Pop-Location
}
```

### 编译顺序与 SHA-256

```text
C9F9CD686204D5EF7BC96AA4092ED07C9566FF81CF21CAEDA8FD417A23C113BC GeneralListEdgeColoringSpec.lean
C4E98BB43F760EE2ED7C3DE59FC1EA94A99BF0A2ACBBAC4C451491378C995E25 LECC_LOCKED_PAIR.lean
F208E24C62E17D03AFB3B1BA24FB59335D2613748C79AB032B5C1054527FABA1 LECC_HOLE_RIMS.lean
FC8F5821D813720180D1FD251ACCE7D307035A64308080DE2BBE8ABA51234102 LECC_STAR_PORTS.lean
D120011E3CEE5A7ECFB623FB13F6C6C12B2ED3261E26BF1ECD549C518B4B34A3 LECC_STAR_VARY.lean
23DE22D401D685A43B360D32EE315264B28244A69D33F439FC7BF30156645AB1 LECC_PIN_PORT.lean
B9BEDBF80B908B84137F17AB8E1B2827FDB8962C72F99D951ACF0FB4E0F8E61D LECC_SHORT_REDUCTION.lean
5AA78D2170772D7D80445648894002FF6A7423442F0EBBB38C858CFA9B24A793 LocalStar.lean
62BE307715B1CD6281377582DAF200EA6CDCCEE9E82A4343C4E2A38A090640A2 PaletteBlocks.lean
02F73B833FEB429FB064363ACBF72CB9CB3295D58EC2B9F6A3FA5C2D6EDCC6F9 LECC_U3_TWIN.lean
9C275F5D55387C496B0B01119D8AD066B92CF84332A4FAB7CA6719605712E8DB LECC_SW_ROOT_LEAN.lean
283A31818524B8920C5727390BA7C2A6BF7B961ACA971443FC0F598B028D0D95 LECC_SW_ROOT_LEAN_PORT.lean
D2A799361861170C23426FEF6DC5CBF48236996571B54F1C9AD969EF340AA8D4 LECC_SW_ROOT_LEAN_LINK.lean
```

### 本轮 43 条定理的公理输出

```text
'LECC.SWRoot.badPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.degree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.below_of_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Below.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.least_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.least_of_not_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.of_full_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Below.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.near' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.exterior_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.arm' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.exterior_load' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.exterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.of_every_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.loopless' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.old' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.owner' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.at_bar' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.at_spoke' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.rank_lt' depends on axioms: [propext, Quot.sound]
'LECC.SWRoot.Port.rank_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.ordinary_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.pair_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.transmit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.readback' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.every_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.from_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.target_iff_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Port.target_iff_no_least' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.linked_of_connectedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Below.twin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.connected_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Short.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.Least.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.below_of_twin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.below_iff_twin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LECC.SWRoot.target_iff_twin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 附录　本轮三个 Lean 文件全文

### LECC_SW_ROOT_LEAN.lean

```lean
import LECC_HOLE_RIMS
import LECC_SHORT_REDUCTION

/-!
# From a defective connected full-list obstruction to a least short star

Work in the original finite real-edge model, ignoring unused vertex labels.
The minimum ranges over all edge types, endpoint maps, roots and lists at
fixed k. It gives permissions on proper edge subsets even when they split.
-/

open LECC.General LECC.Hole Finset
open scoped Classical

namespace LECC.SWRoot
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {k n : ℕ} {p q : V} {T : Finset E} {e : E}

/-- Connectedness on the support. Every nontrivial cut of the real edges
has an incident pair across it. No finiteness of the unused labels is needed. -/
def Linked (g : E → Sym2 V) : Prop :=
  ∀ P : E → Prop, (∃ i, P i) → (∃ j, ¬ P j) →
    ∃ i j, P i ∧ ¬ P j ∧ Adj g i j

def subgraph (g : E → Sym2 V) (T : Finset E) (i : ↥T) := g i.val

/-- Extract a nonempty connected obstruction inside any failed restriction.
The two sides of a separating cut can use unrelated solutions. -/
theorem badPiece (no : ¬ Feasible g T L) :
    ∃ U ⊆ T, U.Nonempty ∧ Linked (subgraph g U) ∧ ¬ Feasible g U L := by
  let B := T.powerset.filter fun U => ¬ Feasible g U L
  obtain ⟨U,hu,low⟩ := exists_min_image B card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩⟩
  obtain ⟨sub,fail⟩ := mem_filter.mp hu
  have ut := mem_powerset.mp sub
  have pos : U.Nonempty := by
    by_contra h
    exact fail ⟨fun _ => 0,fun i hi => (h ⟨i,hi⟩).elim,
      fun i hi => (h ⟨i,hi⟩).elim⟩
  have solve (A : Finset E) (ha : A ⊆ U) (i) (hi : i ∈ U) (out : i ∉ A) :
      Feasible g A L := by
    by_contra h
    have lt := card_lt_card (show A ⊂ U from ⟨ha,fun h' => out (h' hi)⟩)
    exact (not_le.mpr lt) (low A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans ut),h⟩))
  refine ⟨U,ut,pos,?_,fail⟩
  rintro P ⟨a,pa⟩ ⟨b,pb⟩
  by_contra sep
  let R (i : E) := ∃ h : i ∈ U, P ⟨i,h⟩
  obtain ⟨c,hc⟩ := solve (U.filter R) (filter_subset _ _) b b.property
    (fun h => pb (mem_filter.mp h).2.choose_spec)
  obtain ⟨d,hd⟩ := solve (U.filter (fun i => ¬ R i)) (filter_subset _ _) a a.property
    (fun h => (mem_filter.mp h).2 ⟨a.property,pa⟩)
  have cross (i j : E) (hi : R i) (hj : j ∈ U) (nj : ¬ R j) (adj : Adj g i j) : False := by
    obtain ⟨ui,pi⟩ := hi
    exact sep ⟨⟨i,ui⟩,⟨j,hj⟩,pi,fun pj => nj ⟨hj,pj⟩,
      fun eq => adj.1 (congrArg Subtype.val eq),adj.2⟩
  apply fail
  refine ⟨fun i => if R i then c i else d i,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact hc.1 i (mem_filter.mpr ⟨hi,by assumption⟩)
    · exact hd.1 i (mem_filter.mpr ⟨hi,by assumption⟩)
  intro i hi j hj adj
  dsimp only
  by_cases ri : R i <;> by_cases rj : R j
  · rw [ite_eq_left ri,ite_eq_left rj]
    exact hc.2 i (mem_filter.mpr ⟨hi,ri⟩) j (mem_filter.mpr ⟨hj,rj⟩) adj
  · exact (cross i j ri hj rj adj).elim
  · exact (cross j i rj hi ri (LECC.Hole.flip adj)).elim
  rw [ite_eq_right ri,ite_eq_right rj]
  exact hd.2 i (mem_filter.mpr ⟨hi,ri⟩) j (mem_filter.mpr ⟨hj,rj⟩) adj

variable [Fintype E]

/-- The degree test agrees with the missing-row witness on real edges. -/
theorem degree_iff (ok : Proper g s) (bd : ∀ i, s i < k) (p : V) :
    (starAt g p).card < k ↔ ∃ j < k, ∀ i, p ∈ g i → s i ≠ j := by
  let A := (starAt g p).image s
  have size : A.card = (starAt g p).card := by
    apply card_image_of_injOn
    intro i hi f hf eq
    by_contra ne
    exact ok i f ⟨ne,p,(mem_filter.mp hi).2,(mem_filter.mp hf).2⟩ eq
  rw [← size]
  constructor
  · intro lt
    obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (range k).card by rwa [card_range])
    exact ⟨j,mem_range.mp hj,fun i pi eq =>
      out (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pi⟩,eq⟩)⟩
  rintro ⟨j,hj,free⟩
  have sub : A ⊂ range k := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (bd i)
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp (h (mem_range.mpr hj))
    exact free i (mem_filter.mp hi).2 eq
  exact (card_lt_card sub).trans_eq (card_range _)

/-- Exact connected positive-root version of the short-list problem. -/
structure Short (k : ℕ) (g : E → Sym2 V) (p : V) (L : E → Finset ℕ) : Prop where
  loopless : ∀ i, ¬(g i).IsDiag
  rows : ∃ t, Proper g t ∧ ∀ i, t i < k
  linked : Linked g
  positive : 0 < (starAt g p).card
  defect : (starAt g p).card < k
  sizes : ∀ i, (L i).card = if p ∈ g i then k-1 else k

def Below (k n : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E], Fintype.card E < n →
    ∀ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Short k g p L → Sol g L

structure Least (k : ℕ) (g : E → Sym2 V) (p : V) (L : E → Finset ℕ) : Prop
    extends Short k g p L where
  bad : ¬ Sol g L
  smaller : Below k (Fintype.card E)

/-- Reuse the existing k-copy argument in the direction that permits growth. -/
theorem below_of_target (h : TargetWithWitness) (k n : ℕ) : Below k n := by
  intro V E inst lt g p L H
  obtain ⟨t,ok,bd⟩ := H.rows
  exact (LECC.Ports.target_iff_short.mp h k n) V E lt g H.loopless t ok bd p
    ((degree_iff ok bd p).mp H.defect) L
    (fun i hi => by rw [H.sizes,ite_eq_left hi]) (fun i hi => by rw [H.sizes,ite_eq_right hi])

/-- Lower bounds can be trimmed independently, keeping the same root. -/
theorem Below.solve (sm : Below k n) (lt : Fintype.card E < n)
    (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (touch : ∃ i, p ∈ g i)
    (free : ∃ j < k, ∀ i, p ∈ g i → s i ≠ j)
    (sh : ∀ i, p ∈ g i → k-1 ≤ (L i).card)
    (lo : ∀ i, p ∉ g i → k ≤ (L i).card) : Sol g L := by
  have bound (i) : (if p ∈ g i then k-1 else k) ≤ (L i).card := by
    split
    · exact sh i (by assumption)
    · exact lo i (by assumption)
  choose A sub sz using fun i => exists_subset_card_eq (bound i)
  obtain ⟨i,hi⟩ := touch
  have H : Short k g p A :=
    ⟨nl,⟨s,ok,bd⟩,link,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,
      (degree_iff ok bd p).mpr free,sz⟩
  obtain ⟨c,pr,fit⟩ := sm V E lt g p A H
  exact ⟨c,pr,fun j => sub j (fit j)⟩

/-- The quantifiers inside the minimisation are over all graphs. -/
def Failure (k n : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype E), Fintype.card E = n ∧
    ∃ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Short k g p L ∧ ¬ Sol g L

def HasLeast (k cap : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype E), Fintype.card E ≤ cap ∧
    ∃ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Least k g p L

theorem least_of_failure (h : Failure k n) : HasLeast k n := by
  have ex : ∃ m, Failure k m := ⟨n,h⟩
  obtain ⟨V,E,inst,sz,g,p,L,H,no⟩ := Nat.find_spec ex
  refine ⟨V,E,inst,sz.le.trans (Nat.find_min' ex h),g,p,L,H,no,?_⟩
  intro W D ft lt a v B X
  by_contra bad
  exact Nat.find_min ex (lt.trans_eq sz) ⟨W,D,ft,rfl,a,v,B,X,bad⟩

theorem least_of_not_below (h : ¬ Below k (n + 1)) : HasLeast k n := by
  by_contra impossible
  apply h
  intro V E ft le g p L H
  by_contra bad
  obtain ⟨W,D,inst,cap,a,q,B,Z⟩ := least_of_failure
    (show Failure k (Fintype.card E) from ⟨V,E,ft,rfl,g,p,L,H,bad⟩)
  exact impossible ⟨W,D,inst,cap.trans (Nat.le_of_lt_succ le),a,q,B,Z⟩

/-- Entry from a connected full-list counterexample with a genuine defect.
No minimality, fixed colour, or edge-criticality of the input is used. -/
theorem of_full_bad (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (pos : 0 < (starAt g p).card) (lt : (starAt g p).card < k)
    (sz : ∀ i, k ≤ (L i).card) (bad : ¬ Sol g L) : HasLeast k (Fintype.card E) := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  apply least_of_not_below
  intro sm
  exact bad (sm.solve (Nat.lt_succ_self _) nl ok bd link ⟨i,(mem_filter.mp hi).2⟩
    ((degree_iff ok bd p).mp lt) (fun j _ => (Nat.sub_le k 1).trans (sz j))
    (fun j _ => sz j))

#print axioms badPiece
#print axioms degree_iff
#print axioms below_of_target
#print axioms Below.solve
#print axioms least_of_failure
#print axioms least_of_not_below
#print axioms of_full_bad

/-- Transfer the bounded connected hypothesis to a proper edge subset.
Only retained edges may have short lists, all at p. The marked vertex may
be isolated. A bad piece avoiding p would have a cut endpoint with a free
row and full lists there. -/
theorem Below.restrict (sm : Below k (Fintype.card E))
    (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (lt : T.card < Fintype.card E)
    (free : ∃ j < k, ∀ i ∈ T, p ∈ g i → s i ≠ j)
    (sh : ∀ i ∈ T, p ∈ g i → k-1 ≤ (M i).card)
    (lo : ∀ i ∈ T, p ∉ g i → k ≤ (M i).card) : Feasible g T M := by
  by_contra no
  obtain ⟨U,ut,ne,conn,fail⟩ := badPiece no
  have small := (card_le_card ut).trans_lt lt
  have size : Fintype.card ↥U < Fintype.card E := by rwa [Fintype.card_coe]
  have pr : Proper (subgraph g U) (fun i => s i.val) := by
    intro i j a
    exact ok _ _ ⟨fun eq => a.1 (Subtype.ext eq),a.2⟩
  have solve (v : V) (touch : ∃ i ∈ U, v ∈ g i)
      (miss : ∃ j < k, ∀ i ∈ U, v ∈ g i → s i ≠ j)
      (short : ∀ i ∈ U, v ∈ g i → k-1 ≤ (M i).card)
      (full : ∀ i ∈ U, v ∉ g i → k ≤ (M i).card) : False := by
    obtain ⟨e',he',ve⟩ := touch
    obtain ⟨r,hr,away⟩ := miss
    obtain ⟨c,hc,mem⟩ := sm.solve (L := fun i : ↥U => M i.val) (p := v)
      size (fun i => nl i.val) pr (fun i => bd i.val) conn ⟨⟨e',he'⟩,ve⟩
      ⟨r,hr,fun i => away i.val i.property⟩
      (fun i => short i.val i.property) (fun i => full i.val i.property)
    apply fail
    let d (i : E) := if hi : i ∈ U then c ⟨i,hi⟩ else 0
    have eq (i : E) (hi : i ∈ U) : d i = c ⟨i,hi⟩ := dite_eq_left hi
    refine ⟨d,fun i hi => ?_,?_⟩
    · rw [eq i hi]
      exact mem _
    intro i hi j hj a
    rw [eq i hi,eq j hj]
    exact hc _ _ ⟨fun h => a.1 (congrArg Subtype.val h),a.2⟩
  by_cases touch : ∃ i ∈ U, p ∈ g i
  · obtain ⟨j,hj,away⟩ := free
    exact solve p touch ⟨j,hj,fun i hi => away i (ut hi)⟩
      (fun i hi => sh i (ut hi)) (fun i hi => lo i (ut hi))
  have full (i) (hi : i ∈ U) : k ≤ (M i).card :=
    lo i (ut hi) (fun pi => touch ⟨i,hi,pi⟩)
  have out : ∃ j, j ∉ U := by
    by_contra h
    exact ((card_lt_iff_ne_univ U).mp small) (eq_univ_of_forall fun i =>
      by_contra fun m => h ⟨i,m⟩)
  obtain ⟨a,b,ha,hb,_,v,va,vb⟩ := link (fun i => i ∈ U) ne out
  exact solve v ⟨a,ha,va⟩
    ⟨s b,bd b,fun i hi vi => ok i b ⟨fun h => hb (h ▸ hi),v,vi,vb⟩⟩
    (fun i hi _ => (Nat.sub_le k 1).trans (full i hi)) (fun i hi _ => full i hi)

/-- Any proper subset keeps its actual short lists, regardless of splitting. -/
theorem Least.restrict (H : Least k g p L) (lt : T.card < Fintype.card E) :
    Feasible g T L := by
  obtain ⟨t,ok,bd⟩ := H.rows
  obtain ⟨j,hj,away⟩ := (degree_iff ok bd p).mp H.defect
  exact H.smaller.restrict H.loopless ok bd H.linked lt (p := p)
    ⟨j,hj,fun i _ => away i⟩ (fun i _ pi => by rw [H.sizes,ite_eq_left pi])
    (fun i _ pi => by rw [H.sizes,ite_eq_right pi])

theorem Least.near (H : Least k g p L) (e : E) : ∃ c, Near g L e c :=
  H.restrict (T := univ.erase e) ((card_erase_lt_of_mem (mem_univ e)).trans_eq card_univ)

/-- The exterior is the original real edge set with the whole p-star removed. -/
def exterior (g : E → Sym2 V) (p : V) := univ \ starAt g p

theorem exterior_mem : e ∈ exterior g p ↔ p ∉ g e := by
  simp [exterior,starAt]

/-- A chosen neighbour can have a different forbidden colour on every
incident exterior edge. The witness is one colouring of the entire exterior. -/
theorem Least.avoid (H : Least k g p L) (pe : p ∈ g e) (qe : q ∈ g e)
    (ban : E → ℕ) :
    ∃ c, Valid g (exterior g p) L c ∧
      ∀ i ∈ exterior g p, q ∈ g i → c i ≠ ban i := by
  obtain ⟨t,ok,bd⟩ := H.rows
  let A := exterior g p
  let B (i) := if q ∈ g i then (L i).erase (ban i) else L i
  have out : e ∉ A := fun h => exterior_mem.mp h pe
  have lt : A.card < Fintype.card E := (card_lt_iff_ne_univ A).mpr
    fun eq => out (eq.symm ▸ mem_univ e)
  have free : ∃ j < k, ∀ i ∈ A, q ∈ g i → t i ≠ j :=
    ⟨t e,bd e,fun i hi qi => ok i e ⟨fun h => out (h ▸ hi),q,qi,qe⟩⟩
  have full (i) (hi : i ∈ A) : (L i).card = k := by
    rw [H.sizes,ite_eq_right (exterior_mem.mp hi)]
  have sh (i) (hi : i ∈ A) (qi : q ∈ g i) : k-1 ≤ (B i).card := by
    dsimp only [B]
    rw [ite_eq_left qi]
    by_cases h : ban i ∈ L i
    · rw [card_erase_of_mem h,full i hi]
    rw [erase_eq_of_notMem h,full i hi]
    exact Nat.sub_le _ _
  have lo (i) (hi : i ∈ A) (qi : q ∉ g i) : k ≤ (B i).card := by
    dsimp only [B]
    rw [ite_eq_right qi,full i hi]
  obtain ⟨c,fit,pr⟩ := H.smaller.restrict H.loopless ok bd H.linked lt free sh lo
  refine ⟨c,⟨?_,pr⟩,?_⟩
  · intro i hi
    have m := fit i hi
    by_cases qi : q ∈ g i
    · dsimp only [B] at m
      rw [ite_eq_left qi] at m
      exact (mem_erase.mp m).2
    simpa only [B,ite_eq_right qi] using m
  intro i hi qi
  have m := fit i hi
  dsimp only [B] at m
  rw [ite_eq_left qi] at m
  exact (mem_erase.mp m).1

#print axioms Below.restrict
#print axioms Least.restrict
#print axioms Least.near
#print axioms exterior_mem
#print axioms Least.avoid

/-- Any one prescribed arm colour is feasible together with the exterior.
No assertion is made about the other arms in that colouring. -/
theorem Least.arm (H : Least k g p L) (pe : p ∈ g e) {x : ℕ} (hx : x ∈ L e) :
    ∃ c, Valid g (insert e (exterior g p)) L c ∧ c e = x := by
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp pe
  have ve : v ∈ g e := by simp [ends]
  obtain ⟨c,valid,away⟩ := H.avoid pe ve (fun _ => x)
  have out : e ∉ exterior g p := fun h => exterior_mem.mp h pe
  have prev : Valid g ((insert e (exterior g p)).erase e) L c := by
    rwa [erase_insert out]
  refine ⟨_,prev.add hx ?_,Function.update_self ..⟩
  intro i hi
  obtain ⟨mem,ne,w,we,wi⟩ := nbrMem.mp hi
  have ext := (mem_insert.mp mem).resolve_left ne.symm
  rw [ends,Sym2.mem_iff] at we
  rcases we with rfl | rfl
  · exact (exterior_mem.mp ext wi).elim
  exact (away i ext wi).symm

theorem Least.two (H : Least k g p L) : 2 ≤ (starAt g p).card := by
  by_contra h
  have one := card_le_one.mp (show (starAt g p).card ≤ 1 by omega)
  obtain ⟨i,hi⟩ := card_pos.mp H.positive
  have pi := (mem_filter.mp hi).2
  have enough : 0 < (L i).card := by
    rw [H.sizes,ite_eq_left pi]
    have := H.positive
    have := H.defect
    omega
  obtain ⟨x,hx⟩ := card_pos.mp enough
  obtain ⟨c,valid,_⟩ := H.arm pi hx
  have all : insert i (exterior g p) = univ := by
    apply eq_univ_of_forall
    intro j
    by_cases pj : p ∈ g j
    · exact mem_insert.mpr (Or.inl (one j (mem_filter.mpr ⟨mem_univ _,pj⟩) i hi))
    exact mem_insert.mpr (Or.inr (exterior_mem.mpr pj))
  rw [all] at valid
  exact H.bad (sol_iff.mpr ⟨c,valid⟩)

/-- In every deletion solution at a root arm, at least k-d distinct
colours of that arm are blocked on exterior edges at its other endpoint. -/
theorem Least.exterior_load (H : Least k g p L) (ends : g e = s(p,q))
    {c : E → ℕ} (near : Near g L e c) :
    k - (starAt g p).card ≤
      ((L e) ∩ (((exterior g p).filter (fun i => q ∈ g i)).image c)).card := by
  have pe : p ∈ g e := by simp [ends]
  have he : e ∈ starAt g p := mem_filter.mpr ⟨mem_univ _,pe⟩
  let R := rim g e c p
  have bound : R.card ≤ (starAt g p).card - 1 :=
    card_image_le.trans_eq (card_erase_of_mem he)
  have sub : L e \ R ⊆
      (L e) ∩ (((exterior g p).filter (fun i => q ∈ g i)).image c) := by
    intro x hx
    obtain ⟨xe,nx⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi⟩ := occupied H.bad near xe
    obtain ⟨a,ci⟩ := blockerMem.mp hi
    have ext : i ∈ exterior g p := exterior_mem.mpr
      (fun pi => nx (rimMem.mpr ⟨i,a.1.symm,pi,ci⟩))
    exact mem_inter.mpr ⟨xe,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨ext,otherEnd ends nx hi⟩,ci⟩⟩
  apply le_trans _ (card_le_card sub)
  have size : (L e).card = k - 1 := by rw [H.sizes,ite_eq_left pe]
  have count := card_le_card_sdiff_add_card (s := L e) (t := R)
  have := H.positive
  omega

theorem Least.exterior_nonempty (H : Least k g p L) : (exterior g p).Nonempty := by
  obtain ⟨i,hi⟩ := card_pos.mp H.positive
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp hi).2
  obtain ⟨c,near⟩ := H.near i
  have pos := lt_of_lt_of_le (Nat.sub_pos_of_lt H.defect) (H.exterior_load ends near)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨j,hj,_⟩ := mem_image.mp (mem_inter.mp hx).2
  exact ⟨j,(mem_filter.mp hj).1⟩

#print axioms Least.arm
#print axioms Least.two
#print axioms Least.exterior_load
#print axioms Least.exterior_nonempty

/-- A sufficient input for the reverse direction. Each nonempty set of
edges must contain a positive-degree vertex missing a row on that set.
This formulation includes sets which are whole components. -/
def EveryPiece (g : E → Sym2 V) (s : E → ℕ) (k : ℕ) : Prop :=
  ∀ U : Finset E, U.Nonempty →
    ∃ v, (∃ i ∈ U, v ∈ g i) ∧ ∃ j < k, ∀ i ∈ U, v ∈ g i → s i ≠ j

theorem of_every_piece (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (cut : EveryPiece g s k) (sz : ∀ i, k ≤ (L i).card) (bad : ¬ Sol g L) :
    HasLeast k (Fintype.card E) := by
  obtain ⟨U,_,ne,conn,fail⟩ := badPiece (fun h => bad (sol_iff.mpr h))
  obtain ⟨v,⟨a,ha,va⟩,j,hj,miss⟩ := cut U ne
  have pr : Proper (subgraph g U) (fun i => s i.val) :=
    fun i f h => ok _ _ ⟨fun eq => h.1 (Subtype.ext eq),h.2⟩
  apply least_of_not_below
  intro sm
  have lt : Fintype.card ↥U < Fintype.card E + 1 := by
    rw [Fintype.card_coe]
    exact Nat.lt_succ_of_le (card_le_univ _)
  obtain ⟨c,pc,fit⟩ := sm.solve (p := v) (L := fun i : ↥U => L i.val)
    lt (fun i => nl i.val) pr (fun i => bd i.val) conn ⟨⟨a,ha⟩,va⟩
    ⟨j,hj,fun i => miss _ i.property⟩ (fun i _ => (Nat.sub_le k 1).trans (sz i.val))
    (fun i _ => sz i.val)
  apply fail
  let d (i : E) := if hi : i ∈ U then c ⟨i,hi⟩ else 0
  have eq (i : E) (hi : i ∈ U) : d i = c ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨d,fun i hi => ?_,?_⟩
  · rw [eq i hi]
    exact fit _
  intro i hi f hf adj
  rw [eq i hi,eq f hf]
  exact pc _ _ ⟨fun h => adj.1 (congrArg Subtype.val h),adj.2⟩

#print axioms of_every_piece

end
end LECC.SWRoot
```

### LECC_SW_ROOT_LEAN_PORT.lean

```lean
import LECC_SW_ROOT_LEAN
import PaletteBlocks

/-!
# A real-edge expansion with a deficient vertex in every component

Each edge is replaced independently. Its list is used throughout its
replacement. The ordinary labels alternate on two paths. At every pair
of corresponding stations the k-2 parallel edges force the same two
remaining colours. Only these four unordered pairs are needed for readback.
-/

open LECC.General LECC.Hole Finset
open scoped Classical
namespace LECC.SWRoot.Port
noncomputable section

inductive Station where
  | a | b | c | d
  deriving DecidableEq

inductive Bar where
  | x0 | x1 | x2 | x3 | x4
  | y0 | y1 | y2 | y3 | y4
  deriving DecidableEq

inductive Node where
  | front (i : Station) | back (i : Station) | left | right
  deriving DecidableEq

open Station Bar Node

instance : Fintype Station := ⟨{a,b,c,d},by intro i; cases i <;> simp⟩
instance : Fintype Bar := ⟨{x0,x1,x2,x3,x4,y0,y1,y2,y3,y4},by intro i; cases i <;> simp⟩

abbrev Slot (k : ℕ) := Bar ⊕ (Station × Fin (k-2))
abbrev Edges (E : Type) (k : ℕ) := E × Slot k
abbrev Vertices (V E : Type) := V ⊕ (E × Node)

variable {V E : Type} {k : ℕ} {g : E → Sym2 V} {s : E → ℕ} {e f : E}
  {L : E → Finset ℕ} {i j : Slot k}

def inside (e : E) (t : Node) : Vertices V E := .inr (e,t)

def ends (k : ℕ) (g : E → Sym2 V) : Edges E k → Sym2 (Vertices V E)
  | (e,.inl x0) => s(.inl (g e).out.1, inside e (front a))
  | (e,.inl x1) => s(inside e (front a), inside e (front b))
  | (e,.inl x2) => s(inside e (front b), inside e (front c))
  | (e,.inl x3) => s(inside e (front c), inside e (front d))
  | (e,.inl x4) => s(inside e (front d), .inl (g e).out.2)
  | (e,.inl y0) => s(inside e left, inside e (back b))
  | (e,.inl y1) => s(inside e (back b), inside e (back d))
  | (e,.inl y2) => s(inside e (back d), inside e (back a))
  | (e,.inl y3) => s(inside e (back a), inside e (back c))
  | (e,.inl y4) => s(inside e (back c), inside e right)
  | (e,.inr (r,_)) => s(inside e (front r), inside e (back r))

theorem loopless (k : ℕ) (g : E → Sym2 V) : ∀ i, ¬ (ends k g i).IsDiag := by
  rintro ⟨e,(b|⟨r,z⟩)⟩
  · cases b <;> simp [ends,inside,Sym2.mk_isDiag_iff]
  simp [ends,inside,Sym2.mk_isDiag_iff]

theorem old {v : V} :
    Sum.inl v ∈ ends k g (e,i) ↔
      (i = .inl x0 ∧ v = (g e).out.1) ∨ (i = .inl x4 ∧ v = (g e).out.2) := by
  rcases i with u|⟨r,z⟩
  · cases u <;> simp [ends,inside,Sym2.mem_iff]
  simp [ends,inside,Sym2.mem_iff]

theorem owner {t : Node} (h : inside f t ∈ ends k g (e,i)) : f = e := by
  rcases i with u|⟨r,z⟩
  · cases u <;> simp [ends,inside,Sym2.mem_iff] at h <;> grind
  simp [ends,inside,Sym2.mem_iff] at h
  grind

def rank : Slot k → ℕ
  | .inl x1 | .inl x3 | .inl y1 | .inl y3 => 1
  | .inl _ => 0
  | .inr (_,z) => z.val + 2

def atBar : Node → ℕ → Bar
  | front a, n => if n = 0 then x0 else x1
  | front b, n => if n = 0 then x2 else x1
  | front c, n => if n = 0 then x2 else x3
  | front d, n => if n = 0 then x4 else x3
  | back a, n => if n = 0 then y2 else y3
  | back b, n => if n = 0 then y0 else y1
  | back c, n => if n = 0 then y4 else y3
  | back d, n => if n = 0 then y2 else y1
  | left, _ => y0
  | right, _ => y4

def station : Node → Station
  | front r | back r => r
  | _ => a

theorem at_bar {t : Node} {r : Bar} (h : inside e t ∈ ends k g (e,.inl r)) :
    atBar t (rank (k := k) (.inl r)) = r := by
  cases r <;> simp [ends,inside,Sym2.mem_iff] at h <;>
    first | subst t; rfl | rcases h with rfl | rfl <;> rfl

theorem at_spoke {t : Node} {r : Station} {z : Fin (k-2)}
    (h : inside e t ∈ ends k g (e,.inr (r,z))) : station t = r := by
  simp [ends,inside,Sym2.mem_iff] at h
  rcases h with rfl|rfl <;> rfl

theorem rank_lt (two : 2 ≤ k) (i : Slot k) : rank i < k := by
  rcases i with r|⟨r,z⟩
  · cases r <;> simp only [rank] <;> omega
  simp only [rank]
  omega

theorem rank_unique {t : Node} (hi : inside e t ∈ ends k g (e,i))
    (hj : inside e t ∈ ends k g (e,j)) (eq : rank i = rank j) : i = j := by
  rcases i with r|⟨r,z⟩ <;> rcases j with u|⟨u,w⟩
  · exact congrArg Sum.inl ((at_bar hi).symm.trans
      ((congrArg (atBar t) eq).trans (at_bar hj)))
  · cases r <;> simp only [rank] at eq <;> omega
  · cases u <;> simp only [rank] at eq <;> omega
  have h := (at_spoke hi).symm.trans (at_spoke hj)
  have hw : z = w := by
    simp only [rank] at eq
    exact Fin.ext (Nat.add_right_cancel eq)
  rw [h,hw]

def ordinary (_two : 2 ≤ k) (s : E → ℕ) (e : E) (i : Slot k) : ℕ :=
  Equiv.swap 0 (s e) (rank i)

theorem ordinary_ok (two : 2 ≤ k) (nl : ∀ e, ¬(g e).IsDiag)
    (ok : Proper g s) (bd : ∀ e, s e < k) :
    Proper (ends k g) (fun h => ordinary two s h.1 h.2) ∧
    ∀ h : Edges E k, ordinary two s h.1 h.2 < k := by
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ ⟨ne,(v|⟨h,t⟩),hi,hj⟩ eq
    · have pv (e : E) (i : Slot k) (hv : Sum.inl v ∈ ends k g (e,i)) :
          v ∈ g e ∧ ordinary two s e i = s e := by
        rcases old.mp hv with ⟨rfl,he⟩|⟨rfl,he⟩
        · exact ⟨he.symm ▸ Sym2.out_fst_mem _,by simp [ordinary,rank]⟩
        exact ⟨he.symm ▸ Sym2.out_snd_mem _,by simp [ordinary,rank]⟩
      obtain ⟨ve,se⟩ := pv _ _ hi
      obtain ⟨vf,sf⟩ := pv _ _ hj
      by_cases same : e = f
      · subst f
        have diff : (g e).out.1 ≠ (g e).out.2 := by
          intro h
          exact nl e ((Sym2.mk_fst_out_snd_out (g e)) ▸
            (Sym2.mk_isDiag_iff.mpr h : s((g e).out.1,(g e).out.2).IsDiag))
        have a := old.mp hi
        have b := old.mp hj
        grind
      exact ok _ _ ⟨same,v,ve,vf⟩ (se.symm.trans (eq.trans sf))
    · have he := owner hi
      have hf := owner hj
      subst e
      subst f
      exact ne (congrArg (Prod.mk h) (rank_unique hi hj
        ((Equiv.swap 0 (s h)).injective eq)))
  rintro ⟨e,i⟩
  have hi := rank_lt two i
  have he := bd e
  dsimp only [ordinary]
  by_cases a : rank i = 0
  · simpa [a] using he
  by_cases b : rank i = s e
  · rw [b,Equiv.swap_apply_right]
    omega
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

#print axioms loopless
#print axioms old
#print axioms owner
#print axioms at_bar
#print axioms at_spoke
#print axioms rank_lt
#print axioms rank_unique
#print axioms ordinary_ok

variable {w : Edges E k → ℕ}

def lists (L : E → Finset ℕ) (i : Edges E k) := L i.1

def spare (w : Edges E k → ℕ) (L : E → Finset ℕ) (e : E) (r : Station) :=
  L e \ univ.image (fun z : Fin (k-2) => w (e,.inr (r,z)))

/-- At either end of the bundle the two bars exhaust precisely the same pair. -/
theorem pair_at (pr : Proper (ends k g) w) (fit : ∀ i, w i ∈ lists L i)
    (sz : (L e).card = k) (t : Node) (r : Station) (u v : Bar) (ne : u ≠ v)
    (hu : inside e t ∈ ends k g (e,.inl u)) (hv : inside e t ∈ ends k g (e,.inl v))
    (hs : ∀ z : Fin (k-2), inside e t ∈ ends k g (e,.inr (r,z))) :
    {w (e,.inl u),w (e,.inl v)} = spare w L e r := by
  let m (z : Fin (k-2)) := w (e,.inr (r,z))
  have inj : Function.Injective m := by
    intro i j eq
    by_contra bad
    exact pr _ _ ⟨by simp [bad],_,hs i,hs j⟩ eq
  have sub : univ.image m ⊆ L e := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact fit (e,.inr (r,z))
  have diff : w (e,.inl u) ≠ w (e,.inl v) := pr _ _ ⟨by simp [ne],_,hu,hv⟩
  have bar (b : Bar) (h : inside e t ∈ ends k g (e,.inl b)) :
      w (e,.inl b) ∈ spare w L e r := by
    refine mem_sdiff.mpr ⟨fit _,?_⟩
    intro h'
    obtain ⟨z,_,eq⟩ := mem_image.mp h'
    exact pr _ _ ⟨by simp,_,hs z,h⟩ eq
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact bar u hu
    rw [mem_singleton] at h
    exact h.symm ▸ bar v hv
  change (L e \ univ.image m).card ≤ _
  rw [card_sdiff_of_subset sub,sz,card_image_of_injective _ inj,card_univ,
    Fintype.card_fin,card_pair diff]
  omega

theorem unordered {u v r t : ℕ} (h : ({u,v} : Finset ℕ) = {r,t}) (ne : u ≠ v) :
    (u = r ∧ v = t) ∨ (u = t ∧ v = r) := by
  have a : u ∈ ({r,t} : Finset ℕ) := h ▸ mem_insert_self _ _
  have b : v ∈ ({r,t} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at a b
  grind

/-- Four unordered pairs suffice, without a separate parity lemma. -/
theorem transmit (pr : Proper (ends k g) w) (fit : ∀ i, w i ∈ lists L i)
    (sz : (L e).card = k) : w (e,.inl x0) = w (e,.inl x4) := by
  let W (r : Bar) := w (e,.inl r)
  have same (r : Station) (i j u v : Bar) (ne : i ≠ j) (ns : u ≠ v)
      (hi : inside e (front r) ∈ ends k g (e,.inl i))
      (hj : inside e (front r) ∈ ends k g (e,.inl j))
      (hu : inside e (back r) ∈ ends k g (e,.inl u))
      (hv : inside e (back r) ∈ ends k g (e,.inl v)) :
      W i ≠ W j ∧ ((W i = W u ∧ W j = W v) ∨ (W i = W v ∧ W j = W u)) := by
    have h1 := pair_at pr fit sz _ r i j ne hi hj (fun _ => Sym2.mem_mk_left _ _)
    have h2 := pair_at pr fit sz _ r u v ns hu hv (fun _ => Sym2.mem_mk_right _ _)
    have diff : W i ≠ W j := pr _ _ ⟨by simp [ne],_,hi,hj⟩
    exact ⟨diff,unordered (h1.trans h2.symm) diff⟩
  have A := same a x0 x1 y2 y3 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have B := same b x1 x2 y0 y1 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have C := same c x2 x3 y3 y4 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have D := same d x3 x4 y1 y2 (by decide) (by decide) (Sym2.mem_mk_right _ _)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  change W x0 = W x4
  grind only

theorem readback (sz : ∀ e, (L e).card = k) (sol : Sol (ends k g) (lists L)) :
    Sol g L := by
  obtain ⟨w,pr,fit⟩ := sol
  have pick (e : E) (v : V) (ve : v ∈ g e) :
      ∃ r : Bar, Sum.inl v ∈ ends k g (e,.inl r) ∧ w (e,.inl r) = w (e,.inl x0) := by
    have h := ve
    rw [← Sym2.mk_fst_out_snd_out (g e),Sym2.mem_iff] at h
    rcases h with h | h
    · exact ⟨x0,old.mpr (Or.inl ⟨rfl,h⟩),rfl⟩
    exact ⟨x4,old.mpr (Or.inr ⟨rfl,h⟩),(transmit pr fit (sz e)).symm⟩
  refine ⟨fun e => w (e,.inl x0),?_,fun e => fit (e,.inl x0)⟩
  rintro e f ⟨ne,v,ve,vf⟩ eq
  obtain ⟨i,hi,ei⟩ := pick _ _ ve
  obtain ⟨j,hj,ej⟩ := pick _ _ vf
  exact pr _ _ ⟨by simp [ne],_,hi,hj⟩ (ei.trans (eq.trans ej.symm))

#print axioms pair_at
#print axioms unordered
#print axioms transmit
#print axioms readback

theorem leaf (h : inside e left ∈ ends k g (f,i)) : (f,i) = (e,.inl y0) := by
  have eq := owner h
  subst f
  rcases i with r|⟨r,z⟩
  · cases r <;> simp [ends,inside,Sym2.mem_iff] at h ⊢
  simp [ends,inside,Sym2.mem_iff] at h

/-- If a set had no positive-degree defect it would be closed under
incidence. Propagate absence from the leaf through both paths. -/
theorem every_piece (three : 3 ≤ k) (pr : Proper (ends k g) w) (bd : ∀ i, w i < k) :
    EveryPiece (ends k g) w k := by
  rintro U ⟨⟨e,i⟩,hi⟩
  by_contra no
  let absent (r : Slot k) := (e,r) ∉ U
  have step (t : Node) (r u : Slot k)
      (hr : inside e t ∈ ends k g (e,r)) (hu : inside e t ∈ ends k g (e,u))
      (out : absent r) : absent u := by
    intro insideU
    exact no ⟨inside e t,⟨(e,u),insideU,hu⟩,w (e,r),bd _,fun h hh th =>
      pr _ _ ⟨fun eq => out (eq ▸ hh),_,th,hr⟩⟩
  have l : absent (.inl y0) := by
    intro hy
    have miss : ∃ j < k, w (e,.inl y0) ≠ j := by
      by_cases z : w (e,.inl y0) = 0
      · exact ⟨1,by omega,by omega⟩
      exact ⟨0,by omega,z⟩
    obtain ⟨j,hj,nj⟩ := miss
    refine no ⟨inside e left,⟨(e,.inl y0),hy,Sym2.mem_mk_left _ _⟩,j,hj,?_⟩
    rintro ⟨f,r⟩ _ h
    rw [leaf h]
    exact nj
  have m := step (back b) (.inl y0) (.inl y1) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) l
  have n := step (back d) (.inl y1) (.inl y2) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) m
  have o' := step (back a) (.inl y2) (.inl y3) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) n
  have p' := step (back c) (.inl y3) (.inl y4) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) o'
  have spokes (r : Station) (z : Fin (k-2)) : absent (.inr (r,z)) := by
    have fromBar (u : Bar) (h : inside e (back r) ∈ ends k g (e,.inl u)) :=
      step (back r) (.inl u) (.inr (r,z)) h (Sym2.mem_mk_right _ _)
    cases r
    · exact fromBar y2 (Sym2.mem_mk_right _ _) n
    · exact fromBar y0 (Sym2.mem_mk_right _ _) l
    · exact fromBar y3 (Sym2.mem_mk_right _ _) o'
    · exact fromBar y1 (Sym2.mem_mk_right _ _) m
  let z : Fin (k-2) := ⟨0,by omega⟩
  have frontBar (r : Station) (u : Bar) (h : inside e (front r) ∈ ends k g (e,.inl u)) :=
    step (front r) (.inr (r,z)) (.inl u) (Sym2.mem_mk_left _ _) h (spokes r z)
  have all (r : Slot k) : absent r := by
    rcases r with u|⟨r,j⟩
    · cases u
      · exact frontBar a x0 (Sym2.mem_mk_right _ _)
      · exact frontBar a x1 (Sym2.mem_mk_left _ _)
      · exact frontBar b x2 (Sym2.mem_mk_left _ _)
      · exact frontBar c x3 (Sym2.mem_mk_left _ _)
      · exact frontBar d x4 (Sym2.mem_mk_left _ _)
      · exact l
      · exact m
      · exact n
      · exact o'
      · exact p'
    exact spokes r j
  exact all i hi

theorem edge_count [Fintype E] (three : 3 ≤ k) :
    Fintype.card (Edges E k) = Fintype.card E * (4*k+2) := by
  have sb : Fintype.card Bar = 10 := by decide
  have ss : Fintype.card Station = 4 := by decide
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,sb,ss]
  congr 1
  omega

/-- No connectedness or defect is required of the original graph. -/
theorem from_bad [Fintype E] (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k)
    (large : ∀ i, k ≤ (L i).card) (no : ¬ Sol g L) :
    HasLeast k (Fintype.card E * (4*k+2)) := by
  choose A sub sz using fun i => exists_subset_card_eq (large i)
  have failure : ¬ Sol g A := by
    rintro ⟨w,pr,fit⟩
    exact no ⟨w,pr,fun i => sub i (fit i)⟩
  by_cases three : 3 ≤ k
  · obtain ⟨pr,lt⟩ := ordinary_ok (show 2 ≤ k by omega) nl ok bd
    rw [← edge_count three]
    exact of_every_piece (L := lists A) (loopless k g) pr lt (every_piece three pr lt)
      (fun i => (sz i.1).ge) (fun sol => failure (readback sz sol))
  exact (failure (LECC.PaletteBlocks.smallDegree k (by omega) V E g nl s ok bd A sz)).elim

/-- The unbounded equivalence uses *connected* positive-degree short roots.
It makes no claim about invoking either direction at the same edge bound. -/
theorem target_iff_below : TargetWithWitness ↔ ∀ k n, Below k n := by
  refine ⟨below_of_target,?_⟩
  rintro h V E inst g nl k ⟨s,ok,bd⟩ L large
  by_contra bad
  obtain ⟨W,D,ft,_,a,p,B,H⟩ := from_bad nl ok bd large bad
  exact H.bad (h k (Fintype.card D + 1) W D (Nat.lt_succ_self _) a p B H.toShort)

theorem target_iff_no_least :
    Target ↔ ∀ k cap, ¬ HasLeast k cap := by
  rw [target_iff_targetWithWitness,target_iff_below]
  constructor
  · rintro h k cap ⟨V,E,ft,_,g,p,L,H⟩
    exact H.bad (h k (Fintype.card E + 1) V E (Nat.lt_succ_self _) g p L H.toShort)
  intro no k n V E ft lt g p L H
  by_contra bad
  exact no k _ (least_of_failure ⟨V,E,ft,rfl,g,p,L,H,bad⟩)

#print axioms leaf
#print axioms every_piece
#print axioms edge_count
#print axioms from_bad
#print axioms target_iff_below
#print axioms target_iff_no_least

end
end LECC.SWRoot.Port
```

### LECC_SW_ROOT_LEAN_LINK.lean

```lean
import LECC_SW_ROOT_LEAN_PORT
import LECC_U3_TWIN

/-! # Converting the bounded induction hypothesis to the two-port interface -/

open LECC.General LECC.Hole Finset
open scoped Classical
namespace LECC.SWRoot

theorem linked_of_connectedAt {V E : Type} {g : E → Sym2 V} {p : V}
    (h : LECC.Twin.ConnectedAt g p) : Linked g := by
  intro P ha hb
  by_contra cut
  let R (v : V) := ∃ i, P i ∧ v ∈ g i
  have step (i u v) (hu : u ∈ g i) (hv : v ∈ g i) (x : R u) : R v := by
    obtain ⟨j,pj,uj⟩ := x
    have pi : P i := by
      by_contra no
      exact cut ⟨j,i,pj,no,fun eq => no (eq ▸ pj),u,uj,hu⟩
    exact ⟨i,pi,hv⟩
  have base : R p := by
    by_contra np
    obtain ⟨i,pi⟩ := ha
    exact h (fun t => ¬ R t) np (fun j u v hu hv nu rv => nu (step j v u hv hu rv))
      (g i).out.1 ⟨i,pi,Sym2.out_fst_mem _⟩
  obtain ⟨j,nj⟩ := hb
  obtain ⟨i,pi,vi⟩ := h R base step (g j).out.1
  exact cut ⟨i,j,pi,nj,fun eq => nj (eq ▸ pi),_,vi,Sym2.out_fst_mem _⟩

theorem Below.twin {k n : ℕ} (h : Below k n) : LECC.Twin.Small k n := by
  intro V E fv fe lt g nl p conn touch s ok bd free L sh lo
  exact h.solve lt nl ok bd (linked_of_connectedAt conn) touch free
    (fun i hi => (sh i hi).ge) (fun i hi => (lo i hi).ge)

#print axioms linked_of_connectedAt
#print axioms Below.twin

/- Remove unused labels before applying the finite-vertex hypothesis. -/

theorem connected_of_linked {V E : Type} {g : E → Sym2 V} {p : V}
    (h : Linked g) (active : ∀ v, ∃ i, v ∈ g i) : LECC.Twin.ConnectedAt g p := by
  intro P hp step v
  by_contra nv
  obtain ⟨i,pi⟩ := active p
  obtain ⟨j,vj⟩ := active v
  let R (a : E) := ∀ u ∈ g a, P u
  have ri : R i := fun u hu => step i p u pi hu hp
  have nj : ¬ R j := fun r => nv (r v vj)
  obtain ⟨a,b,ra,nb,_,w,wa,wb⟩ := h R ⟨i,ri⟩ ⟨j,nj⟩
  exact nb (fun u hu => step b w u wb hu (ra w wa))

theorem Short.finite {V E : Type} [Fintype E] {k : ℕ} {g : E → Sym2 V} {p : V}
    {L : E → Finset ℕ} (H : Short k g p L) :
    ∃ (W : Type) (_ : Fintype W) (a : E → Sym2 W) (q : W),
      LECC.Twin.ConnectedAt a q ∧ Short k a q L ∧ (∀ c, Proper g c ↔ Proper a c) := by
  let S := univ.biUnion fun i => (g i).toFinset
  have supp (i : E) (v : V) (h : v ∈ g i) : v ∈ S :=
    mem_biUnion.mpr ⟨i,mem_univ _,Sym2.mem_toFinset.mpr h⟩
  let a (i : E) := (g i).attachWith (supp i)
  have proj (i : E) : (a i).map Subtype.val = g i := Sym2.attachWith_map_subtypeVal _
  have mem (i) (v : ↥S) : v ∈ a i ↔ v.val ∈ g i := by
    rw [← proj i]
    constructor
    · exact fun h => Sym2.mem_map.mpr ⟨v,h,rfl⟩
    intro h
    obtain ⟨u,hu,eq⟩ := Sym2.mem_map.mp h
    exact (Subtype.ext eq : u = v) ▸ hu
  have active (v : ↥S) : ∃ i, v ∈ a i := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp v.property
    exact ⟨i,(mem i v).mpr (Sym2.mem_toFinset.mp h)⟩
  have conn : Linked a := by
    intro P yes no
    obtain ⟨i,j,pi,nj,ne,v,vi,vj⟩ := H.linked P yes no
    let u : ↥S := ⟨v,supp i v vi⟩
    exact ⟨i,j,pi,nj,ne,u,(mem i u).mpr vi,(mem j u).mpr vj⟩
  have nl (i) : ¬(a i).IsDiag := by
    intro bad
    apply H.loopless i
    rw [← proj i]
    exact (Sym2.isDiag_map Subtype.val_injective).mpr bad
  have transfer (c : E → ℕ) : Proper g c ↔ Proper a c := by
    have eq : (fun i => (a i).map Subtype.val) = g := funext proj
    exact eq ▸ (LECC.Ports.mapProper (g := a) (c := c) Subtype.val_injective)
  obtain ⟨i,hi⟩ := card_pos.mp H.positive
  have pi := (mem_filter.mp hi).2
  let q : ↥S := ⟨p,supp i p pi⟩
  obtain ⟨s,ok,bd⟩ := H.rows
  have same : starAt a q = starAt g p := by
    ext j
    simp only [starAt,mem_filter,mem_univ,true_and]
    exact mem j q
  refine ⟨↥S,inferInstance,a,q,connected_of_linked conn active,
    ⟨nl,⟨s,(transfer s).mp ok,bd⟩,conn,by rw [same]; exact H.positive,
      by rw [same]; exact H.defect,?_⟩,transfer⟩
  intro j
  by_cases hj : p ∈ g j
  · rw [H.sizes,ite_eq_left hj,ite_eq_left ((mem j q).mpr hj)]
  rw [H.sizes,ite_eq_right hj,ite_eq_right (mt (mem j q).mp hj)]

theorem Least.finite {V E : Type} [Fintype E] {k : ℕ} {g : E → Sym2 V} {p : V}
    {L : E → Finset ℕ} (H : Least k g p L) :
    ∃ (W : Type) (_ : Fintype W) (a : E → Sym2 W) (q : W),
      LECC.Twin.ConnectedAt a q ∧ Least k a q L ∧ (∀ c, Proper g c ↔ Proper a c) := by
  obtain ⟨W,fw,a,q,conn,H',eq⟩ := H.toShort.finite
  refine ⟨W,fw,a,q,conn,⟨H',?_,H.smaller⟩,eq⟩
  rintro ⟨c,ok,fit⟩
  exact H.bad ⟨c,(eq c).mpr ok,fit⟩

theorem below_of_twin {k n : ℕ} (sm : LECC.Twin.Small k n) : Below k n := by
  intro V E ft lt g p L H
  obtain ⟨W,fw,a,q,conn,X,transfer⟩ := H.finite
  obtain ⟨s,ok,bd⟩ := X.rows
  obtain ⟨i,hi⟩ := card_pos.mp X.positive
  obtain ⟨c,pr,fit⟩ := sm W E lt a X.loopless q conn ⟨i,(mem_filter.mp hi).2⟩
    s ok bd ((degree_iff ok bd q).mp X.defect) L
    (fun j hj => by rw [X.sizes,ite_eq_left hj])
    (fun j hj => by rw [X.sizes,ite_eq_right hj])
  exact ⟨c,(transfer c).mpr pr,fit⟩

theorem below_iff_twin (k n : ℕ) : Below k n ↔ LECC.Twin.Small k n :=
  ⟨Below.twin,below_of_twin⟩

theorem target_iff_twin : Target ↔ ∀ k n, LECC.Twin.Small k n := by
  rw [target_iff_targetWithWitness,Port.target_iff_below]
  exact ⟨fun h k n => (h k n).twin,fun h k n => below_of_twin (h k n)⟩

#print axioms connected_of_linked
#print axioms Short.finite
#print axioms Least.finite
#print axioms below_of_twin
#print axioms below_iff_twin
#print axioms target_iff_twin

end LECC.SWRoot
```
