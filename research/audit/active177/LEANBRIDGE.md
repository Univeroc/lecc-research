# 普通行匹配缺额至多二时的静态列表边染色

2027-01-02 · [Lean 源码](../ACTIVE177_ROWS.lean) · [原目标](../GeneralListEdgeColoringSpec.lean) · [两行补色](../DIRECT_FINISH_TWO.lean)

## 结论与边界

给定有限无环多重图、普通合法 $k$ 边染色 $r$ 和固定列表 $|L(e)|\ge k$。同一个普通色的边组成一行，平行边各自保留编号。把每行连到该行所有边都能用的真色。如果该二部图有一个覆盖至少 $k-2$ 行的匹配，就存在整张图的合法列表边染色。更强地，**任意预先指定的匹配只要漏掉至多两个非空行，就能保留其全部指定代表并完成染色**。小于二时将 $k-2$ 解释为零。

匹配条件能从原列表与指定普通染色直接检查。它对整图可染只有充分性。一般静态 LECC 和一般三列表情形仍待证。

## 查新和适用条件

先查看本轮联合检索记录，再联网检索 list edge coloring 和 list edge colouring，结合 matching、transversal、Hall、common，核对 arXiv、Palomar、GitHub 及 mathlib 源码。两次细分 arXiv 查询被限流，随后合并两种拼写重查成功。检索结果中未定位到一般静态解答，也不能据此断言下述 Hall 应用具有首创性。

- [arXiv 联合查询](https://export.arxiv.org/api/query?search_query=%28all%3A%22list+edge+coloring%22+OR+all%3A%22list+edge+colouring%22%29+AND+%28all%3A%22transversal%22+OR+all%3A%22matching%22+OR+all%3A%22Hall%22+OR+all%3A%22common%22%29&sortBy=lastUpdatedDate&sortOrder=descending&max_results=18) 返回的 [2608.22895v2](https://arxiv.org/abs/2608.22895v2) 针对特定完全图族，不能提供任意图的行匹配保证。
- [Palomar 美式拼写](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring) 与 [英式拼写](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring) 的联合记录及补查 matching 的第 4997 版，未见该一般证明。[在线反例源码](https://github.com/truth-mines/online-list-edge-colouring-counterexample/blob/4e1f19395224249d74e876b935672eb8b06d6edd/OnlineListEdgeColouring/Main.lean) 对同一图给出三列表可染和不能三画色的区分。
- [Goel 预印本 v1](https://doi.org/10.5281/zenodo.25862403) 的条件是相邻边两两至多共有两色，文中明确保留限制。本稿讨论同一匹配内的全行交集，不调用该稿的结论。[外部 Lean 代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/ListEdgeColouring/RigidRemovableFactor.lean) 仅作接口对照，未据此认定原猜想获证。
- [mathlib 有限 Hall 定理源码](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Combinatorics/Hall/Finite.lean) 中的有限指标集版本可以直接处理有限行集和不必有界的自然数真色。下文使用本机 Lean 4.35.0 所配 mathlib 的同名定理。

在线屏障　选择代表前要同时读取各边完整的静态列表。

核定向屏障　不假定线图上存在满足出度界的核完美定向。

DP 屏障　同一真色在一条余边的两端至多删除一次，任意对应约束下不能如此计数。

## 证明

记 $A_i=\bigcap_{r(e)=i}L(e)$。空行的候选集合取 $\{0,\ldots,k-1\}\cup\bigcup_e L(e)$。任何含空行的行集的邻域大小至少为 $k$，所以空行不会妨碍下式。记 $N(X)=\bigcup_{i\in X}A_i$。

**缺额 Hall 定理。** 有限指标集 $I$ 上的有限集合族有覆盖至少 $|I|-b$ 项的互异代表系统，当且仅当

$$
|X|\le |N(X)|+b\qquad(X\subseteq I).
$$

必要性来自 $X$ 内未匹配的指标至多 $b$ 个。充分性可给每个集合同时加入相同的 $b$ 个虚色。对非空 $X$，新并集大小增加恰好 $b$，故可用有限 Hall 定理。虚色与真色在 Lean 中分属不交和的两侧。删去选中虚色的指标，至多丢掉 $b$ 项，余下均用互异真色。

**接回。** 取 $b=2$，或直接给出一个只漏至多两个非空行的匹配。记被匹配行集为 $S$。每行所有边固定成该行的真色代表。同行无邻接，不同行代表互异，这部分已经合法。

1. 若 $|S|+2\le k$，每条余边至多损失 $|S|$ 个真色，至少还剩两个选择。剩余非空行的行号可单射进布尔类型，所以余图有普通二边染色。已有的两行补色定理按照路径和偶圈求解，保留全部固定边。
2. 若 $|S|+2>k$，至多剩下一行。有余边时 $|S|<k$，于是每条余边都能从原表选到避开全部已用代表的色。余边之间无邻接，可以独立完成。这也覆盖 $k=0,1$。

**允许一行使用不同真色。** 给定已合法着色的行集 $S$，余下至多两行。若余边 $e$ 满足 $|L(e)|\ge |S|+2$，且从每个已选行内的相邻边至多看见一个属于 $L(e)$ 的真色，按行计数仍能保留两色。为每个有损失的行选择该真色，其余行任取一个占位值，得到大小不超过 $|S|$ 的禁色覆盖。占位值只用于下界，实际补色仍使用真实余表。

**分块选色。** 允许把每个已选行拆成若干块。每块给一个所在各边都允许的候选色集。可能在相邻处争用同名的两块必须不同且属于同一组。若某余边在同一已选行的两条相邻边上可能分别损失两个不同的表内色，就让这两条边同块。用有序对（组号，候选色）作代表，检查普通 Hall 不等式。它给出每块一个真色，组内互异，跨组可重复，上一段的逐行损失界自动成立。这是一项附加的充分判据。

## 判据之间的区别

取 $K_4$，给一颗三边星都配表 $\{0,1,2\}$，其余三角形都配表 $\{3,4,5\}$。每个普通三边染色的三行都是对边对，每行恰有一条星边和一条三角形边。因此所有行交集为空，最大行匹配为零，小于所需的一行。

任选一行，把两边分成两个单边块，分别取 0 和 3。每条余边的列表最多包含二者之一，故可按局部版完成。直接给星边依次用 0、1、2，三角形边依次用 3、4、5，也可验证整图有解。因此即使允许重选普通分解，行匹配判据仍会遗漏可染输入。

另用 Python 遍历 $3^6$ 种行号安排，得到 6 种带标号的合法普通染色。对每份染色的 3 个首行选择和每行 9 种独立取色逐一检查，共 162 次，均满足每条余边至少剩两色且可补全。这项有限自查只涉及该例。

[已有压力检验 §4](../LECC_ROW_CONFLICTS.md) 还给出可染输入，使任何普通分解的任何首行都无法达到单行损失至多一色。这里不把该限制升级为一般证明所需的前提。

## 形式核验

命名空间为 `LECC.Active177Rows`。本次使用 Lean 4.35.0，先用已有编译接口，再在独立临时目录从源码重建六项本地依赖并检查最终文件。八项公开定理均在警告视为错误时通过，公理检查仅列出 `propext`、`Classical.choice`、`Quot.sound`。没有引入猜想作公理，也无占位证明。上述 $K_4$ 说明为手证，未作为第九条 Lean 定理。

| 定理 | 核验内容 |
|---|---|
| `partialSDR_iff` | 任意缺额 $b$ 的 Hall 充要条件 |
| `localRowsKeep` | 局部按行计算损失，保留已染部分 |
| `matchedUsedRowsKeep` | 漏掉至多两个非空行，保留所有输入代表 |
| `matchedRowsKeep` | 任意大小至少 $k-2$ 的匹配都能原样扩展 |
| `matchedRows` | 只需存在匹配即可求得全图列表染色 |
| `rowHall` | 由候选真色并集的基数条件获得全图染色 |
| `witnessRowHall` | 与目标的自然数普通染色接口相同，仍需 Hall 条件 |
| `blockHallKeep` | 用分组的块代表构造合法前置染色并补全 |

以下 PowerShell 从项目根目录执行。它只在临时目录写入编译结果。末尾附上本轮 Lean 文件全文和六个本地依赖，便于离线复核。

```powershell
$ErrorActionPreference = 'Stop'
# Activate the local toolchain before running these commands.
$lib = '<mathlib>'
$out = Join-Path $env:TEMP ('d177-rows-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $out | Out-Null
$deps = Get-ChildItem -LiteralPath "$lib\.lake\packages" -Directory |
  ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }
$env:LEAN_PATH = (@($out, "$lib\.lake\build\lib\lean") + @($deps)) -join ';'
Set-Location -LiteralPath audit
lean --version
Write-Output $out
$names = 'GeneralListEdgeColoringSpec', 'LECC_DIRECT_ARC', 'DIRECT_TWIN_JOIN',
  'DIRECT_TWIN_ARC', 'DIRECT_TWIN_LAYOUT', 'DIRECT_FINISH_TWO', 'ACTIVE177_ROWS'
foreach ($name in $names) {
  Write-Output "Building $name"
  lean -DwarningAsError=true -o "$out\$name.olean" "$name.lean"
  if ($LASTEXITCODE -ne 0) { throw "Lean failed in $name" }
}
```

## 复核附录

按标题文件名将下列七段内容分别保存到项目的 `audit` 目录，即可使用上面的命令。附录按 UTF-8 和 LF 换行保存。

### ACTIVE177_ROWS.lean

```lean
import DIRECT_FINISH_TWO
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

/-!
# Matching ordinary colour classes, with two classes left over

Online: the intersections use complete, fixed input lists before any choice.
Kernel orientation: no orientation of the line graph is assumed or built.
DP: deletion at both ends of a remaining edge uses equality of true names.

The list-colouring conclusions here are conditional on input data. They are
not a proof of the unrestricted conjecture.
-/

namespace LECC.Active177Rows
open General TwinJoin TwinLayout Finset
open scoped Classical

section Hall
variable {I : Type} [Fintype I]

/-- At most b indices may be left without distinct representatives. -/
def PartialSDR (A : I → Finset ℕ) (b : ℕ) : Prop :=
  ∃ (S : Finset I) (f : I → ℕ), Fintype.card I ≤ S.card + b ∧
    Set.InjOn f ↑S ∧ ∀ i ∈ S, f i ∈ A i

theorem partialSDR_iff (A : I → Finset ℕ) (b : ℕ) :
    PartialSDR A b ↔ ∀ X : Finset I, X.card ≤ (X.biUnion A).card + b := by
  constructor
  · rintro ⟨S,f,large,inj,mem⟩ X
    have count : (X ∩ S).card ≤ (X.biUnion A).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        obtain ⟨hx,hs⟩ := mem_inter.mp hi
        exact mem_biUnion.mpr ⟨i,hx,mem i hs⟩
      · exact fun _ hi _ hj => inj (mem_inter.mp hi).2 (mem_inter.mp hj).2
    have h := card_union_add_card_inter X S
    have u := card_le_univ (X ∪ S)
    omega
  · intro hall
    let B (i : I) := (A i).disjSum (univ : Finset (Fin b))
    have full (X : Finset I) : X.card ≤ (X.biUnion B).card := by
      rcases X.eq_empty_or_nonempty with he|⟨i,hi⟩
      · simp [he]
      have sub : (X.biUnion A).disjSum (univ : Finset (Fin b)) ⊆ X.biUnion B := by
        intro z hz
        cases z with
        | inl a =>
          obtain ⟨j,hj,m⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hz)
          exact mem_biUnion.mpr ⟨j,hj,inl_mem_disjSum.mpr m⟩
        | inr d => exact mem_biUnion.mpr ⟨i,hi,inr_mem_disjSum.mpr (mem_univ d)⟩
      exact (hall X).trans (by simpa using card_le_card sub)
    obtain ⟨u,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp full
    let S := univ.filter fun i => ∃ a, u i = Sum.inl a
    let f (i : I) := Sum.elim id (fun _ => 0) (u i)
    have real (i) (hi : i ∈ S) : u i = Sum.inl (f i) := by
      obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
      simp [f,ha]
    have missed : Sᶜ.image u ⊆ (∅ : Finset ℕ).disjSum (univ : Finset (Fin b)) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      cases h : u i with
      | inl a => exact (mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,a,h⟩)).elim
      | inr d => exact inr_mem_disjSum.mpr (mem_univ d)
    have small : Sᶜ.card ≤ b := by
      simpa [card_image_of_injective _ inj] using card_le_card missed
    refine ⟨S,f,?_,?_,?_⟩
    · have := card_add_card_compl S
      omega
    · intro i hi j hj eq
      exact inj ((real i hi).trans ((congrArg Sum.inl eq).trans (real j hj).symm))
    · intro i hi
      have m := ok i
      rw [real i hi] at m
      exact inl_mem_disjSum.mp m

#print axioms partialSDR_iff
end Hall

private theorem inResidual {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
    {P : E → Prop} {c : E → ℕ} {x : Rest P} {a : ℕ} (m : a ∈ L x.val)
    (avoid : ∀ f, P f → Adj g x.val f → a ≠ c f) : a ∈ D g L P c x :=
  mem_filter.mpr ⟨m,avoid⟩

section Rows
variable {V E : Type} [Fintype E] {k : ℕ}
    (g : E → Sym2 V) (L : E → Finset ℕ) (r : E → Fin k)

/-- Empty rows have at least k candidates and cannot obstruct Hall. -/
noncomputable def common (L : E → Finset ℕ) (r : E → Fin k) (i : Fin k) : Finset ℕ :=
  (range k ∪ univ.biUnion L).filter fun a => ∀ e, r e = i → a ∈ L e

/-- A retained ordinary row can use different real colours, provided each
remaining edge sees at most one of its own names from that row. -/
theorem localRowsKeep (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (S : Finset (Fin k)) (few : (univ.image r \ S).card ≤ 2)
    (c : E → ℕ) (hp : PrefixOK g L (fun e => r e ∈ S) c)
    (room : ∀ e, r e ∉ S → S.card + 2 ≤ (L e).card)
    (loss : ∀ e, r e ∉ S → ∀ f h, r f ∈ S → r f = r h →
      Adj g e f → Adj g e h → c f ∈ L e → c h ∈ L e → c f = c h) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = c e := by
  let P (e : E) := r e ∈ S
  let T := univ.image r \ S
  have small : Fintype.card (↥T) ≤ Fintype.card Bool := by
    rw [Fintype.card_coe,Fintype.card_bool]
    exact few
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le small
  let rest (x : Rest P) : ↥T := ⟨r x.val,
    mem_sdiff.mpr ⟨mem_image.mpr ⟨x.val,mem_univ _,rfl⟩,x.property⟩⟩
  apply finishTwoKeep g L P c hp (fun x => d (rest x))
  · intro x y a eq
    exact ord _ _ a (congrArg Subtype.val (d.injective eq))
  intro x
  let hit (i : Fin k) (f : E) := r f = i ∧ Adj g x.val f ∧ c f ∈ L x.val
  let q (i : Fin k) : ℕ := if h : ∃ f, hit i f then c h.choose else 0
  have covers (f) (p : P f) (adj : Adj g x.val f) (m : c f ∈ L x.val) :
      c f ∈ S.image q := by
    have h : ∃ z, hit (r f) z := ⟨f,rfl,adj,m⟩
    obtain ⟨eq,a,b⟩ := h.choose_spec
    refine mem_image.mpr ⟨r f,p,?_⟩
    unfold q
    rw [dite_eq_left h]
    exact (loss x.val x.property f h.choose p eq.symm adj a m b).symm
  have sub : L x.val \ S.image q ⊆ D g L P c x := by
    intro a ha
    obtain ⟨m,out⟩ := mem_sdiff.mp ha
    refine inResidual m ?_
    intro f p adj eq
    subst a
    exact out (covers f p adj m)
  have count := (le_card_sdiff (S.image q) (L x.val)).trans (card_le_card sub)
  have lim : (S.image q).card ≤ S.card := card_image_le
  have wide := room x.val x.property
  omega

#print axioms localRowsKeep

/-- A matching missing at most two *nonempty* rows extends without changing
even one of its assigned representatives. -/
theorem matchedUsedRowsKeep (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card) (S : Finset (Fin k)) (few : (univ.image r \ S).card ≤ 2)
    (f : Fin k → ℕ) (inj : Set.InjOn f ↑S) (fit : ∀ e, r e ∈ S → f (r e) ∈ L e) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = f (r e) := by
  let P (e : E) := r e ∈ S
  let c (e : E) := f (r e)
  have hp : PrefixOK g L P c := ⟨fit,fun e z he hz a eq => ord e z a (inj he hz eq)⟩
  by_cases h : S.card + 2 ≤ k
  · apply localRowsKeep g L r ord S few c hp (fun e _ => h.trans (large e))
    intro _ _ _ _ _ eq _ _ _ _
    exact congrArg f eq
  have one : Sᶜ.card ≤ 1 := by
    rw [card_compl,Fintype.card_fin]
    omega
  have pick (x : Rest P) : ∃ a ∈ L x.val, a ∉ S.image f := by
    have ne : S ≠ univ := fun eq => x.property (show r x.val ∈ S by rw [eq]; exact mem_univ _)
    have lt : S.card < k := by simpa using (card_lt_iff_ne_univ S).mpr ne
    have bound := lt_of_le_of_lt (card_image_le (s := S) (f := f)) (lt.trans_le (large x.val))
    exact not_subset.mp (fun sub => (not_le_of_gt bound) (card_le_card sub))
  choose a m out using pick
  refine (exactExtension g L P c).mpr ⟨hp,a,?_,?_⟩
  · intro x y adj
    have same := card_le_one_iff.mp one (mem_compl.mpr x.property) (mem_compl.mpr y.property)
    exact (ord _ _ ((tailAdj g P x y).mp adj) same).elim
  · intro x
    apply inResidual (x := x) (m x)
    intro e p _ eq
    exact out x (mem_image.mpr ⟨r e,p,eq.symm⟩)

/-- A lower bound on the matching size suffices without checking used rows. -/
theorem matchedRowsKeep (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card) (S : Finset (Fin k)) (size : k ≤ S.card + 2)
    (f : Fin k → ℕ) (inj : Set.InjOn f ↑S) (fit : ∀ e, r e ∈ S → f (r e) ∈ L e) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = f (r e) := by
  apply matchedUsedRowsKeep g L r ord large S _ f inj fit
  have sub : univ.image r \ S ⊆ Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  apply (card_le_card sub).trans
  rw [card_compl,Fintype.card_fin]
  omega

/-- No choice of rows or colours is prescribed in this variant. -/
theorem matchedRows (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card)
    (matchable : PartialSDR (common L r) 2) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨T,f,many,inj,mem⟩ := matchable
  rw [Fintype.card_fin] at many
  obtain ⟨w,hw,ok,_⟩ := matchedRowsKeep g L r ord large T many f inj
    (fun e he => (mem_filter.mp (mem _ he)).2 e rfl)
  exact ⟨w,hw,ok⟩

/-- A condition only on the ordinary colouring and the original lists. -/
theorem rowHall (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card)
    (hall : ∀ X : Finset (Fin k), X.card ≤ (X.biUnion (common L r)).card + 2) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  matchedRows g L r ord large ((partialSDR_iff _ _).mpr hall)

/-- The natural-number witness form used by General.TargetWithWitness. -/
theorem witnessRowHall (k : ℕ) (c : E → ℕ) (pr : Proper g c) (bound : ∀ e, c e < k)
    (large : ∀ e, k ≤ (L e).card)
    (hall : ∀ X : Finset (Fin k),
      X.card ≤ (X.biUnion (common L (fun e => ⟨c e,bound e⟩))).card + 2) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  rowHall g L (fun e => ⟨c e,bound e⟩) (fun e f a eq => pr e f a (congrArg Fin.val eq))
    large hall

#print axioms matchedUsedRowsKeep
#print axioms matchedRowsKeep
#print axioms matchedRows
#print axioms rowHall
#print axioms witnessRowHall

/-- Blocks may be smaller than a row. Slots of distinct groups do not
compete for a name. Only block pairs meeting at a vertex and sharing a
candidate name need to compete. Ties guard each remaining edge separately. -/
theorem blockHallKeep {J C : Type} [Finite J] [DecidableEq C]
    (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (S : Finset (Fin k)) (few : (univ.image r \ S).card ≤ 2)
    (room : ∀ e, r e ∉ S → S.card + 2 ≤ (L e).card)
    (q : E → J) (group : J → C) (A : J → Finset ℕ)
    (sub : ∀ e, r e ∈ S → A (q e) ⊆ L e)
    (compete : ∀ e f, r e ∈ S → r f ∈ S → Adj g e f →
      ∀ a, a ∈ A (q e) → a ∈ A (q f) → q e ≠ q f ∧ group (q e) = group (q f))
    (tie : ∀ e, r e ∉ S → ∀ f h, r f ∈ S → r f = r h →
      Adj g e f → Adj g e h →
      ∀ a ∈ A (q f), ∀ b ∈ A (q h), a ∈ L e → b ∈ L e → a ≠ b → q f = q h)
    (hall : ∀ X : Finset J,
      X.card ≤ (X.biUnion fun j => (A j).image fun a => (group j,a)).card) :
    ∃ (v : J → ℕ) (w : E → ℕ), (∀ j, v j ∈ A j) ∧ Proper g w ∧
      (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = v (q e) := by
  let slots (j : J) := (A j).image fun a => (group j,a)
  obtain ⟨u,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let v (j : J) := (u j).2
  have read (j) : v j ∈ A j ∧ u j = (group j,v j) := by
    obtain ⟨a,ma,eq⟩ := mem_image.mp (ok j)
    unfold v
    rw [← eq]
    exact ⟨ma,rfl⟩
  have fit (j) := (read j).1
  have hp : PrefixOK g L (fun e => r e ∈ S) (fun e => v (q e)) := by
    refine ⟨fun e p => sub e p (fit _),?_⟩
    intro e f pe pf adj eq
    change v (q e) = v (q f) at eq
    obtain ⟨ne,same⟩ := compete e f pe pf adj (v (q f)) (by rw [← eq]; exact fit _) (fit _)
    apply ne
    apply inj
    rw [(read (q e)).2,(read (q f)).2,same,eq]
  have loss : ∀ e, r e ∉ S → ∀ f h, r f ∈ S → r f = r h →
      Adj g e f → Adj g e h → v (q f) ∈ L e → v (q h) ∈ L e → v (q f) = v (q h) := by
    intro e out f h p eq a b m n
    by_contra ne
    exact ne (congrArg v (tie e out f h p eq a b _ (fit _) _ (fit _) m n ne))
  obtain ⟨w,hw⟩ := localRowsKeep g L r ord S few _ hp room loss
  exact ⟨v,w,fit,hw⟩

#print axioms blockHallKeep
end Rows
end LECC.Active177Rows
```

### GeneralListEdgeColoringSpec.lean

```lean
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat

/-!
# Acceptance statement for offline list edge colouring

Each element of the finite edge type is a separate edge. Its unordered
endpoints do not identify parallel edges. Colours are natural numbers, which
can encode the finite union of all lists. This file specifies the conjecture
and checks two equivalent formulations. It does not prove the conjecture.

The chromatic-index formulation follows the public statement
OMA.S_wpc_list_edge_colouring_conjecture.main.
-/

namespace LECC.General

def Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Proper {V E : Type} (ends : E → Sym2 V) (c : E → ℕ) : Prop :=
  ∀ e f, Adj ends e f → c e ≠ c f

noncomputable def chromaticIndex {V E : Type} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}

/-- The full target with optimal ordinary edge chromatic index. -/
def Target : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

/-- The same target with a supplied ordinary \(k\)-edge colouring. -/
def TargetWithWitness : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ k : ℕ, (∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, k ≤ (L e).card) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

private theorem optimalWitness {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  classical
  have h : {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}.Nonempty := by
    let ix := Fintype.equivFin E
    refine ⟨Fintype.card E, fun e => (ix e).val, ?_, fun e => (ix e).isLt⟩
    intro e f hef hEq
    exact hef.1 (ix.injective (Fin.ext hEq))
  exact Nat.sInf_mem h

theorem target_iff_targetWithWitness : Target ↔ TargetWithWitness := by
  classical
  constructor
  · intro proveOptimal V E _ ends noLoops k ordinary L large
    have hχ : chromaticIndex ends ≤ k := Nat.sInf_le ordinary
    have subsets : ∀ e, ∃ a : Finset ℕ, a ⊆ L e ∧ a.card = chromaticIndex ends :=
      fun e => Finset.exists_subset_card_eq (hχ.trans (large e))
    choose S hsub hcard using subsets
    obtain ⟨c, proper, inS⟩ := proveOptimal V E ends noLoops S hcard
    exact ⟨c, proper, fun e => hsub e (inS e)⟩
  · intro proveFromWitness V E _ ends noLoops L sizes
    exact proveFromWitness V E ends noLoops (chromaticIndex ends) (optimalWitness ends) L
      (fun e => (sizes e).ge)

#print axioms target_iff_targetWithWitness

end LECC.General
```

### LECC_DIRECT_ARC.lean

```lean
import Std
namespace LECC.Arc
abbrev Tables := List (List Nat)

def valid : Nat → Tables → List Nat → Prop
  | _, [], [] => True
  | a, S::T, b::w => b ∈ S ∧ b ≠ a ∧ valid b T w
  | _, _, _ => False

def step (A S : List Nat) := S.filter fun b => A.any fun a => a != b

theorem memStep (A S : List Nat) (b : Nat) :
    b ∈ step A S ↔ b ∈ S ∧ ∃ a ∈ A, a ≠ b := by
  simp [step]

def reach (A : List Nat) : Tables → List Nat
  | [] => A
  | S::T => reach (step A S) T

theorem exactPath (T : Tables) (A : List Nat) :
    (∃ z, z ∈ reach A T) ↔ ∃ a ∈ A, ∃ w, valid a T w := by
  induction T generalizing A with
  | nil =>
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,ha,[],by simp [valid]⟩
    · rintro ⟨a,ha,_⟩
      exact ⟨a,ha⟩
  | cons S T ih =>
    rw [reach, ih]
    constructor
    · rintro ⟨b,hb,w,hw⟩
      obtain ⟨hs,a,ha,h⟩ := (memStep A S b).mp hb
      exact ⟨a,ha,b::w,hs,Ne.symm h,hw⟩
    · rintro ⟨a,ha,w,hw⟩
      cases w with
      | nil => simp [valid] at hw
      | cons b w =>
        simp only [valid] at hw
        exact ⟨b,(memStep A S b).mpr ⟨hw.1,a,ha,Ne.symm hw.2.1⟩,w,hw.2.2⟩
#print axioms exactPath
end LECC.Arc
namespace LECC.Arc

def pick (A : List Nat) (h : ∃ a, a ∈ A) : {a // a ∈ A} :=
  match A with
  | [] => False.elim (by simp at h)
  | a::_ => ⟨a, by simp⟩

def build (A : List Nat) (T : Tables) (h : ∃ z, z ∈ reach A T) :
    {p : Nat × List Nat // p.1 ∈ A ∧ valid p.1 T p.2} :=
  match T with
  | [] =>
    let a := pick A h
    ⟨(a.val, []), a.property, by simp [valid]⟩
  | S::U =>
    let p := build (step A S) U h
    let b := p.val.1
    have hb := (memStep A S b).mp p.property.1
    let D := A.filter fun a => a != b
    have hd : ∃ a, a ∈ D := by
      simpa [D] using hb.2
    let a := pick D hd
    have ha : a.val ∈ A ∧ a.val ≠ b := by
      simpa [D] using a.property
    ⟨(a.val,b::p.val.2),ha.1,hb.1,Ne.symm ha.2,p.property.2⟩

#print axioms build
#eval (build [1] [[1,2],[2,3],[1,3]] ⟨1,by decide⟩).val
end LECC.Arc

namespace LECC.Arc
def solve (A : List Nat) (T : Tables) :
    {p : Nat × List Nat // p.1 ∈ A ∧ valid p.1 T p.2} ⊕
    PLift (¬ ∃ a ∈ A, ∃ w, valid a T w) :=
  if h : reach A T = [] then
    .inr ⟨by
      intro hw
      have he := (exactPath T A).mpr hw
      simp [h] at he⟩
  else
    .inl (build A T (by
      cases e : reach A T with
      | nil => exact False.elim (h e)
      | cons a l => exact ⟨a,by simp⟩))
#print axioms solve
def run (A : List Nat) (T : Tables) : Option (Nat × List Nat) :=
  match solve A T with
  | .inl p => some p.val
  | .inr _ => none
#eval run [1] [[1,2],[2,3],[3]]
#eval run [1] [[1,2],[2,3],[1,3]]
end LECC.Arc
namespace LECC.Arc
def closed (a : Nat) (T : Tables) (w : List Nat) :=
  valid a T w ∧ w.getLastD a ≠ a

theorem closeSpec (a b : Nat) (T : Tables) (w : List Nat) :
    valid b (T ++ [[a]]) (w ++ [a]) ↔ valid b T w ∧ w.getLastD b ≠ a := by
  induction T generalizing b w with
  | nil =>
    cases w with
    | nil => simp [valid, List.getLastD, ne_comm]
    | cons c w =>
      cases w <;> simp [valid]
  | cons S T ih =>
    cases w with
    | nil => cases T <;> simp [valid]
    | cons c w =>
      simp only [List.cons_append,valid,ih]
      have h : (c::w).getLastD b = w.getLastD c := by
        cases w <;> rfl
      rw [h]
      simp [and_assoc]

theorem splitLast (a b : Nat) (T : Tables) (w : List Nat)
    (h : valid b (T ++ [[a]]) w) : ∃ u, w = u ++ [a] := by
  induction T generalizing b w with
  | nil =>
    cases w with
    | nil => simp [valid] at h
    | cons c w =>
      cases w <;> simp [valid] at h
      exact ⟨[], by simp [h.1]⟩
  | cons S T ih =>
    cases w with
    | nil => simp [valid] at h
    | cons c w =>
      simp only [List.cons_append,valid] at h
      obtain ⟨u,rfl⟩ := ih c w h.2.2
      exact ⟨c::u,rfl⟩
#print axioms closeSpec
#print axioms splitLast
end LECC.Arc
namespace LECC.Arc
def possible (a : Nat) (T : Tables) := reach [a] (T ++ [[a]]) != []

theorem possible_iff (a : Nat) (T : Tables) :
    possible a T = true ↔ ∃ w, closed a T w := by
  simp only [possible, bne_iff_ne]
  constructor
  · intro h
    have he : ∃ z, z ∈ reach [a] (T ++ [[a]]) := by
      cases e : reach [a] (T ++ [[a]]) with
      | nil => exact False.elim (h e)
      | cons x xs => exact ⟨x,by simp⟩
    obtain ⟨b,hb,w,hw⟩ := (exactPath _ _).mp he
    simp only [List.mem_singleton] at hb
    subst b
    obtain ⟨u,rfl⟩ := splitLast a a T w hw
    exact ⟨u,(closeSpec a a T u).mp hw⟩
  · rintro ⟨w,hw⟩ h
    have he := (exactPath (T ++ [[a]]) [a]).mpr
      ⟨a,by simp,w ++ [a],(closeSpec a a T w).mpr hw⟩
    simp [h] at he

theorem cycleExact (A : List Nat) (T : Tables) :
    A.any (fun a => possible a T) = true ↔ ∃ a ∈ A, ∃ w, closed a T w := by
  simp [possible_iff]
#print axioms cycleExact
#eval [0,1].any (fun a => possible a [[0,1],[0,1]])
#eval [0,1].any (fun a => possible a [[0,1],[0,1],[0,1]])
end LECC.Arc
namespace LECC.Arc
def cycleBuild (A : List Nat) (T : Tables)
    (h : A.any (fun a => possible a T) = true) :
    {p : Nat × List Nat // p.1 ∈ A ∧ closed p.1 T p.2} :=
  let B := A.filter (fun a => possible a T)
  have hb : ∃ b, b ∈ B := by
    simpa [B] using h
  let a := pick B hb
  have ha := List.mem_filter.mp a.property
  have he : ∃ z, z ∈ reach [a.val] (T ++ [[a.val]]) := by
    have hn := ha.2
    simp only [possible,bne_iff_ne] at hn
    cases e : reach [a.val] (T ++ [[a.val]]) with
    | nil => exact False.elim (hn e)
    | cons x xs => exact ⟨x,by simp⟩
  let p := build [a.val] (T ++ [[a.val]]) he
  ⟨(a.val,p.val.2.dropLast),ha.1,by
    have hp := p.property.2
    rw [List.mem_singleton.mp p.property.1] at hp
    obtain ⟨u,hu⟩ := splitLast _ _ _ _ hp
    rw [hu] at hp
    change closed a.val T p.val.2.dropLast
    have hd : ∀ l : List Nat, (l ++ [a.val]).dropLast = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => exact congrArg (List.cons x) ih
    rw [hu,hd]
    exact (closeSpec _ _ _ _).mp hp⟩
#print axioms cycleBuild
#eval (cycleBuild [0,1] [[0,1],[0,1],[0,1]] (by decide)).val
end LECC.Arc

namespace LECC.Arc
def Wide (S : List Nat) : Prop := ∀ a : Nat, ∃ b ∈ S, b ≠ a

theorem stepWide {A : List Nat} (ha : Wide A) (B : List Nat) :
    ∀ b ∈ B, b ∈ step A B := by
  intro b hb
  exact (memStep A B b).mpr ⟨hb, ha b⟩

theorem reachWide (T : Tables) (A : List Nat) (ha : Wide A)
    (ht : ∀ S ∈ T, Wide S) : Wide (reach A T) := by
  induction T generalizing A with
  | nil => exact ha
  | cons B T ih =>
    apply ih (step A B)
    · intro a
      obtain ⟨b,hb,h⟩ := ht B (by simp) a
      exact ⟨b,stepWide ha B b hb,h⟩
    · exact fun S hs => ht S (List.mem_cons_of_mem _ hs)

theorem continueWide (T : Tables) (A : List Nat) (ha : ∃ a, a ∈ A)
    (ht : ∀ S ∈ T, Wide S) : ∃ b, b ∈ reach A T := by
  induction T generalizing A with
  | nil => exact ha
  | cons B T ih =>
    obtain ⟨a,h⟩ := ha
    obtain ⟨b,hb,hn⟩ := ht B (by simp) a
    exact ih (step A B) ⟨b,(memStep A B b).mpr ⟨hb,a,h,Ne.symm hn⟩⟩
      (fun S hs => ht S (List.mem_cons_of_mem _ hs))

theorem reachCat (T U : Tables) (A : List Nat) :
    reach A (T ++ U) = reach (reach A T) U := by
  induction T generalizing A with
  | nil => rfl
  | cons B T ih => exact ih (step A B)

def oneThin (A B : List Nat) (T U : Tables) (ha : Wide A)
    (ht : ∀ S ∈ T, Wide S) (hb : ∃ b, b ∈ B) (hu : ∀ S ∈ U, Wide S) :
    {p : Nat × List Nat // p.1 ∈ A ∧ valid p.1 (T ++ B::U) p.2} :=
  build A (T ++ B::U) (by
    rw [reachCat,reach]
    obtain ⟨b,h⟩ := hb
    exact continueWide U _ ⟨b,stepWide (reachWide T A ha ht) B b h⟩ hu)
#print axioms oneThin
#print axioms continueWide
end LECC.Arc
namespace LECC.Arc
def Spare (B : List Nat) := ∀ a b : Nat, ∃ c ∈ B, c ≠ a ∧ c ≠ b

def cycleSpare (A B : List Nat) (T U : Tables) (ha : ∃ a, a ∈ A)
    (ht : ∀ S ∈ T, Wide S) (hb : Spare B) (hu : ∀ S ∈ U, Wide S) :
    {p : Nat × List Nat // p.1 ∈ A ∧ closed p.1 (T ++ B::U) p.2} :=
  cycleBuild A (T ++ B::U) (by
    obtain ⟨a,ha'⟩ := ha
    apply List.any_eq_true.mpr
    refine ⟨a,ha',?_⟩
    simp only [possible,bne_iff_ne]
    rw [reachCat,reachCat,reach]
    obtain ⟨b,hb'⟩ := continueWide T [a] ⟨a,by simp⟩ ht
    have hw : Wide (step (reach [a] T) B) := by
      intro x
      obtain ⟨c,hc,hcb,hcx⟩ := hb b x
      exact ⟨c,(memStep _ _ _).mpr ⟨hc,b,hb',Ne.symm hcb⟩,hcx⟩
    have h := stepWide (reachWide U _ hw hu) [a] a (by simp)
    intro he
    simp only [reach] at he
    simp [he] at h)
#print axioms cycleSpare
end LECC.Arc
namespace LECC.Arc
theorem spread {A S : List Nat} {a : Nat} (ha : a ∈ A)
    (hs : Wide S) (hn : a ∉ S) : Wide (step A S) := by
  intro x
  obtain ⟨b,hb,h⟩ := hs x
  exact ⟨b,(memStep _ _ _).mpr ⟨hb,a,ha,fun e => hn (e.symm ▸ hb)⟩,h⟩

theorem pairReach (T : Tables) (A B : List Nat) (a b : Nat)
    (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) (ht : ∀ S ∈ T, Wide S) :
    Wide (reach A T) ∨ Wide (reach B T) ∨
    (if T.length % 2 = 0 then a ∈ reach A T ∧ b ∈ reach B T
     else b ∈ reach A T ∧ a ∈ reach B T) := by
  induction T generalizing A B a b with
  | nil => exact Or.inr (Or.inr (by simp [reach,ha,hb]))
  | cons S T ih =>
    have hs := ht S (by simp)
    have hu : ∀ U ∈ T, Wide U := fun U h => ht U (by simp [h])
    by_cases h : a ∈ S
    · by_cases g : b ∈ S
      · have r := ih (step A S) (step B S) b a
          ((memStep _ _ _).mpr ⟨g,a,ha,hne⟩)
          ((memStep _ _ _).mpr ⟨h,b,hb,Ne.symm hne⟩) (Ne.symm hne) hu
        simp only [reach,List.length_cons]
        rcases r with r|r|r
        · exact .inl r
        · exact .inr (.inl r)
        · right; right
          split <;> split at r <;> first | assumption | omega
      · exact .inr (.inl (reachWide T _ (spread hb hs g) hu))
    · exact .inl (reachWide T _ (spread ha hs h) hu)
#print axioms pairReach
end LECC.Arc
namespace LECC.Arc
theorem canClose (a : Nat) (T : Tables) (h : ∃ b ∈ reach [a] T, b ≠ a) :
    possible a T = true := by
  simp only [possible,bne_iff_ne,reachCat,reach]
  have hm := (memStep (reach [a] T) [a] a).mpr ⟨by simp,h⟩
  intro he
  simp [he] at hm

def evenBuild (A : List Nat) (T : Tables) (ha : Wide A)
    (ht : ∀ S ∈ T, Wide S) (he : T.length % 2 = 1) :
    {p : Nat × List Nat // p.1 ∈ A ∧ closed p.1 T p.2} :=
  cycleBuild A T (by
    obtain ⟨a,h,_⟩ := ha 0
    obtain ⟨b,g,n⟩ := ha a
    apply List.any_eq_true.mpr
    have r := pairReach T [a] [b] a b (by simp) (by simp) (Ne.symm n) ht
    simp only [he,show ¬(1:Nat) = 0 by decide,ite_false] at r
    rcases r with r|r|r
    · exact ⟨a,h,canClose a T (r a)⟩
    · exact ⟨b,g,canClose b T (r b)⟩
    · exact ⟨a,h,canClose a T ⟨b,r.1,n⟩⟩)
#print axioms evenBuild
end LECC.Arc

```

### DIRECT_TWIN_JOIN.lean

```lean
import GeneralListEdgeColoringSpec

/-!
2027-01-01. Searched both spellings of list edge coloring and precoloring
extension on arXiv (1709.04027, 1711.01066, 2603.23139), Palomar revision
4901, GitHub, Goldbach OneHoleTransfer and Galvin local lists. No verified
general solution located. This is a direct gluing equivalence.
Online: all lists and chosen prefix colors are known before forming residues.
Kernel: no orientation assumption.
DP: equal-name deletion would require the actual correspondence instead.

Edges are indexed by E. No injectivity assumption on endpoints is made.
-/
namespace LECC.TwinJoin
open General
open scoped Classical

variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
    (c : E → ℕ)

def PrefixOK : Prop :=
  (∀ e, P e → c e ∈ L e) ∧
  ∀ e f, P e → P f → Adj g e f → c e ≠ c f

noncomputable def residual (e : E) : Finset ℕ :=
  (L e).filter fun a => ∀ f, P f → Adj g e f → a ≠ c f

def tailEnds (e : {e // ¬ P e}) : Sym2 V := g e.val

theorem tailAdj (e f : {e // ¬ P e}) :
    Adj (tailEnds g P) e f ↔ Adj g e.val f.val :=
  ⟨fun h => ⟨fun eq => h.1 (Subtype.ext eq),h.2⟩,
   fun h => ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩⟩

def TailOK (d : {e // ¬ P e} → ℕ) : Prop :=
  Proper (tailEnds g P) d ∧ ∀ e, d e ∈ residual g L P c e.val

noncomputable def join (d : {e // ¬ P e} → ℕ) (e : E) : ℕ :=
  if h : P e then c e else d ⟨e,h⟩

theorem glue (d : {e // ¬ P e} → ℕ) (hp : PrefixOK g L P c)
    (hd : TailOK g L P c d) :
    Proper g (join P c d) ∧ (∀ e, join P c d e ∈ L e) ∧
    ∀ e, P e → join P c d e = c e := by
  have cross (e f) (he : ¬ P e) (hf : P f) (a : Adj g e f) :
      d ⟨e,he⟩ ≠ c f :=
    (Finset.mem_filter.mp (hd.2 ⟨e,he⟩)).2 f hf a
  refine ⟨?_,?_,fun e h => dite_eq_left h⟩
  · intro e f a
    unfold join
    by_cases he : P e
    · rw [dite_eq_left he]
      by_cases hf : P f
      · rw [dite_eq_left hf]
        exact hp.2 e f he hf a
      rw [dite_eq_right hf]
      obtain ⟨v,ve,vf⟩ := a.2
      exact (cross f e hf he ⟨a.1.symm,v,vf,ve⟩).symm
    rw [dite_eq_right he]
    by_cases hf : P f
    · rw [dite_eq_left hf]
      exact cross e f he hf a
    rw [dite_eq_right hf]
    exact hd.1 _ _ ((tailAdj g P _ _).mpr a)
  intro e
  unfold join
  split
  next he => exact hp.1 e he
  next he => exact (Finset.mem_filter.mp (hd.2 ⟨e,he⟩)).1

theorem exactExtension :
    (∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, P e → w e = c e) ↔
      PrefixOK g L P c ∧ ∃ d, TailOK g L P c d := by
  constructor
  · rintro ⟨w,hw,fit,agree⟩
    refine ⟨⟨?_,?_⟩,fun e => w e.val,?_,?_⟩
    · intro e he
      rw [← agree e he]
      exact fit e
    · intro e f he hf a
      rw [← agree e he,← agree f hf]
      exact hw e f a
    · exact fun e f a => hw _ _ ((tailAdj g P e f).mp a)
    intro e
    apply Finset.mem_filter.mpr
    refine ⟨fit _,?_⟩
    intro f hf a
    rw [← agree f hf]
    exact hw _ _ a
  rintro ⟨hp,d,hd⟩
  exact ⟨_,glue g L P c d hp hd⟩

theorem complete (hp : PrefixOK g L P c) (ht : ∃ d, TailOK g L P c d) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨w,pr,fit,_⟩ := (exactExtension g L P c).mpr ⟨hp,ht⟩
  exact ⟨w,pr,fit⟩

#print axioms glue
#print axioms exactExtension
#print axioms complete
end LECC.TwinJoin
```

### DIRECT_TWIN_ARC.lean

```lean
import DIRECT_TWIN_JOIN
import LECC_DIRECT_ARC

/-!
Offline tables, no kernel orientation, equality conflicts only.
Search 2027-01-01: arXiv both spellings, paths and cycles, Palomar 4901,
GitHub, Goldbach OneHoleTransfer and Galvin local lists. No verified general
proof located. A layout and sequence certificates are explicit hypotheses.
-/
namespace LECC.TwinArc
open General Arc TwinJoin
open scoped Classical

def atN {α : Type} (a : α) : List α → ℕ → α
  | _, 0 => a
  | [], _+1 => a
  | b::w, i+1 => atN b w i

theorem trace (T : Tables) (a : ℕ) (w : List ℕ) (h : valid a T w)
    (A : List ℕ) (ha : a ∈ A) :
    (∀ i ≤ T.length, atN a w i ∈ atN A T i) ∧
    (∀ i < T.length, atN a w i ≠ atN a w (i+1)) ∧
    atN a w T.length = w.getLastD a := by
  induction T generalizing a A w with
  | nil =>
    cases w with
    | nil => simp [atN,List.getLastD,ha]
    | cons => simp [valid] at h
  | cons S T ih =>
    cases w with
    | nil => simp [valid] at h
    | cons b w =>
      simp only [valid] at h
      obtain ⟨fit,ne,last⟩ := ih b w h.2.2 S h.1
      refine ⟨?_,?_,?_⟩
      · rintro (_|i) le
        · exact ha
        exact fit i (Nat.le_of_succ_le_succ le)
      · rintro (_|i) le
        · simpa only [atN] using h.2.1.symm
        exact ne i (Nat.lt_of_succ_lt_succ le)
      simpa only [List.length_cons,atN,List.getLastD_cons] using last

structure Block where
  A : List ℕ
  T : Tables
  ring : Prop

def Cert (B : Block) := ∃ a ∈ B.A, ∃ w, valid a B.T w ∧
  (B.ring → w.getLastD a ≠ a)

def Pass (B : Block) := if B.ring then B.A.any (fun a => possible a B.T) = true
  else ∃ z, z ∈ reach B.A B.T

theorem cert (B : Block) (h : Pass B) : Cert B := by
  unfold Pass at h
  split at h
  · obtain ⟨a,m,w,v,ne⟩ := (cycleExact _ _).mp h
    exact ⟨a,m,w,v,fun _ => ne⟩
  next no =>
    obtain ⟨a,m,w,v⟩ := (exactPath _ _).mp h
    exact ⟨a,m,w,v,fun r => (no r).elim⟩

def Next (B : Block) (i j : ℕ) := j = i+1 ∨ (B.ring ∧ i = B.T.length ∧ j = 0)

theorem read (B : Block) (h : Cert B) :
    ∃ f : ℕ → ℕ, (∀ i ≤ B.T.length, f i ∈ atN B.A B.T i) ∧
      ∀ i j, j ≤ B.T.length → Next B i j → f i ≠ f j := by
  obtain ⟨a,m,w,v,endp⟩ := h
  obtain ⟨fit,ne,last⟩ := trace _ _ _ v _ m
  refine ⟨_,fit,?_⟩
  intro i j le adj
  rcases adj with rfl|⟨r,rfl,rfl⟩
  · exact ne i le
  rw [last,atN]
  exact endp r

variable {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {P : E → Prop}
    {c : E → ℕ} {B : I → Block}

structure Layout (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
    (c : E → ℕ) (B : I → Block) where
  part : {e // ¬ P e} → I
  pos : {e // ¬ P e} → ℕ
  bound : ∀ e, pos e ≤ (B (part e)).T.length
  lists : ∀ e a, a ∈ atN (B (part e)).A (B (part e)).T (pos e) →
    a ∈ residual g L P c e.val
  order : ∀ e f, Adj g e.val f.val → part e = part f ∧
    (Next (B (part e)) (pos e) (pos f) ∨ Next (B (part e)) (pos f) (pos e))

theorem tail (l : Layout g L P c B) (h : ∀ i, Cert (B i)) :
    ∃ d, TailOK g L P c d := by
  choose F fit ne using fun i => read _ (h i)
  refine ⟨fun e => F (l.part e) (l.pos e),?_,fun e => l.lists e _ (fit _ _ (l.bound e))⟩
  intro e f a
  obtain ⟨eq,adj⟩ := l.order e f ((tailAdj g P e f).mp a)
  have bf := l.bound f
  change F (l.part e) (l.pos e) ≠ F (l.part f) (l.pos f)
  rw [← eq] at bf ⊢
  rcases adj with left|right
  · exact ne _ _ _ bf left
  exact (ne _ _ _ (l.bound e) right).symm

theorem finish (l : Layout g L P c B) (hp : PrefixOK g L P c)
    (h : ∀ i, Pass (B i)) : ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  complete g L P c hp (tail l fun i => cert _ (h i))

#print axioms trace
#print axioms tail
#print axioms finish
end LECC.TwinArc
```

### DIRECT_TWIN_LAYOUT.lean

```lean
import DIRECT_TWIN_ARC
/-!
2027-01-01. arXiv list edge coloring/colouring, union of two matchings,
alternating paths, Palomar 4907, GitHub and Goldbach OneHoleTransfer checked.
Offline known lists. Longest paths require no kernel. DP needs different tests.
-/
noncomputable section
namespace LECC.TwinLayout
open Finset General TwinArc TwinJoin
open scoped Classical
variable {X V : Type} {g : X → Sym2 V} {S : Finset X} {p : ℕ → X} {n : ℕ}

def Thin (g : X → Sym2 V) :=
  ∀ e a b c, Adj g e a → Adj g e b → Adj g e c → a ≠ b → c = a ∨ c = b

theorem flip {e f : X} (a : Adj g e f) : Adj g f e := by
  obtain ⟨v,h,k⟩ := a.2
  exact ⟨a.1.symm,v,k,h⟩

theorem two (d : X → Bool) (h : ∀ a b, Adj g a b → d a ≠ d b) : Thin g := by
  intro e a b c ha hb hc ab
  obtain ⟨u,eu,au⟩ := ha.2
  obtain ⟨v,ev,bv⟩ := hb.2
  obtain ⟨w,ew,cw⟩ := hc.2
  have same (r s : X) (x : V) (rx : x ∈ g r) (sx : x ∈ g s)
      (ar : Adj g e r) (as' : Adj g e s) : r = s := by
    by_contra ne
    have t := h r s ⟨ne,x,rx,sx⟩
    have l := h _ _ ar
    have m := h _ _ as'
    cases he : d e <;> cases hr : d r <;> cases hs : d s <;> simp_all
  have uv : u ≠ v := by rintro rfl; exact ab (same a b _ au bv ha hb)
  obtain ⟨y,eq⟩ := Sym2.mem_iff_exists.mp eu
  rw [eq,Sym2.mem_iff] at ev ew
  rcases ew with rfl|rfl
  · exact .inl (same _ _ _ cw au hc ha)
  have vy := ev.resolve_left uv.symm
  subst v
  exact .inr (same _ _ _ cw bv hc hb)

structure Path (g : X → Sym2 V) (S : Finset X) (p : ℕ → X) (n : ℕ) : Prop where
  mem : ∀ i ≤ n, p i ∈ S
  inj : ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j
  step : ∀ i < n, Adj g (p i) (p (i+1))

def nodes (p : ℕ → X) (n : ℕ) := (range (n+1)).image p

theorem inNodes {x : X} : x ∈ nodes p n ↔ ∃ i ≤ n, p i = x := by
  simp only [nodes,mem_image,mem_range,Nat.lt_succ_iff]

theorem Path.length (h : Path g S p n) : n < S.card := by
  have sub : nodes p n ⊆ S := by
    intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    exact h.mem i (Nat.le_of_lt_succ (mem_range.mp mi))
  have le := card_le_card sub
  unfold nodes at le
  rw [card_image_of_injOn (fun i mi j mj => h.inj i (Nat.le_of_lt_succ (mem_range.mp mi))
    j (Nat.le_of_lt_succ (mem_range.mp mj))),card_range] at le
  exact le

theorem longest (g : X → Sym2 V) (non : S.Nonempty) :
    ∃ p n, Path g S p n ∧ ∀ q m, Path g S q m → m ≤ n := by
  let A := (range S.card).filter fun n => ∃ p, Path g S p n
  obtain ⟨x,hx⟩ := non
  have zero : 0 ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (card_pos.mpr ⟨x,hx⟩),fun _ => x,?_,?_,?_⟩
    · exact fun _ _ => hx
    · intros; omega
    · intros; omega
  obtain ⟨n,m,best⟩ := exists_max_image A id ⟨0,zero⟩
  obtain ⟨p,h⟩ := (mem_filter.mp m).2
  exact ⟨p,n,h,fun q r l => best r (mem_filter.mpr ⟨mem_range.mpr l.length,q,l⟩)⟩

theorem Path.back (h : Path g S p n) : Path g S (fun i => p (n-i)) n := by
  refine ⟨fun _ _ => h.mem _ (by omega),?_,?_⟩
  · intro i hi j hj e
    have := h.inj _ (by omega : n-i ≤ n) _ (by omega : n-j ≤ n) e
    omega
  intro i hi
  have a := flip (h.step (n-(i+1)) (by omega))
  rw [show n-(i+1)+1=n-i by omega] at a
  exact a

theorem start (h : Path g S p n) (best : ∀ q m, Path g S q m → m ≤ n)
    (x : X) (mx : x ∈ S) (a : Adj g (p 0) x) : ∃ i ≤ n, p i = x := by
  by_contra! no
  let q : ℕ → X := fun i => if i = 0 then x else p (i-1)
  suffices Path g S q (n+1) by have := best _ _ this; omega
  constructor
  · rintro (_|i) le
    · exact mx
    exact h.mem i (by omega)
  · rintro (_|i) hi (_|j) hj e
    · rfl
    · exact (no j (by omega) e.symm).elim
    · exact (no i (by omega) e).elim
    exact congrArg Nat.succ (h.inj i (by omega) j (by omega) e)
  rintro (_|i) le
  · exact flip a
  exact h.step i (by omega)


theorem inside (h : Path g S p n) (thin : Thin g) {i : ℕ} (pos : 0 < i)
    (lt : i < n) (x : X) (a : Adj g (p i) x) :
    x = p (i-1) ∨ x = p (i+1) := by
  have left := flip (h.step (i-1) (by omega))
  rw [Nat.sub_add_cancel pos] at left
  exact thin _ _ _ _ left (h.step i lt) a fun eq => by
    have := h.inj _ (by omega : i-1 ≤ n) _ lt eq
    omega

theorem closedSet (h : Path g S p n) (thin : Thin g)
    (best : ∀ q m, Path g S q m → m ≤ n)
    {x y : X} (mx : x ∈ nodes p n) (my : y ∈ S) (a : Adj g x y) :
    y ∈ nodes p n := by
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
  have le := Nat.le_of_lt_succ (mem_range.mp mi)
  apply mem_image.mpr
  by_cases zero : i = 0
  · subst i
    obtain ⟨j,hj,e⟩ := start h best y my a
    exact ⟨j,mem_range.mpr (by omega),e⟩
  by_cases last : i = n
  · subst i
    obtain ⟨j,hj,e⟩ := start h.back best y my a
    exact ⟨n-j,mem_range.mpr (by omega),e⟩
  rcases inside h thin (by omega : 0 < i) (by omega) y a with e|e
  · exact ⟨i-1,mem_range.mpr (by omega),e.symm⟩
  exact ⟨i+1,mem_range.mpr (by omega),e.symm⟩

theorem chord (h : Path g S p n) (thin : Thin g) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (lt : i < j) (a : Adj g (p i) (p j)) :
    j = i+1 ∨ (i = 0 ∧ j = n) := by
  have mid (u v) (hu : u ≤ n) (hv : v ≤ n) (pos : 0 < u) (lt' : u < n)
      (adj : Adj g (p u) (p v)) : v = u-1 ∨ v = u+1 := by
    rcases inside h thin pos lt' _ adj with e|e
    · exact Or.inl (h.inj _ hv _ (by omega) e)
    exact Or.inr (h.inj _ hv _ (by omega) e)
  by_cases pos : 0 < i
  · have := mid i j hi hj pos (by omega) a
    omega
  by_cases lt' : j < n
  · have := mid j i hj hi (by omega) lt' (flip a)
    omega
  omega

def Segment (g : X → Sym2 V) (S : Finset X) (p : ℕ → X) (n : ℕ) :=
  Path g S p n ∧ ∀ x ∈ nodes p n, ∀ y, Adj g x y → y ∈ nodes p n

theorem cover (thin : Thin g) (S : Finset X)
    (cl : ∀ x ∈ S, ∀ y, Adj g x y → y ∈ S) :
    ∃ F : Finset (ℕ × (ℕ → X)), (∀ r ∈ F, Segment g S r.2 r.1) ∧
      (∀ x ∈ S, ∃ r ∈ F, x ∈ nodes r.2 r.1) ∧
      ∀ r ∈ F, ∀ t ∈ F, ∀ x ∈ nodes r.2 r.1, x ∈ nodes t.2 t.1 → r = t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|non
    · exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨p,n,h,best⟩ := longest g non
    have sub : nodes p n ⊆ S := by
      intro x m
      obtain ⟨i,mi,rfl⟩ := mem_image.mp m
      exact h.mem _ (Nat.le_of_lt_succ (mem_range.mp mi))
    have sg : Segment g S p n :=
      ⟨h,fun x mx y a => closedSet h thin best mx (cl x (sub mx) y a) a⟩
    have lt : S \ nodes p n ⊂ S := by
      refine ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (h.mem 0 (Nat.zero_le n)))).2 ?_⟩
      exact mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    have next (x) (mx : x ∈ S \ nodes p n) (y) (a : Adj g x y) : y ∈ S \ nodes p n :=
      mem_sdiff.mpr ⟨cl x (mem_sdiff.mp mx).1 y a,
        fun m => (mem_sdiff.mp mx).2 (sg.2 _ m _ (flip a))⟩
    obtain ⟨F,segs,all,uniq⟩ := ih _ lt next
    have out (r) (mr : r ∈ F) (x) (mx : x ∈ nodes r.2 r.1) : x ∉ nodes p n := by
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
      exact (mem_sdiff.mp ((segs r mr).1.mem i (Nat.le_of_lt_succ (mem_range.mp mi)))).2
    refine ⟨insert (n,p) F,?_,?_,?_⟩
    · intro r mr
      rcases mem_insert.mp mr with rfl|m
      · exact sg
      obtain ⟨l,c⟩ := segs _ m
      exact ⟨⟨fun i mi => (mem_sdiff.mp (l.mem i mi)).1,l.inj,l.step⟩,c⟩
    · intro x m
      by_cases hit : x ∈ nodes p n
      · exact ⟨_,mem_insert_self _ _,hit⟩
      obtain ⟨r,mr,u⟩ := all x (mem_sdiff.mpr ⟨m,hit⟩)
      exact ⟨_,mem_insert_of_mem mr,u⟩
    intro r mr t mt x xr xt
    rcases mem_insert.mp mr with rfl|a <;> rcases mem_insert.mp mt with rfl|b
    · rfl
    · exact (out _ b _ xt xr).elim
    · exact (out _ a _ xr xt).elim
    exact uniq _ a _ b _ xr xt

#print axioms cover


def seq (A : ℕ → List ℕ) : ℕ → Arc.Tables
  | 0 => []
  | n+1 => A 1 :: seq (fun i => A (i+1)) n

@[simp] theorem seq_len (A : ℕ → List ℕ) (n : ℕ) : (seq A n).length = n := by
  induction n generalizing A <;> simp_all [seq]

theorem seq_at (A : ℕ → List ℕ) (n i : ℕ) (le : i ≤ n) :
    atN (A 0) (seq A n) i = A i := by
  induction n generalizing A i with
  | zero => have : i = 0 := by omega
            simp [this,atN]
  | succ n ih =>
    cases i with
    | zero => simp [atN]
    | succ i => exact ih (fun j => A (j+1)) i (by omega)

def block (g : X → Sym2 V) (D : X → Finset ℕ) (p : ℕ → X) (n : ℕ) : Block :=
  ⟨(D (p 0)).toList, seq (fun i => (D (p i)).toList) n, 1 < n ∧ Adj g (p 0) (p n)⟩

theorem sides (thin : Thin g) (h : Path g S p n) (D : X → Finset ℕ)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (adj : Adj g (p i) (p j)) :
    Next (block g D p n) i j ∨ Next (block g D p n) j i := by
  have ne : i ≠ j := fun eq => adj.1 (congrArg p eq)
  unfold Next block
  simp only [seq_len]
  rcases lt_or_gt_of_ne ne with l|l
  · rcases chord h thin hi hj l adj with eq|⟨rfl,rfl⟩
    · exact .inl (.inl eq)
    by_cases big : 1 < j
    · exact .inr (.inr ⟨⟨big,adj⟩,rfl,rfl⟩)
    exact .inl (.inl (by omega))
  rcases chord h thin hj hi l (flip adj) with eq|⟨rfl,rfl⟩
  · exact .inr (.inl eq)
  by_cases big : 1 < i
  · exact .inl (.inr ⟨⟨big,flip adj⟩,rfl,rfl⟩)
  exact .inr (.inl (by omega))

theorem parity (d : X → Bool) (h : ∀ a b, Adj g a b → d a ≠ d b)
    (r : Path g S p n) (a : Adj g (p 0) (p n)) : (n+1)%2 = 0 := by
  have alt (i) (le : i ≤ n) : d (p i) = if i%2 = 0 then d (p 0) else !(d (p 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ne := h _ _ (r.step i le)
      rw [ih (by omega)] at ne
      by_cases even : i%2 = 0
      · rw [ite_eq_left even] at ne
        rw [ite_eq_right (by omega)]
        exact (Bool.eq_not_of_ne ne.symm)
      rw [ite_eq_right even] at ne
      rw [ite_eq_left (by omega)]
      cases h₁ : d (p 0) <;> cases h₂ : d (p (i+1)) <;> simp_all
  have ne := h _ _ a
  rw [alt n le_rfl] at ne
  split at ne <;> first | contradiction | omega

variable {E : Type} (ends : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop) (c : E → ℕ)
abbrev Rest (P : E → Prop) := {e // ¬ P e}
def D (e : Rest P) := residual ends L P c e.val

theorem fromTwoTables [Fintype E] (d : Rest P → Bool)
    (color : ∀ a b : Rest P, Adj ends a.val b.val → d a ≠ d b) :
    ∃ (I : Type) (_ : Fintype I) (B : I → Block),
      Nonempty (Layout ends L P c B) ∧
      (∀ i, (B i).ring → ((B i).T.length+1)%2 = 0) ∧
      (∀ i, ∃ x, (B i).A = (D ends L P c x).toList) ∧
      (∀ i, ∀ S ∈ (B i).T, ∃ x, S = (D ends L P c x).toList) := by
  let G := tailEnds ends P
  have ok (a b) (adj : Adj G a b) : d a ≠ d b := color _ _ ((tailAdj ends P a b).mp adj)
  have thin := two d ok
  obtain ⟨F,segs,all,uniq⟩ := cover thin univ (fun _ _ _ _ => mem_univ _)
  let B (i : F) := block G (D ends L P c) i.val.2 i.val.1
  have get (x : Rest P) : ∃ i : F, ∃ j ≤ i.val.1, i.val.2 j = x := by
    obtain ⟨r,mr,u⟩ := all x (mem_univ _)
    obtain ⟨j,mj,e⟩ := inNodes.mp u
    exact ⟨⟨r,mr⟩,j,mj,e⟩
  choose part pos le eq using get
  refine ⟨↥F,inferInstance,B,⟨⟨part,pos,?_,?_,?_⟩⟩,?_⟩
  · intro x
    simpa only [B,block,seq_len] using le x
  · intro x a hit
    change a ∈ atN _ (seq _ _) _ at hit
    have same := seq_at (fun i => (D ends L P c ((part x).val.2 i)).toList)
      _ _ (le x)
    rw [eq x] at same
    exact Finset.mem_toList.mp (same ▸ hit : a ∈ (D ends L P c x).toList)
  · intro x y adj
    have a := (tailAdj ends P x y).mpr adj
    have mem (z) : z ∈ nodes (part z).val.2 (part z).val.1 :=
      inNodes.mpr ⟨pos z,le z,eq z⟩
    have same : part x = part y := Subtype.ext (uniq _ (part x).property _ (part y).property
      _ ((segs _ (part x).property).2 _ (mem x) _ a) (mem y))
    refine ⟨same,?_⟩
    have ly := le y
    have ey := eq y
    rw [← same] at ly ey
    apply sides thin (segs _ (part x).property).1 _ (le x) ly
    rw [eq x,ey]
    exact a
  refine ⟨?_,?_,?_⟩
  · intro i ring
    simp only [B,block,seq_len]
    exact parity d ok (segs _ i.property).1 ring.2


  · exact fun i => ⟨i.val.2 0,rfl⟩
  · have aux (n : ℕ) (p : ℕ → Rest P) :
        ∀ S ∈ seq (fun j => (D ends L P c (p j)).toList) n,
          ∃ x, S = (D ends L P c x).toList := by
      induction n generalizing p with
      | zero => simp [seq]
      | succ n ih =>
        intro S h
        rw [seq,List.mem_cons] at h
        rcases h with h|h
        · exact ⟨p 1,h⟩
        · exact ih (fun j => p (j+1)) S h
    exact fun i => aux i.val.1 i.val.2

theorem fromTwo [Fintype E] (d : Rest P → Bool)
    (color : ∀ a b : Rest P, Adj ends a.val b.val → d a ≠ d b) :
    ∃ (I : Type) (_ : Fintype I) (B : I → Block),
      Nonempty (Layout ends L P c B) ∧
      ∀ i, (B i).ring → ((B i).T.length+1)%2 = 0 := by
  obtain ⟨I,fi,B,l,h,_⟩ := fromTwoTables ends L P c d color
  exact ⟨I,fi,B,l,h⟩

#print axioms fromTwoTables
#print axioms fromTwo

end LECC.TwinLayout
end
```

### DIRECT_FINISH_TWO.lean

```lean
import DIRECT_TWIN_LAYOUT
namespace LECC.TwinLayout
open General TwinArc TwinJoin Arc
theorem finishTwoKeep {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ) (hp : PrefixOK g L P c)
    (d : Rest P → Bool) (color : ∀ a b : Rest P, Adj g a.val b.val → d a ≠ d b)
    (size : ∀ x : Rest P, 2 ≤ (D g L P c x).card) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, P e → w e = c e := by
  obtain ⟨I,_,B,⟨l⟩,parity,first,others⟩ := fromTwoTables g L P c d color
  have wide (x : Rest P) : Wide (D g L P c x).toList := by
    intro a
    have hn : ¬ D g L P c x ⊆ ({a} : Finset ℕ) := by
      intro h
      have le := Finset.card_le_card h
      rw [Finset.card_singleton] at le
      exact (by omega : ¬ 2 ≤ 1) ((size x).trans le)
    obtain ⟨b,hb,ne⟩ := Finset.not_subset.mp hn
    exact ⟨b,Finset.mem_toList.mpr hb,by simpa using ne⟩
  refine (exactExtension g L P c).mpr ⟨hp,?_⟩
  apply tail l
  intro i
  obtain ⟨x,hx⟩ := first i
  have ha : Wide (B i).A := hx.symm ▸ wide x
  have ht : ∀ S ∈ (B i).T, Wide S := by
    intro S h
    obtain ⟨y,rfl⟩ := others i S h
    exact wide y
  by_cases h : (B i).ring
  · have he := parity i h
    obtain ⟨⟨a,w⟩,m,v,n⟩ := evenBuild _ _ ha ht (by omega)
    exact ⟨a,m,w,v,fun _ => n⟩
  · obtain ⟨a,m,_⟩ := ha 0
    obtain ⟨b,u,w,v⟩ := (exactPath _ _).mp (continueWide _ _ ⟨a,m⟩ ht)
    exact ⟨b,u,w,v,fun r => (h r).elim⟩
#print axioms finishTwoKeep
theorem finishTwo {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ) (hp : PrefixOK g L P c)
    (d : Rest P → Bool) (color : ∀ a b : Rest P, Adj g a.val b.val → d a ≠ d b)
    (size : ∀ x : Rest P, 2 ≤ (D g L P c x).card) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨w,hw,fit,_⟩ := finishTwoKeep g L P c hp d color size
  exact ⟨w,hw,fit⟩
#print axioms finishTwo
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
theorem twoList {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    (d : E → Bool) (proper : ∀ e f, Adj g e f → d e ≠ d f)
    (size : ∀ e, 2 ≤ (L e).card) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  apply finishTwo g L (fun _ => False) (fun _ => 0) (by simp [PrefixOK])
    (fun x => d x.val) (fun x y => proper _ _)
  intro x
  simpa [D,residual] using size x.val
#print axioms twoList
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ)
    (P : E → Prop) (c : E → ℕ)
def Extends (w : E → ℕ) := Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, P e → w e = c e

theorem forcedStep (e : E) (a : ℕ) (un : ¬ P e)
    (only : residual g L P c e = {a}) (w : E → ℕ) :
    Extends g L P c w ↔ Extends g L (fun f => P f ∨ f = e)
      (fun f => if f = e then a else c f) w := by
  constructor
  · rintro ⟨pr,fit,agree⟩
    have mem : w e ∈ residual g L P c e := by
      refine Finset.mem_filter.mpr ⟨fit e,?_⟩
      intro f h adj
      rw [← agree f h]
      exact pr e f adj
    rw [only,Finset.mem_singleton] at mem
    refine ⟨pr,fit,?_⟩
    intro f h
    by_cases he : f = e
    · subst f
      simpa using mem
    · simpa [he] using agree f (h.resolve_right he)
  · rintro ⟨pr,fit,agree⟩
    refine ⟨pr,fit,?_⟩
    intro f h
    have he : f ≠ e := fun eq => un (eq ▸ h)
    simpa [he] using agree f (.inl h)
#print axioms forcedStep
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
variable {V E : Type} (g : E → Sym2 V) (L : E → Finset ℕ)
inductive Forced : (E → Prop) → (E → ℕ) → (E → Prop) → (E → ℕ) → Prop where
  | stop P c : Forced P c P c
  | push {P c Q b e a} (un : ¬ P e) (only : residual g L P c e = {a})
      (rest : Forced (fun f => P f ∨ f = e) (fun f => if f = e then a else c f) Q b) :
      Forced P c Q b

theorem chainEq {P c Q b} (h : Forced g L P c Q b) (w : E → ℕ) :
    Extends g L P c w ↔ Extends g L Q b w := by
  induction h with
  | stop => exact Iff.rfl
  | push un only _ ih => exact (forcedStep g L _ _ _ _ un only w).trans ih

theorem forcedFinish [Fintype E] {P c Q b} (h : Forced g L P c Q b)
    (hp : PrefixOK g L Q b) (d : Rest Q → Bool)
    (color : ∀ x y : Rest Q, Adj g x.val y.val → d x ≠ d y)
    (size : ∀ x : Rest Q, 2 ≤ (D g L Q b x).card) :
    ∃ w, Extends g L P c w := by
  obtain ⟨w,hw⟩ := finishTwoKeep g L Q b hp d color size
  exact ⟨w,(chainEq g L h w).mpr hw⟩
#print axioms chainEq
#print axioms forcedFinish
end LECC.TwinLayout
namespace LECC.TwinLayout
open General TwinJoin
open scoped Classical
theorem terminalExact {V E : Type} [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ)
    {P c Q b} (h : Forced g L P c Q b)
    (hp : PrefixOK g L Q b) (d : Rest Q → Bool)
    (color : ∀ x y : Rest Q, Adj g x.val y.val → d x ≠ d y)
    (stop : ∀ x : Rest Q, (D g L Q b x).card ≠ 1) :
    (∃ w, Extends g L P c w) ↔ ∀ x : Rest Q, (D g L Q b x).Nonempty := by
  constructor
  · rintro ⟨w,hw⟩ x
    obtain ⟨_,u,hu⟩ := (exactExtension g L Q b).mp ⟨w,(chainEq g L h w).mp hw⟩
    exact ⟨u x,hu.2 x⟩
  · intro nonempty
    apply forcedFinish g L h hp d color
    intro x
    have pos := Finset.card_pos.mpr (nonempty x)
    have ne := stop x
    omega
#print axioms terminalExact
end LECC.TwinLayout


```
