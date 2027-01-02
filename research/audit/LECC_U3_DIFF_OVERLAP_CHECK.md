# 行色任意交叠的完整二部片　构造与 Lean 验收

2027-01-01 · 参见[证明正文](LECC_U3_DIFF_OVERLAP.md)。本文件含本轮四个 Lean 模块、构造程序和核查输出。正文定理 1、2 和 §3.1 的整图归约已用 Lean 完成。正文 §3.2 的边界多项式及 §4 的其他推论仍为手证。

## 1　通过了什么

给 $K_{k-1,k}$ 每个行点一组 $U_b$，每个列点一组 $C_i$，$|U_b|=h$，$|C_i|+h=k$。每个 $U_b$ 与每个 $C_i$ 不交。各行之间可以任意交叠，各列之间也可以任意交叠。定义 $T=\bigcap_i C_i$，$E_i=C_i\setminus T$，$r=h+|T|$。

* `U3DiffOverlap.Rectangle.rectangle` 对任意 $k\ge2$ 和任意口色 $x_i$，由 $|\{x_i:x_i\notin E_i\}|\ge r$ 推得一份正常内边染色，每格用 $U_b\cup C_i$ 里的颜色，并且每列避开 $x_i$。真色名可用任意自然数，包括零。整份编号、所有匹配、格子的分配和真色的恢复都在证明内构造。
* `U3DiffOverlap.Shrink.strict_reduction` 接入[已有缩星定理](LECC_STAR_PORTS.lean)。输入允许任意外图、共用外端及实际口到列的任意单射。内表只需包含 $U_b\cup C_i$，外边表和口边表大小至少 $k$。普通 $k$ 行和严格少边假设 `LECC.Ports.Smaller` 直接给出正常整图列表解。实际口的普通色互异由证明内部得到。
* `U3DiffOverlap.Shrink.removed` 给出减少的实边数 $(k-1)k$。

**边界。** 整图输入用 `LECC.Ports.join` 明写片内边及外图。这一陈述没有形式化将任一已知含片的大图重新标为此构造的同构。没有证明一般最小坏图都含该片。没有证明 `Smaller` 对所有边数成立。因而不构成一般静态 LECC 证明。这里列出的本地编译由作者执行，未作独立审稿。

在线检查　提前读取内表和端色，按完整的未命中口色集合统一编号。  
核定向检查　`Grid.stable` 对实际二部图直接证明稳定匹配存在。  
DP 检查　编号作用于真实色名，任意逐邻接对应不保留该编号。

## 2　Lean 与手证的实现差异

1. [OVERLAP](LECC_U3_DIFF_OVERLAP.lean) 处理带禁色的二部多重图。用零代表未染色和无禁色，指定真色编码为 $1,\ldots,q-1$，其余真色编号至少为 $q$。边上普通编号不大于本轮真色编码才参与，故所有大编码的颜色都没有普通编号限制。`Grid.stages` 记下每次损失的颜色所占的位置，`Grid.not_all_charged` 排除终态仍空的边。它把手证中的剩余 Galvin 步骤并入统一归纳，还覆盖第 1.3 节的逐边异表放宽。
2. [COLUMNS](LECC_U3_DIFF_COLUMNS.lean) 不需要添加假列。将各列有 $d$ 项且各符号出现至多 $d$ 次的关联图分成 $d$ 个匹配。每次用 Hall 各找一份覆盖全部列的匹配和一份覆盖全部满度符号的匹配，沿可达集将它们合并。删去所得匹配后，所有符号出现次数都降至至多 $d-1$。归纳得到每个格子一个符号。
3. [RECTANGLE](LECC_U3_DIFF_RECTANGLE.lean) 给未命中口色的全部不同名字优先编成连续正整数，其他名字编到后面。截到 $q=r$ 便与手证的缺号相同。真符号和虚拟符号取不交和类型。即使 $q=0$，每列也能留下 $k-1$ 个合法符号。没有虚拟格时带禁色引理的边集为空。
4. [SHRINK](LECC_U3_DIFF_SHRINK.lean) 若实际口数为 $d$，使用实际门槛 $r'=\max(0,r-(k-d))$。当 $r'=0$ 时实际口子表可取全表，因为 $k-d$ 个临时口的异名已经足够。其余情形子表取原口表删去对应的 $E_i$，无需再裁成恰好 $r$ 项。证明只用一次既有 `LECC.Ports.strict`，其中只调用一次较少实边权限。

## 3　编译与复现

Lean 4.35.0，x86_64-w64-windows-gnu，提交 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。使用现有 mathlib 环境。把临时产物目录加到 `LEAN_PATH`，保留 mathlib 及其依赖的查找路径。在 `audit` 中按顺序编译下列模块，用 `lean -DwarningAsError=true -o <临时产物目录>/<模块>.olean <模块>.lean`。

1. [GeneralListEdgeColoringSpec](GeneralListEdgeColoringSpec.lean)，已有。
2. [LECC_STAR_PORTS](LECC_STAR_PORTS.lean)，已有。
3. [LECC_U3_DIFF_COLUMNS](LECC_U3_DIFF_COLUMNS.lean)。
4. [LECC_U3_DIFF_OVERLAP](LECC_U3_DIFF_OVERLAP.lean)。
5. [LECC_U3_DIFF_RECTANGLE](LECC_U3_DIFF_RECTANGLE.lean)。
6. [LECC_U3_DIFF_SHRINK](LECC_U3_DIFF_SHRINK.lean)。

四个新模块各自通过编译。27 项 `#print axioms` 输出中，`Shrink.fit_inner` 只用 `propext` 与 `Quot.sound`，其余均只出现 `propext`、`Classical.choice` 与 `Quot.sound`。下文附新模块全文和各自的公理依赖行。每个代码块的文本含末尾换行，以 UTF-8 和 LF 储存可按摘要核对。

## 4　构造检验

[Python 程序](LECC_U3_DIFF_OVERLAP.py) 仅使用标准库，以 `python -X utf8 -u LECC_U3_DIFF_OVERLAP.py` 在 Python 3.11.1 运行，保留断言。完整二部片取 $2\le k\le16$，每个 $0\le h\le k$ 取十个固定种子的样本。另对 $1\le q\le14$ 各取 48 个二部子图和满足包含条件的逐边异表。程序逐项核实同端互异、入表、避色、所有收费位置无碰撞及剩余表长条件。所用构造与 Lean 的存在证明分别实现。样本覆盖只用于检查程序，本稿没有通过有限枚举推出全称结论。

~~~text
seed 20270101
board_cells 183600
boards 1500
column_gap 2765
common_moved 1070
early_row 344621
incidence_swaps 21202
last_gap 344
overlapping_rows 1187
preferred_column 16139
preferred_row 9077
q_full 428
q_zero 19
repeat_veto 756
residual_edges 92695
row_gap 9839
selected_edges 79966
varying_instances 672
~~~

## 5　[LECC_U3_DIFF_COLUMNS.lean](LECC_U3_DIFF_COLUMNS.lean)

SHA256 

~~~text
D4FBD58BD4A7F20D6D9838E7A5CB8EA150FE82E565C7830C170B001E55824067
~~~

~~~text
'U3DiffOverlap.Columns.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Columns.representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Columns.saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Columns.peel' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Columns.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

~~~lean
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/-!
Selecting a row of an incidence array.  Each column has exactly d symbols and
each symbol occurs in at most d columns.  Hall's theorem is used twice to
saturate both the columns and all symbols of degree d.
-/
namespace U3DiffOverlap.Columns

open Finset

variable {I S H : Type*} {d : ℕ}

/-- Combine one injection from all columns and one from the required symbols. -/
inductive Reach (f : I → S) (g : H → I) (val : H → S) : I → Prop
  | start (i) (uncovered : ¬ ∃ h, g h = i) : Reach f g val i
  | step (i) (u : Reach f g val i) (h : H) (link : f i = val h) : Reach f g val (g h)

theorem combine (P : I → Finset S) (val : H → S) (hv : Function.Injective val)
    (f : I → S) (hf : Function.Injective f) (af : ∀ i, f i ∈ P i)
    (g : H → I) (hg : Function.Injective g) (ag : ∀ h, val h ∈ P (g h)) :
    ∃ w : I → S, Function.Injective w ∧ (∀ i, w i ∈ P i) ∧ ∀ h, ∃ i, w i = val h := by
  classical
  let A := Reach f g val
  have choices : ∀ i, ∃ c, c ∈ P i ∧
      ((A i ∧ c = f i) ∨ (¬A i ∧ ∃ h, g h = i ∧ c = val h)) := by
    intro i
    by_cases hi : A i
    · exact ⟨f i, af i, Or.inl ⟨hi, rfl⟩⟩
    have : ∃ h, g h = i := by
      by_contra no
      exact hi (.start i no)
    obtain ⟨h, eq⟩ := this
    exact ⟨val h, eq ▸ ag h, Or.inr ⟨hi, h, eq, rfl⟩⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice choices
  refine ⟨w, ?_, fun i => (hw i).1, ?_⟩
  · intro i j eq
    rcases (hw i).2 with ⟨a, wi⟩|⟨na, h, gi, wi⟩ <;>
      rcases (hw j).2 with ⟨b, wj⟩|⟨nb, l, gj, wj⟩
    · exact hf (wi.symm.trans (eq.trans wj))
    · exact (nb (gj ▸ Reach.step i a l (wi.symm.trans (eq.trans wj)))).elim
    · exact (na (gi ▸ Reach.step j b h (wj.symm.trans (eq.symm.trans wi)))).elim
    · exact gi.symm.trans ((congrArg g (hv (wi.symm.trans (eq.trans wj)))).trans gj)
  · intro h
    have back : ∀ i, A i → g h = i → ∃ j, A j ∧ f j = val h := by
      intro i a eq
      cases a with
      | start i no => exact (no ⟨h, eq⟩).elim
      | step j u l link => exact ⟨j, u, (hg eq).symm ▸ link⟩
    rcases (hw (g h)).2 with ⟨a, _⟩|⟨_, l, eq, wv⟩
    · obtain ⟨j, aj, fj⟩ := back (g h) a rfl
      rcases (hw j).2 with ⟨_, wj⟩|⟨na, _⟩
      · exact ⟨j, wj.trans fj⟩
      · exact (na aj).elim
    · exact ⟨g h, wv.trans (congrArg val (hg eq))⟩

variable [Fintype I] [DecidableEq S]

def occ (P : I → Finset S) (v : S) : Finset I := univ.filter (fun i => v ∈ P i)

@[simp]
theorem mem_occ {P : I → Finset S} {v : S} {i : I} : i ∈ occ P v ↔ v ∈ P i := by
  simp [occ]

theorem representatives (P : I → Finset S) (hd : 0 < d)
    (left : ∀ i, d ≤ (P i).card) (right : ∀ v, (occ P v).card ≤ d) :
    ∃ f : I → S, Function.Injective f ∧ ∀ i, f i ∈ P i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' P).mp
  intro A
  let U := A.biUnion P
  have h₁ (i) (hi : i ∈ A) : d ≤ (U.filter (fun v => v ∈ P i)).card := by
    refine (left i).trans (card_le_card ?_)
    exact fun v hv => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hv⟩, hv⟩
  have h₂ (v) : (A.filter (fun i => v ∈ P i)).card ≤ d := by
    refine le_trans (card_le_card ?_) (right v)
    exact fun i hi => mem_occ.mpr (mem_filter.mp hi).2
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    A.card * d = ∑ _i ∈ A, d := by simp
    _ ≤ ∑ i ∈ A, (U.filter (fun v => v ∈ P i)).card := sum_le_sum h₁
    _ = ∑ v ∈ U, (A.filter (fun i => v ∈ P i)).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ U, d := sum_le_sum (fun v _ => h₂ v)
    _ = U.card * d := by simp

/-- A transversal that covers every symbol whose degree is exactly d. -/
theorem saturated (P : I → Finset S) (hd : 0 < d)
    (left : ∀ i, (P i).card = d) (right : ∀ v, (occ P v).card ≤ d) :
    ∃ f : I → S, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧
      ∀ v, (occ P v).card = d → ∃ i, f i = v := by
  classical
  obtain ⟨f, hf, af⟩ := representatives P hd (fun i => (left i).ge) right
  let heavy := (univ.biUnion P).filter (fun v => (occ P v).card = d)
  let Q : heavy → Finset I := fun h => occ P h.val
  have lQ (h : heavy) : d ≤ (Q h).card := (mem_filter.mp h.property).2.ge
  have rQ (i) : (occ Q i).card ≤ d := by
    rw [← left i]
    apply card_le_card_of_injOn (fun h : heavy => h.val)
    · intro h hh
      exact (mem_occ (P := P)).mp ((mem_occ (P := Q)).mp hh)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  obtain ⟨g, hg, ag⟩ := representatives Q hd lQ rQ
  obtain ⟨w, hw, aw, cover⟩ := combine P (fun h : heavy => h.val) Subtype.val_injective
    f hf af g hg (fun h => mem_occ.mp (ag h))
  refine ⟨w, hw, aw, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (occ P v).card from hv.symm ▸ hd)
  exact cover ⟨v, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, mem_occ.mp hi⟩, hv⟩⟩

theorem peel (P : I → Finset S)
    (left : ∀ i, (P i).card = d+1) (right : ∀ v, (occ P v).card ≤ d+1) :
    ∃ f : I → S, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧
      ∀ v, (occ (fun i => (P i).erase (f i)) v).card ≤ d := by
  obtain ⟨f, hf, af, cover⟩ := saturated P (Nat.succ_pos d) left right
  refine ⟨f, hf, af, ?_⟩
  intro v
  let Q := fun i => (P i).erase (f i)
  have sub : occ Q v ⊆ occ P v := fun _ hi =>
    (mem_occ (P := P)).mpr (mem_erase.mp ((mem_occ (P := Q)).mp hi)).2
  rcases Nat.eq_or_lt_of_le (right v) with eq|lt
  · obtain ⟨i, hi⟩ := cover v eq
    have strict : occ Q v ⊂ occ P v := by
      refine ⟨sub, ?_⟩
      intro rev
      have mem : i ∈ occ P v := mem_occ.mpr (hi ▸ af i)
      exact (mem_erase.mp ((mem_occ (P := Q)).mp (rev mem))).1 hi.symm
    have := card_lt_card strict
    exact Nat.le_of_lt_succ (this.trans_eq eq)
  · exact Nat.le_of_lt_succ (lt_of_le_of_lt (card_le_card sub) lt)

structure Board (P : I → Finset S) (A : Fin d → I → S) : Prop where
  member : ∀ b i, A b i ∈ P i
  row : ∀ b, Function.Injective (A b)
  col : ∀ i, Function.Injective (fun b => A b i)

/-- Split a left-regular bipartite incidence graph into d matchings. -/
theorem decompose (d : ℕ) (P : I → Finset S)
    (left : ∀ i, (P i).card = d) (right : ∀ v, (occ P v).card ≤ d) :
    ∃ A : Fin d → I → S, Board P A := by
  induction d generalizing P with
  | zero =>
    refine ⟨fun b => Fin.elim0 b, ⟨?_, ?_, ?_⟩⟩
    · exact fun b => Fin.elim0 b
    · exact fun b => Fin.elim0 b
    · exact fun i b => Fin.elim0 b
  | succ d ih =>
    obtain ⟨f, hf, af, right'⟩ := peel P left right
    let Q := fun i => (P i).erase (f i)
    have left' (i) : (Q i).card = d := by
      unfold Q
      rw [card_erase_of_mem (af i), left]
      rfl
    obtain ⟨W, hW⟩ := ih Q left' right'
    let A : Fin (d+1) → I → S := Fin.cons f W
    have diff (b : Fin d) (i) : W b i ≠ f i := (mem_erase.mp (hW.member b i)).1
    refine ⟨A, ⟨?_, ?_, ?_⟩⟩
    · intro b i
      cases b using Fin.cases with
      | zero => exact af i
      | succ b => exact (mem_erase.mp (hW.member b i)).2
    · intro b
      cases b using Fin.cases with
      | zero => exact hf
      | succ b => exact hW.row b
    · intro i a b eq
      cases a using Fin.cases <;> cases b using Fin.cases
      · rfl
      · exact ((diff _ i) eq.symm).elim
      · exact ((diff _ i) eq).elim
      · exact congrArg Fin.succ (hW.col i eq)

#print axioms combine
#print axioms representatives
#print axioms saturated
#print axioms peel
#print axioms decompose

end U3DiffOverlap.Columns
~~~

## 6　[LECC_U3_DIFF_OVERLAP.lean](LECC_U3_DIFF_OVERLAP.lean)

SHA256 

~~~text
6BF15D0ECB1501508FA04363B5470E413B1EB3A186861DA69B1DAB9E90B66054
~~~

~~~text
'U3DiffOverlap.Grid.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Grid.not_all_charged' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Grid.force_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Grid.charge_new' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Grid.stages' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Grid.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Grid.solve_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

~~~lean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
A finite bipartite multigraph with distinct labels at each endpoint.
Color 0 means an unfilled edge or an absent veto.  All actual colors are positive.
Colors 1,...,q-1 denote the selected names; every other color is numbered at least q.
See LECC_U3_DIFF_OVERLAP.md, Theorem 2, including the varying-list version.
-/

namespace U3DiffOverlap

open Finset

variable {E B I : Type*}

/-- Original labels and the two endpoints. Edges have identities, even in parallel. -/
structure Grid (E B I : Type*) where
  edges : Finset E
  row : E → B
  col : E → I
  num : E → ℕ
  q : ℕ
  pos : ∀ e ∈ edges, 1 ≤ num e
  top : ∀ e ∈ edges, num e ≤ q
  unique : ∀ a ∈ edges, ∀ b ∈ edges, (row a = row b ∨ col a = col b) →
    num a = num b → a = b

namespace Grid

variable (G : Grid E B I)

def Meets (a b : E) : Prop := G.row a = G.row b ∨ G.col a = G.col b

def Better (a b : E) : Prop :=
  (G.row a = G.row b ∧ G.num a < G.num b) ∨
  (G.col a = G.col b ∧ G.num b < G.num a)

def First (S : Finset E) (e : E) : Prop :=
  ∀ f ∈ S, G.col f = G.col e → G.num f ≤ G.num e

structure Stable (S M : Finset E) : Prop where
  sub : M ⊆ S
  matching : ∀ a ∈ M, ∀ b ∈ M, G.Meets a b → a = b
  covers : ∀ e ∈ S, e ∉ M → ∃ f ∈ M, G.Better f e

/-- Every column has a favorite among its edges, when it has any. -/
theorem favorite {S : Finset E} {e : E} (he : e ∈ S) :
    ∃ f ∈ S, G.First S f ∧ G.col f = G.col e ∧ G.num e ≤ G.num f := by
  classical
  let T := S.filter (fun f => G.col f = G.col e)
  have heT : e ∈ T := mem_filter.mpr ⟨he, rfl⟩
  obtain ⟨f, hf, best⟩ := exists_max_image T G.num ⟨e, heT⟩
  obtain ⟨hfs, hfc⟩ := mem_filter.mp hf
  refine ⟨f, hfs, ?_, hfc, best e heT⟩
  exact fun w hw h => best w (mem_filter.mpr ⟨hw, h.trans hfc⟩)

/-- If two column favorites meet in one row, delete the one the row likes less.
The surviving favorite still protects the deleted edge, directly or via its row. -/
theorem stable (S : Finset E) (ss : S ⊆ G.edges) :
    ∃ M, G.Stable S M := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases bad : ∃ e ∈ S, ∃ f ∈ S, G.First S f ∧
        G.row f = G.row e ∧ G.num f < G.num e ∧ G.First S e
    · obtain ⟨e, he, f, hf, first, same, lt, _⟩ := bad
      obtain ⟨M, hM⟩ := ih (S.erase e) (erase_ssubset he)
        (Subset.trans (erase_subset e S) ss)
      have fne : f ≠ e := fun h => lt.ne (congrArg G.num h)
      refine ⟨M, ⟨Subset.trans hM.sub (erase_subset e S), hM.matching, ?_⟩⟩
      intro w hw hn
      by_cases eq : w = e
      · subst w
        by_cases hfm : f ∈ M
        · exact ⟨f, hfm, Or.inl ⟨same, lt⟩⟩
        obtain ⟨u, hu, huf⟩ := hM.covers f (mem_erase.mpr ⟨fne, hf⟩) hfm
        rcases huf with h|h
        · exact ⟨u, hu, Or.inl ⟨h.1.trans same, h.2.trans lt⟩⟩
        · exact (not_lt_of_ge (first u (mem_erase.mp (hM.sub hu)).2 h.1) h.2).elim
      · exact hM.covers w (mem_erase.mpr ⟨eq, hw⟩) hn
    · let M := S.filter (G.First S)
      refine ⟨M, ⟨filter_subset _ _, ?_, ?_⟩⟩
      · intro a ha b hb hab
        obtain ⟨haS, fa⟩ := mem_filter.mp ha
        obtain ⟨hbS, fb⟩ := mem_filter.mp hb
        refine G.unique a (ss haS) b (ss hbS) hab ?_
        rcases hab with row|col
        · rcases lt_trichotomy (G.num a) (G.num b) with h|h|h
          · exact (bad ⟨b, hbS, a, haS, fa, row, h, fb⟩).elim
          · exact h
          · exact (bad ⟨a, haS, b, hbS, fb, row.symm, h, fa⟩).elim
        · exact le_antisymm (fb a haS col) (fa b hbS col.symm)
      · intro e he hn
        obtain ⟨f, hf, first, col, le⟩ := G.favorite he
        have hfm : f ∈ M := mem_filter.mpr ⟨hf, first⟩
        have ne : G.num e ≠ G.num f := fun eq =>
          hn ((G.unique e (ss he) f (ss hf) (Or.inr col.symm) eq).symm ▸ hfm)
        exact ⟨f, hfm, Or.inr ⟨col, lt_of_le_of_ne le ne⟩⟩

/-- At most one veto per column.  Its label is the color number capped at q.
If a larger label in a row can use color c, a c-edge there must be able to as well. -/
structure Rules (L : E → Finset ℕ) (veto : I → ℕ) : Prop where
  size : ∀ e ∈ G.edges, (L e).card = G.q
  positive : ∀ e ∈ G.edges, ∀ c ∈ L e, 1 ≤ c
  missed : ∀ e ∈ G.edges, G.num e ≠ min (veto (G.col e)) G.q
  along : ∀ e ∈ G.edges, ∀ c ∈ L e, c < G.num e →
    ∀ f ∈ G.edges, G.row f = G.row e → G.num f = c → c ∈ L f

variable {G} {L : E → Finset ℕ} {veto : I → ℕ}

/-- A slot j is on the row side for j < num(e), on the column side for j > num(e). -/
def Occupies (G : Grid E B I) (e : E) (j : ℕ) (w : E) : Prop :=
  w ∈ G.edges ∧ G.Better w e ∧ G.num w = j

theorem same_slot {e w u : E} {j : ℕ} (hw : G.Occupies e j w)
    (hu : G.Occupies e j u) : w = u := by
  refine G.unique w hw.1 u hu.1 ?_ (hw.2.2.trans hu.2.2.symm)
  obtain ⟨_, bw, nw⟩ := hw
  obtain ⟨_, bu, nu⟩ := hu
  rcases bw with ⟨rw, lt⟩|⟨cw, gt⟩ <;> rcases bu with ⟨ru, lt'⟩|⟨cu, gt'⟩
  · exact Or.inl (rw.trans ru.symm)
  · omega
  · omega
  · exact Or.inr (cw.trans cu.symm)

/-- A removed color either pays for an original gap or a better edge painted that color. -/
def Charge (G : Grid E B I) (veto : I → ℕ) (f : E → ℕ) (e : E) (c j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ G.q ∧ j ≠ G.num e ∧
  ((j = min c G.q ∧ (c < G.q ∨ veto (G.col e) = c) ∧
    ¬ ∃ w, G.Occupies e j w) ∨
    (∃ w, G.Occupies e j w ∧ f w = c))

variable {f : E → ℕ} {e : E} {c j d : ℕ}

theorem charge_unique (hc : G.Charge veto f e c j) (hd : G.Charge veto f e d j) :
    c = d := by
  rcases hc.2.2.2 with ⟨jc, sc, nc⟩|⟨w, hw, fw⟩ <;>
    rcases hd.2.2.2 with ⟨jd, sd, nd⟩|⟨u, hu, fu⟩
  · rcases sc with h|h <;> rcases sd with h'|h' <;> omega
  · exact (nc ⟨u, hu⟩).elim
  · exact (nd ⟨w, hw⟩).elim
  · exact fw.symm.trans ((congrArg f (same_slot hw hu)).trans fu)

theorem charge_keep {g : E → ℕ} (h : G.Charge veto f e c j) (hc : 1 ≤ c)
    (keep : ∀ w, f w ≠ 0 → g w = f w) : G.Charge veto g e c j := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2 with gap|⟨w, hw, fw⟩
  · exact Or.inl gap
  · exact Or.inr ⟨w, hw, (keep w (by omega)).trans fw⟩

theorem charge_painted {w : E} (hw : w ∈ G.edges)
    (better : G.Better w e) (col : f w = c) : ∃ t, G.Charge veto f e c t := by
  refine ⟨G.num w, G.pos w hw, G.top w hw, ?_, Or.inr ⟨w, ⟨hw, better, rfl⟩, col⟩⟩
  rcases better with h|h
  · exact h.2.ne
  · exact h.2.ne'

theorem not_all_charged (R : G.Rules L veto) (he : e ∈ G.edges)
    (all : ∀ c ∈ L e, ∃ t, G.Charge veto f e c t) : False := by
  classical
  let pick := fun c => if hc : c ∈ L e then (all c hc).choose else 0
  have chosen (c) (hc : c ∈ L e) : G.Charge veto f e c (pick c) := by
    simp only [pick, dite_eq_left hc]
    exact (all c hc).choose_spec
  let pool := Icc 1 G.q
  have here : G.num e ∈ pool := mem_Icc.mpr ⟨G.pos e he, G.top e he⟩
  have hle : (L e).card ≤ (pool.erase (G.num e)).card := by
    apply card_le_card_of_injOn pick
    · intro x hx
      have hh := chosen x hx
      exact mem_erase.mpr ⟨hh.2.2.1, mem_Icc.mpr ⟨hh.1, hh.2.1⟩⟩
    · intro a ha b hb eq
      apply charge_unique (chosen a ha)
      rw [eq]
      exact chosen b hb
  rw [R.size e he, card_erase_of_mem here, show pool.card = G.q by
    simp [pool, Nat.card_Icc]] at hle
  have p := G.pos e he
  have b := G.top e he
  omega

/-- Invariants after processing every actual color at most n. -/
structure Stage (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (n : ℕ) (f : E → ℕ) : Prop where
  legal : ∀ e ∈ G.edges, f e ≠ 0 →
    G.num e ≤ f e ∧ f e ≤ n ∧ f e ∈ L e ∧ veto (G.col e) ≠ f e
  proper : ∀ a ∈ G.edges, ∀ b ∈ G.edges, G.Meets a b →
    f a ≠ 0 → f a = f b → a = b
  paid : ∀ e ∈ G.edges, f e = 0 → ∀ c ∈ L e, c ≤ n → ∃ j, G.Charge veto f e c j

def Eligible (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (f : E → ℕ) (t : ℕ) (e : E) : Prop :=
  e ∈ G.edges ∧ f e = 0 ∧ t ∈ L e ∧ G.num e ≤ t ∧ veto (G.col e) ≠ t

variable {n : ℕ} {M : Finset E}

/-- The current matching covers every active but unmatched edge. -/
structure Round (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (f : E → ℕ) (t : ℕ) (M : Finset E) : Prop where
  active : ∀ e ∈ M, G.Eligible L veto f t e
  matching : ∀ a ∈ M, ∀ b ∈ M, G.Meets a b → a = b
  covers : ∀ e, G.Eligible L veto f t e → e ∉ M → ∃ w ∈ M, G.Better w e

theorem choose_round (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (f : E → ℕ) (t : ℕ) : ∃ M, G.Round L veto f t M := by
  classical
  let S := G.edges.filter (G.Eligible L veto f t)
  obtain ⟨M, hM⟩ := G.stable S (filter_subset _ _)
  refine ⟨M, ⟨fun _ he => (mem_filter.mp (hM.sub he)).2, hM.matching, ?_⟩⟩
  exact fun e h => hM.covers e (mem_filter.mpr ⟨h.1, h⟩)

/-- A row with a compatible edge carrying the current label cannot go unmatched. -/
theorem force_row (R : G.Rules L veto) (A : G.Stage L veto n f)
    (B' : G.Round L veto f (n+1) M) (he : e ∈ G.edges)
    (hc : n+1 ∈ L e) (lt : n+1 < G.num e)
    {w : E} (hw : w ∈ G.edges) (row : G.row w = G.row e)
    (num : G.num w = n+1) : ∃ u ∈ M, G.row u = G.row e := by
  have empty : f w = 0 := by
    by_contra hn
    obtain ⟨h1,h2,_⟩ := A.legal w hw hn
    omega
  have ok : veto (G.col w) ≠ n+1 := by
    intro eq
    apply R.missed w hw
    rw [eq, ← num, min_eq_left (G.top w hw)]
  have eligible : G.Eligible L veto f (n+1) w :=
    ⟨hw, empty, R.along e he _ hc lt w hw row num, num.le, ok⟩
  by_cases h : w ∈ M
  · exact ⟨w, h, row⟩
  obtain ⟨u, hu, better⟩ := B'.covers w eligible h
  rcases better with b|b
  · exact ⟨u, hu, b.1.trans row⟩
  · have le := (B'.active u hu).2.2.2.1
    exact (not_lt_of_ge (le.trans num.ge) b.2).elim

theorem charge_new (R : G.Rules L veto) (A : G.Stage L veto n f)
    (B' : G.Round L veto f (n+1) M) {g : E → ℕ} (paint : ∀ w ∈ M, g w = n+1)
    (he : e ∈ G.edges) (empty : f e = 0) (left : e ∉ M) (hc : n+1 ∈ L e) :
    ∃ j, G.Charge veto g e (n+1) j := by
  have top := G.top e he
  by_cases lt : n+1 < G.num e
  · by_cases hit : ∃ u ∈ M, G.row u = G.row e
    · obtain ⟨u, hu, row⟩ := hit
      have act := B'.active u hu
      exact charge_painted act.1 (Or.inl ⟨row, lt_of_le_of_lt act.2.2.2.1 lt⟩)
        (paint u hu)
    · refine ⟨n+1, by omega, by omega, lt.ne,
        Or.inl ⟨by omega, Or.inl (by omega), ?_⟩⟩
      rintro ⟨w, hw, better, num⟩
      rcases better with row|col
      · exact hit (force_row R A B' he hc lt hw row.1 num)
      · have := col.2
        omega
  · by_cases collision : veto (G.col e) = n+1
    · have miss := R.missed e he
      rw [collision] at miss
      refine ⟨min (n+1) G.q, by omega, by omega, miss.symm,
        Or.inl ⟨rfl, Or.inr collision, ?_⟩⟩
      rintro ⟨w, hw, better, num⟩
      rcases better with row|col
      · have := row.2
        omega
      · apply R.missed w hw
        rw [col.1, collision, num]
    · obtain ⟨w, hw, better⟩ := B'.covers e
        ⟨he, empty, hc, le_of_not_gt lt, collision⟩ left
      exact charge_painted (B'.active w hw).1 better (paint w hw)

theorem stages (R : G.Rules L veto) (n : ℕ) : ∃ f, G.Stage L veto n f := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ⟨?_, ?_, ?_⟩⟩
    · exact fun _ _ hn => (hn rfl).elim
    · exact fun _ _ _ _ _ hn => (hn rfl).elim
    · intro e he _ c hc le
      have := R.positive e he c hc
      omega
  | succ n ih =>
    obtain ⟨f, A⟩ := ih
    obtain ⟨M, B'⟩ := choose_round G L veto f (n+1)
    let g := fun e => if e ∈ M then n+1 else f e
    have paint : ∀ w ∈ M, g w = n+1 := fun w hw => ite_eq_left hw
    have keep : ∀ w, f w ≠ 0 → g w = f w := by
      intro w hw
      exact ite_eq_right (fun hm => hw (B'.active w hm).2.1)
    have detect : ∀ w ∈ G.edges, g w = n+1 → w ∈ M := by
      intro w hw hg
      by_contra hn
      have eq : g w = f w := ite_eq_right hn
      have nz : f w ≠ 0 := by omega
      have le := (A.legal w hw nz).2.1
      omega
    refine ⟨g, ⟨?_, ?_, ?_⟩⟩
    · intro e he nz
      by_cases hm : e ∈ M
      · rw [paint e hm]
        obtain ⟨_, _, hc, le, ok⟩ := B'.active e hm
        exact ⟨le, le_rfl, hc, ok⟩
      have eq : g e = f e := ite_eq_right hm
      rw [eq] at nz ⊢
      obtain ⟨a,b,c,d⟩ := A.legal e he nz
      exact ⟨a, Nat.le_succ_of_le b, c, d⟩
    · intro a ha b hb meet nz eq
      by_cases hm : a ∈ M
      · exact B'.matching a hm b (detect b hb (eq.symm.trans (paint a hm))) meet
      have hn : b ∉ M := fun h => hm (detect a ha (eq.trans (paint b h)))
      have ea : g a = f a := ite_eq_right hm
      have eb : g b = f b := ite_eq_right hn
      rw [ea, eb] at eq
      exact A.proper a ha b hb meet (ea ▸ nz) eq
    · intro e he empty c hc le
      have left : e ∉ M := by
        intro h
        have := paint e h
        omega
      have old : f e = 0 := (show g e = f e from ite_eq_right left).symm.trans empty
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · subst c
        exact charge_new R A B' paint he old left hc
      · obtain ⟨j, paid⟩ := A.paid e he old c hc (Nat.le_of_lt_succ lt)
        exact ⟨j, charge_keep paid (R.positive e he c hc) keep⟩

/-- A genuine complete list coloring, with all column vetoes observed. -/
structure Solution (G : Grid E B I) (L : E → Finset ℕ)
    (veto : I → ℕ) (f : E → ℕ) : Prop where
  allowed : ∀ e ∈ G.edges, f e ∈ L e
  avoids : ∀ e ∈ G.edges, f e ≠ veto (G.col e)
  proper : ∀ a ∈ G.edges, ∀ b ∈ G.edges, G.Meets a b → f a = f b → a = b

/-- Theorem 2 with varying lists. No matching is assumed in the hypotheses. -/
theorem solve (R : G.Rules L veto) : ∃ f, G.Solution L veto f := by
  classical
  let values := G.edges.biUnion L
  let N := values.sup id
  obtain ⟨f, A⟩ := stages R N
  have nz (e) (he : e ∈ G.edges) : f e ≠ 0 := by
    intro h
    apply not_all_charged (f := f) R he
    intro c hc
    apply A.paid e he h c hc
    have mem : c ∈ values := mem_biUnion.mpr ⟨e, he, hc⟩
    exact le_sup (f := id) mem
  exact ⟨f, ⟨fun e he => (A.legal e he (nz e he)).2.2.1,
    fun e he => (A.legal e he (nz e he)).2.2.2.symm,
    fun a ha b hb meet => A.proper a ha b hb meet (nz a ha)⟩⟩

/-- The constant-row formulation. Row palettes may intersect arbitrarily. -/
theorem solve_rows (G : Grid E B I) (palette : B → Finset ℕ) (veto : I → ℕ)
    (size : ∀ b, (palette b).card = G.q)
    (positive : ∀ b, ∀ c ∈ palette b, 1 ≤ c)
    (missed : ∀ e ∈ G.edges, G.num e ≠ min (veto (G.col e)) G.q) :
    ∃ f, G.Solution (fun e => palette (G.row e)) veto f := by
  refine solve ⟨fun e _ => size (G.row e), fun e _ => positive (G.row e), missed, ?_⟩
  intro e _ c hc _ w _ row _
  simpa only [row] using hc

#print axioms stable
#print axioms not_all_charged
#print axioms force_row
#print axioms charge_new
#print axioms stages
#print axioms solve
#print axioms solve_rows

end Grid
end U3DiffOverlap
~~~

## 7　[LECC_U3_DIFF_RECTANGLE.lean](LECC_U3_DIFF_RECTANGLE.lean)

SHA256 

~~~text
F93FDB931037666029DF09B4D617EB583C6EFAFC5A98F21D24B029181D76E484
~~~

~~~text
'U3DiffOverlap.Rectangle.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Rectangle.initial_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Rectangle.missing' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Rectangle.arrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Rectangle.fill' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Rectangle.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Rectangle.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

~~~lean
import LECC_U3_DIFF_COLUMNS
import LECC_U3_DIFF_OVERLAP
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
The full rectangle theorem, using the numeral assigned to a color only internally.
The edge lists and the port colors are arbitrary natural-number names, including zero.
The conclusion concerns the original names.
-/
namespace U3DiffOverlap.Rectangle

open Finset Columns

variable {k q h : ℕ}

abbrev Cell (k : ℕ) := Fin (k-1) × Fin k
abbrev Symbol := ℕ ⊕ ℕ

def Meets (a b : Cell k) : Prop := a.1 = b.1 ∨ a.2 = b.2

def Proper {C : Type*} (w : Cell k → C) : Prop :=
  ∀ a b, Meets a b → w a = w b → a = b

/-- Distinct actual names at the unhit positions. -/
def names (E : Fin k → Finset ℕ) (x : Fin k → ℕ) : Finset ℕ :=
  (univ.filter (fun i => x i ∉ E i)).image x

/-- Give all names in N the first consecutive positive numbers. -/
noncomputable def code (N : Finset ℕ) (c : ℕ) : ℕ :=
  if h : c ∈ N then (N.equivFin ⟨c,h⟩).val + 1 else N.card + c + 1

theorem positive (N : Finset ℕ) (c : ℕ) : 1 ≤ code N c := by
  unfold code
  split <;> omega

theorem injective (N : Finset ℕ) : Function.Injective (code N) := by
  intro a b eq
  unfold code at eq
  split at eq <;> split at eq
  · rename_i ha hb
    have v : N.equivFin ⟨a,ha⟩ = N.equivFin ⟨b,hb⟩ := Fin.ext (Nat.succ.inj eq)
    exact congrArg Subtype.val (N.equivFin.injective v)
  · rename_i ha _
    have := (N.equivFin ⟨a,ha⟩).isLt
    omega
  · rename_i _ hb
    have := (N.equivFin ⟨b,hb⟩).isLt
    omega
  · omega

theorem initial_segment (N : Finset ℕ) (t : ℕ) (pos : 1 ≤ t) (le : t ≤ N.card) :
    ∃ c ∈ N, code N c = t := by
  let n : Fin N.card := ⟨t-1, by omega⟩
  let a := N.equivFin.symm n
  refine ⟨a.val, a.property, ?_⟩
  rw [code, dite_eq_left a.property]
  change (N.equivFin (N.equivFin.symm n)).val + 1 = t
  rw [Equiv.apply_symm_apply]
  exact Nat.sub_add_cancel pos

variable (E : Fin k → Finset ℕ) (x : Fin k → ℕ)

noncomputable def veto (i : Fin k) : ℕ :=
  if x i ∈ E i then 0 else code (names E x) (x i)

noncomputable def banned (q : ℕ) (i : Fin k) : Symbol :=
  if x i ∈ E i then Sum.inl (x i) else Sum.inr (min (veto E x i) q)

/-- Candidate symbols before possibly dropping an arbitrary entry when q = 0. -/
noncomputable def allowed (q : ℕ) (i : Fin k) : Finset Symbol :=
  ((E i).disjSum (Icc 1 q)).erase (banned E x q i)

theorem enough (size : ∀ i, (E i).card + q = k) (i : Fin k) :
    k-1 ≤ (allowed E x q i).card := by
  rw [allowed, card_erase_eq_ite, card_disjSum, Nat.card_Icc]
  have := size i
  split <;> omega

theorem missing (hk : 2 ≤ k) (none : ∀ c, ∃ i, c ∉ E i)
    (many : q ≤ (names E x).card) (v : Symbol) : ∃ i, v ∉ allowed E x q i := by
  cases v with
  | inl c =>
    obtain ⟨i, hi⟩ := none c
    exact ⟨i, fun hv => hi (inl_mem_disjSum.mp (mem_erase.mp hv).2)⟩
  | inr t =>
    by_cases valid : t ∈ Icc 1 q
    · obtain ⟨pos, le⟩ := mem_Icc.mp valid
      obtain ⟨c, hc, eq⟩ := initial_segment (names E x) t pos (le.trans many)
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have free := (mem_filter.mp hi).2
      have ban : banned E x q i = Sum.inr t := by
        rw [banned, ite_eq_right free, veto, ite_eq_right free, eq, min_eq_left le]
      exact ⟨i, fun hv => (mem_erase.mp hv).1 ban.symm⟩
    · exact ⟨⟨0, by omega⟩, fun hv => valid (inr_mem_disjSum.mp (mem_erase.mp hv).2)⟩

/-- Construct one symbol at every cell, with no row or column repetition. -/
theorem arrange (hk : 2 ≤ k) (size : ∀ i, (E i).card + q = k)
    (none : ∀ c, ∃ i, c ∉ E i) (many : q ≤ (names E x).card) :
    ∃ A : Cell k → Symbol, Proper A ∧ ∀ e, A e ∈ allowed E x q e.2 := by
  classical
  have choices (i) : ∃ S ⊆ allowed E x q i, S.card = k-1 :=
    exists_subset_card_eq (enough E x size i)
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice choices
  have right (v) : (occ P v).card ≤ k-1 := by
    obtain ⟨i, hi⟩ := missing E x hk none many v
    have strict : occ P v ⊂ univ := by
      refine ⟨subset_univ _, fun rev => hi ((hP i).1 ?_)⟩
      exact (mem_occ (P := P)).mp (rev (mem_univ i))
    have h := card_lt_card strict
    rw [card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨W, hW⟩ := decompose (k-1) P (fun i => (hP i).2) right
  refine ⟨fun e => W e.1 e.2, ?_, fun e => (hP e.2).1 (hW.member e.1 e.2)⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ meet eq
  change W a i = W b j at eq
  change a = b ∨ i = j at meet
  rcases meet with h|h
  · subst b
    exact Prod.ext rfl (hW.row a eq)
  · subst j
    exact Prod.ext (hW.col i eq) rfl

def number : Symbol → ℕ
  | Sum.inl _ => 0
  | Sum.inr t => t

theorem real_ok {c : ℕ} {i : Fin k} (hv : Sum.inl c ∈ allowed E x q i) :
    c ∈ E i ∧ c ≠ x i := by
  have hc := inl_mem_disjSum.mp (mem_erase.mp hv).2
  refine ⟨hc, ?_⟩
  rintro rfl
  apply (mem_erase.mp hv).1
  rw [banned, ite_eq_left hc]

theorem virtual_ok {t : ℕ} {i : Fin k} (hv : Sum.inr t ∈ allowed E x q i) :
    1 ≤ t ∧ t ≤ q ∧ t ≠ min (veto E x i) q := by
  obtain ⟨pos, top⟩ := mem_Icc.mp (inr_mem_disjSum.mp (mem_erase.mp hv).2)
  refine ⟨pos, top, ?_⟩
  by_cases hit : x i ∈ E i
  · rw [veto, ite_eq_left hit]
    omega
  · intro eq
    apply (mem_erase.mp hv).1
    rw [banned, ite_eq_right hit, eq]

def virtuals (A : Cell k → Symbol) : Finset (Cell k) :=
  univ.filter (fun e => 1 ≤ number (A e))

theorem virtual_eq {A : Cell k → Symbol} {e : Cell k} (he : e ∈ virtuals A) :
    A e = Sum.inr (number (A e)) := by
  have h := (mem_filter.mp he).2
  cases eq : A e with
  | inl _ => simp [eq, number] at h
  | inr _ => rfl

def grid (q : ℕ) (A : Cell k → Symbol) (proper : Proper A)
    (allowedA : ∀ e, A e ∈ allowed E x q e.2) :
    Grid (Cell k) (Fin (k-1)) (Fin k) where
  edges := virtuals A
  row := Prod.fst
  col := Prod.snd
  num := fun e => number (A e)
  q := q
  pos := fun _ he => (mem_filter.mp he).2
  top := by
    intro e he
    have hm := allowedA e
    rw [virtual_eq he] at hm
    exact (virtual_ok E x hm).2.1
  unique := by
    intro a ha b hb meet eq
    exact proper a b meet ((virtual_eq ha).trans
      ((congrArg Sum.inr eq).trans (virtual_eq hb).symm))

variable (P : Fin (k-1) → Finset ℕ)

/-- Fill exactly the virtual cells by original row colors. -/
theorem fill (A : Cell k → Symbol) (proper : Proper A)
    (allowedA : ∀ e, A e ∈ allowed E x q e.2)
    (size : ∀ b, (P b).card = q) (apart : ∀ b i, Disjoint (P b) (E i)) :
    ∃ f : Cell k → ℕ,
      (∀ e ∈ virtuals A, f e ∈ P e.1 ∧ f e ≠ x e.2) ∧
      ∀ a ∈ virtuals A, ∀ b ∈ virtuals A, Meets a b → f a = f b → a = b := by
  let G := grid E x q A proper allowedA
  let N := names E x
  let L := fun b => (P b).image (code N)
  have lengths (b) : (L b).card = G.q := by
    unfold L
    rw [card_image_of_injective _ (injective N), size]
    rfl
  have pos (b) (c) (hc : c ∈ L b) : 1 ≤ c := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hc
    exact positive N u
  have miss (e) (he : e ∈ G.edges) :
      G.num e ≠ min (veto E x (G.col e)) G.q := by
    have hm := allowedA e
    rw [virtual_eq (A := A) he] at hm
    exact (virtual_ok E x hm).2.2
  obtain ⟨g, hg⟩ := Grid.solve_rows G L (veto E x) lengths pos miss
  have choices : ∀ e : Cell k, ∃ c, e ∈ virtuals A →
      c ∈ P e.1 ∧ code N c = g e ∧ c ≠ x e.2 := by
    intro e
    by_cases he : e ∈ virtuals A
    · obtain ⟨c, hc, eq⟩ := mem_image.mp (hg.allowed e he)
      refine ⟨c, fun _ => ⟨hc, eq, ?_⟩⟩
      intro same
      have outside : x e.2 ∉ E e.2 := fun h =>
        disjoint_left.mp (apart e.1 e.2) hc (same.symm ▸ h)
      apply hg.avoids e he
      change g e = veto E x e.2
      rw [veto, ite_eq_right outside, ← eq, same]
    · exact ⟨0, fun h => (he h).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice choices
  refine ⟨f, fun e he => ⟨(hf e he).1, (hf e he).2.2⟩, ?_⟩
  intro a ha b hb meet eq
  exact hg.proper a ha b hb meet
    ((hf a ha).2.1.symm.trans ((congrArg (code N) eq).trans (hf b hb).2.1))

/-- Normalized rectangle: P may include all colors common to the original columns. -/
theorem normalized (hk : 2 ≤ k) (sizeP : ∀ b, (P b).card = q)
    (sizeE : ∀ i, (E i).card + q = k) (none : ∀ c, ∃ i, c ∉ E i)
    (apart : ∀ b i, Disjoint (P b) (E i)) (many : q ≤ (names E x).card) :
    ∃ w : Cell k → ℕ, Proper w ∧ ∀ e, w e ∈ P e.1 ∪ E e.2 ∧ w e ≠ x e.2 := by
  obtain ⟨A, hA, allow⟩ := arrange E x hk sizeE none many
  obtain ⟨f, hf, pf⟩ := fill E x P A hA allow sizeP apart
  let w : Cell k → ℕ := fun e => Sum.elim id (fun _ => f e) (A e)
  have spec (e) : w e ≠ x e.2 ∧
      ((A e = Sum.inl (w e) ∧ w e ∈ E e.2) ∨
       (e ∈ virtuals A ∧ w e = f e ∧ w e ∈ P e.1)) := by
    have hm := allow e
    cases eq : A e with
    | inl c =>
      rw [eq] at hm
      obtain ⟨hc, ne⟩ := real_ok E x hm
      have val : w e = c := by simp [w, eq]
      exact ⟨val ▸ ne, Or.inl ⟨by rw [val], val ▸ hc⟩⟩
    | inr t =>
      rw [eq] at hm
      have pos := (virtual_ok E x hm).1
      have active : e ∈ virtuals A := mem_filter.mpr ⟨mem_univ _, by
        rw [eq]
        exact pos⟩
      have val : w e = f e := by simp [w, eq]
      obtain ⟨hc, ne⟩ := hf e active
      exact ⟨val ▸ ne, Or.inr ⟨active, val, val ▸ hc⟩⟩
  refine ⟨w, ?_, ?_⟩
  · intro a b meet eq
    rcases (spec a).2 with ⟨ra, ea⟩|⟨va, fa, pa⟩ <;>
      rcases (spec b).2 with ⟨rb, eb⟩|⟨vb, fb, pb⟩
    · exact hA a b meet (ra.trans ((congrArg Sum.inl eq).trans rb.symm))
    · exact (disjoint_left.mp (apart b.1 a.2) pb (eq ▸ ea)).elim
    · exact (disjoint_left.mp (apart a.1 b.2) pa (eq.symm ▸ eb)).elim
    · exact pf a va b vb meet (fa.symm.trans (eq.trans fb))
  · intro e
    refine ⟨mem_union.mpr ?_, (spec e).1⟩
    rcases (spec e).2 with r|v
    · exact Or.inr r.2
    · exact Or.inl v.2.2

variable (U : Fin (k-1) → Finset ℕ) (C : Fin k → Finset ℕ)

def common : Finset ℕ := (univ.biUnion C).filter (fun c => ∀ i, c ∈ C i)

def remainder (i : Fin k) : Finset ℕ := C i \ common C

theorem common_sub (i : Fin k) : common C ⊆ C i :=
  fun _ hc => (mem_filter.mp hc).2 i

theorem remainder_empty (hk : 2 ≤ k) (c : ℕ) : ∃ i, c ∉ remainder C i := by
  by_contra no
  push Not at no
  have all (i) : c ∈ C i := (mem_sdiff.mp (no i)).1
  let j : Fin k := ⟨0, by omega⟩
  exact (mem_sdiff.mp (no j)).2 (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨j, mem_univ _, all j⟩, all⟩)

/-- The full Theorem 1. No matching, numbering, assignment of rows or interior
coloring is assumed. Row palettes may overlap, as may column palettes. -/
theorem rectangle (hk : 2 ≤ k) (sizeU : ∀ b, (U b).card = h)
    (sizeC : ∀ i, (C i).card + h = k) (apart : ∀ b i, Disjoint (U b) (C i))
    (many : h + (common C).card ≤ (names (remainder C) x).card) :
    ∃ w : Cell k → ℕ, Proper w ∧ ∀ e, w e ∈ U e.1 ∪ C e.2 ∧ w e ≠ x e.2 := by
  let Q := fun b => U b ∪ common C
  let r := h + (common C).card
  have lenQ (b) : (Q b).card = r := by
    have disj : Disjoint (U b) (common C) :=
      Disjoint.mono_right (common_sub C ⟨0, by omega⟩) (apart b _)
    rw [show Q b = U b ∪ common C from rfl, card_union_of_disjoint disj, sizeU]
  have lenE (i) : (remainder C i).card + r = k := by
    have le := card_le_card (common_sub C i)
    have s := sizeC i
    unfold remainder r
    rw [card_sdiff_of_subset (common_sub C i)]
    omega
  have disj (b i) : Disjoint (Q b) (remainder C i) := by
    rw [disjoint_left]
    intro c hc hm
    obtain ⟨hC, hN⟩ := mem_sdiff.mp hm
    rcases mem_union.mp hc with hU|hT
    · exact disjoint_left.mp (apart b i) hU hC
    · exact hN hT
  obtain ⟨w, hw, aw⟩ := normalized (remainder C) x Q hk lenQ lenE
    (remainder_empty C hk) disj many
  refine ⟨w, hw, fun e => ⟨mem_union.mpr ?_, (aw e).2⟩⟩
  rcases mem_union.mp (aw e).1 with hQ|hE
  · rcases mem_union.mp hQ with hU|hT
    · exact Or.inl hU
    · exact Or.inr (common_sub C e.2 hT)
  · exact Or.inr (mem_sdiff.mp hE).1

#print axioms injective
#print axioms initial_segment
#print axioms missing
#print axioms arrange
#print axioms fill
#print axioms normalized
#print axioms rectangle

end U3DiffOverlap.Rectangle
~~~

## 8　[LECC_U3_DIFF_SHRINK.lean](LECC_U3_DIFF_SHRINK.lean)

SHA256 

~~~text
BA4AB9EA77B8118A15AE1D1C1203C9F41540FD7CCE02C3D141C918F98DA1CD89
~~~

~~~text
'U3DiffOverlap.Shrink.fit_inner' depends on axioms: [propext, Quot.sound]
'U3DiffOverlap.Shrink.ordinary_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Shrink.pad' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Shrink.extend_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Shrink.internal_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Shrink.cut_enough' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Shrink.strict_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'U3DiffOverlap.Shrink.removed' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

~~~lean
import LECC_U3_DIFF_RECTANGLE
import LECC_STAR_PORTS

/-!
Strict reduction of a K_(k-1,k) fragment with arbitrary overlapping row sets.
An injection σ labels the columns that actually have an exterior arm.
The ordinary arm colors need not be given as a separate injection.
-/
namespace U3DiffOverlap.Shrink

open Finset LECC.Ports
open U3DiffOverlap.Rectangle

variable {k h r : ℕ} {I V D : Type}

abbrev Node (k : ℕ) := Fin (k-1) ⊕ Fin k

def edge (e : Cell k) : Sym2 (Node k) := s(Sum.inl e.1, Sum.inr e.2)

def attach (σ : I → Fin k) (i : I) : Node k := Sum.inr (σ i)

/-- The original port colors are respected. -/
theorem fit_inner (σ : I → Fin k) (inj : Function.Injective σ)
    (x : I → ℕ) (w : Cell k → ℕ) (proper : Rectangle.Proper w)
    (avoid : ∀ i e, σ i = e.2 → w e ≠ x i) : Fits edge (attach σ) x w := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b ⟨ne, v, ha, hb⟩ eq
    apply ne
    apply proper _ _ _ eq
    cases v with
    | inl b =>
      simp [edge] at ha hb
      exact Or.inl (ha.symm.trans hb)
    | inr i =>
      simp [edge] at ha hb
      exact Or.inr (ha.symm.trans hb)
  · exact fun _ _ ne eq => (ne (inj (Sum.inr.inj eq))).elim
  · intro i e mem
    simp [edge, attach] at mem
    exact (avoid i e mem).symm

/-- All internal rows use the whole ordinary palette. Each color therefore
misses exactly one column and can occur on at most one actual arm. -/
theorem ordinary_distinct (g : D → Sym2 V) (o : I → V) (σ : I → Fin k)
    (inj : Function.Injective σ)
    (s : (D ⊕ I) ⊕ Cell k → ℕ) (hr : LECC.General.Proper (join g o edge (attach σ)) s)
    (bd : ∀ e, s e < k) : Function.Injective (fun i => s (.inl (.inr i))) := by
  let A := fun (b : Fin (k-1)) (i : Fin k) => s (.inr (b,i))
  have row (b) : Function.Injective (A b) := by
    intro i j eq
    by_contra ne
    exact hr (.inr (b,i)) (.inr (b,j))
      ⟨by simpa using ne, Sum.inr (Sum.inl b), by simp [join,edge],
        by simp [join,edge]⟩ eq
  have col (i) : Function.Injective (fun b => A b i) := by
    intro b c eq
    by_contra ne
    exact hr (.inr (b,i)) (.inr (c,i))
      ⟨by simpa using ne, Sum.inr (Sum.inr i), by simp [join,edge],
        by simp [join,edge]⟩ eq
  have forbid (b) (i) : A b (σ i) ≠ s (.inl (.inr i)) := by
    exact hr (.inr (b,σ i)) (.inl (.inr i)) ⟨by simp, Sum.inr (Sum.inr (σ i)),
      by simp [join,edge], by simp [join,attach]⟩
  have full (b) : (univ.image (A b)) = range k := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨t, _, rfl⟩ := mem_image.mp hc
      exact mem_range.mpr (bd _)
    · rw [card_image_of_injective _ (row b), card_univ, Fintype.card_fin, card_range]
  intro i j same
  let a := s (.inl (.inr i))
  have hit (b) : ∃ t, A b t = a := by
    have hm : a ∈ univ.image (A b) := by
      rw [full]
      exact mem_range.mpr (bd _)
    obtain ⟨t, _, ht⟩ := mem_image.mp hm
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice hit
  have htInj : Function.Injective t := by
    intro b c eq
    apply col (t b)
    exact (ht b).trans ((eq.symm ▸ ht c).symm)
  have all : (univ.image t) = univ.erase (σ i) := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨b, _, rfl⟩ := mem_image.mp hp
      exact mem_erase.mpr ⟨fun eq => forbid b i (eq ▸ ht b), mem_univ _⟩
    · rw [card_image_of_injective _ htInj, card_erase_of_mem (mem_univ _),
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  apply inj
  by_contra ne
  have hm : σ j ∈ univ.image t := by
    rw [all]
    exact mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩
  obtain ⟨b, _, eq⟩ := mem_image.mp hm
  exact forbid b j ((show A b (σ j) = a from eq ▸ ht b).trans same)

variable [Fintype I]

/-- Fill missing ports by distinct, entirely new names. The full list of ports is
needed only temporarily, to apply the rectangle theorem. -/
theorem pad (σ : I → Fin k) (inj : Function.Injective σ)
    (E : Fin k → Finset ℕ) (P : I → Finset ℕ) (x : I → ℕ) :
    ∃ y : Fin k → ℕ, (∀ i, y (σ i) = x i) ∧
      score (fun i => P i \ E (σ i)) x + (k - Fintype.card I) ≤ (names E y).card := by
  classical
  let T := (univ.biUnion E) ∪ (univ.image x)
  let M := T.sup id
  let fresh := fun j : Fin k => M + 1 + j.val
  have fresh_inj : Function.Injective fresh := by
    intro a b eq
    unfold fresh at eq
    exact Fin.ext (by omega)
  have new (j) : fresh j ∉ T := by
    intro mem
    have le : fresh j ≤ M := le_sup (f := id) mem
    unfold fresh at le
    omega
  let y := Function.extend σ x fresh
  have on (i) : y (σ i) = x i := inj.extend_apply x fresh i
  let absent := (univ.image σ)ᶜ
  have off (j) (hj : j ∈ absent) : y j = fresh j := by
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact mem_compl.mp hj (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  let A := (univ.filter (fun i => x i ∈ P i \ E (σ i))).image x
  let B := absent.image fresh
  have seen : A ⊆ univ.image x := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro c ha hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact new j (mem_union.mpr (Or.inr (seen ha)))
  have sub : A ∪ B ⊆ names E y := by
    intro c hc
    rcases mem_union.mp hc with ha|hb
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have miss := (mem_sdiff.mp (mem_filter.mp hi).2).2
      exact mem_image.mpr ⟨σ i, mem_filter.mpr ⟨mem_univ _, by rw [on]; exact miss⟩, on i⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      have miss : y j ∉ E j := by
        rw [off j hj]
        exact fun hm => new j (mem_union.mpr (Or.inl
          (mem_biUnion.mpr ⟨j, mem_univ _, hm⟩)))
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, miss⟩, off j hj⟩
  have le := card_le_card sub
  have cnt : B.card = k - Fintype.card I := by
    unfold B absent
    rw [card_image_of_injective _ fresh_inj, card_compl, Fintype.card_fin,
      card_image_of_injective _ inj, card_univ]
  rw [card_union_of_disjoint disj, cnt] at le
  exact ⟨y, on, le⟩

def cut (σ : I → Fin k) (E : Fin k → Finset ℕ) (P : I → Finset ℕ)
    (r : ℕ) (i : I) : Finset ℕ :=
  if r ≤ k - Fintype.card I then P i else P i \ E (σ i)

/-- Exactly the score hypothesis used by LECC.Ports.strict. -/
theorem extend_score (σ : I → Fin k) (inj : Function.Injective σ)
    (E : Fin k → Finset ℕ) (P : I → Finset ℕ) (x : I → ℕ)
    (good : r - (k - Fintype.card I) ≤ score (cut σ E P r) x) :
    ∃ y : Fin k → ℕ, (∀ i, y (σ i) = x i) ∧ r ≤ (names E y).card := by
  obtain ⟨y, on, le⟩ := pad σ inj E P x
  refine ⟨y, on, ?_⟩
  by_cases few : r ≤ k - Fintype.card I
  · omega
  · have eq : cut σ E P r = fun i => P i \ E (σ i) := by
      funext i
      rw [cut, ite_eq_right few]
    rw [eq] at good
    omega

theorem internal_test (hk : 2 ≤ k) (σ : I → Fin k) (inj : Function.Injective σ)
    (P : I → Finset ℕ) (J : Cell k → Finset ℕ)
    (U : Fin (k-1) → Finset ℕ) (C : Fin k → Finset ℕ)
    (sizeU : ∀ b, (U b).card = h) (sizeC : ∀ i, (C i).card + h = k)
    (apart : ∀ b i, Disjoint (U b) (C i))
    (inc : ∀ e, U e.1 ∪ C e.2 ⊆ J e) :
    Extends edge (attach σ) P J (cut σ (remainder C) P (h + (common C).card))
      (h + (common C).card - (k - Fintype.card I)) := by
  intro x _ good
  obtain ⟨y, on, many⟩ := extend_score σ inj (remainder C) P x good
  obtain ⟨w, hw, aw⟩ := rectangle y U C hk sizeU sizeC apart many
  refine ⟨w, fit_inner σ inj x w hw ?_, fun e => inc e (aw e).1⟩
  intro i e eq
  rw [← on i, eq]
  exact (aw e).2

theorem cut_enough (σ : I → Fin k) (inj : Function.Injective σ)
    (E : Fin k → Finset ℕ) (P : I → Finset ℕ)
    (room : ∀ i, (E i).card + r = k) (ports : ∀ i, k ≤ (P i).card) (i : I) :
    k ≤ (cut σ E P r i).card + (Fintype.card I - (r - (k - Fintype.card I))) := by
  have d := Fintype.card_le_of_injective σ inj
  rw [Fintype.card_fin] at d
  have cap := ports i
  unfold cut
  split
  · omega
  · have le := card_le_card_sdiff_add_card (s := P i) (t := E (σ i))
    have eq := room (σ i)
    omega

variable [Fintype D]

/-- One genuine application of the smaller-edge hypothesis, for any outside graph,
arbitrary shared exterior endpoints, and any subset of the k columns used as ports. -/
theorem strict_reduction (hk : 2 ≤ k)
    (g : D → Sym2 V) (nl : ∀ e, ¬(g e).IsDiag)
    (o : I → V) (σ : I → Fin k) (inj : Function.Injective σ)
    (smaller : Smaller k (Fintype.card ((D ⊕ I) ⊕ Cell k)))
    (s : (D ⊕ I) ⊕ Cell k → ℕ)
    (hr : LECC.General.Proper (join g o edge (attach σ)) s) (bd : ∀ e, s e < k)
    (L : D → Finset ℕ) (P : I → Finset ℕ) (J : Cell k → Finset ℕ)
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (U : Fin (k-1) → Finset ℕ) (C : Fin k → Finset ℕ)
    (sizeU : ∀ b, (U b).card = h) (sizeC : ∀ i, (C i).card + h = k)
    (apart : ∀ b i, Disjoint (U b) (C i))
    (inc : ∀ e, U e.1 ∪ C e.2 ⊆ J e) :
    ∃ c, LECC.General.Proper (join g o edge (attach σ)) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  have : Nonempty (Cell k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let r := h + (common C).card
  have room (i) : (remainder C i).card + r = k := by
    have le := card_le_card (common_sub C i)
    have eq := sizeC i
    unfold remainder r
    rw [card_sdiff_of_subset (common_sub C i)]
    omega
  have inside := internal_test hk σ inj P J U C sizeU sizeC apart inc
  have ord := ordinary_distinct g o σ inj s hr bd
  refine LECC.Ports.strict smaller nl hr bd ord large ports inside ?_ ?_
    (cut_enough σ inj (remainder C) P room ports)
  · intro i
    unfold cut
    split
    · exact Subset.rfl
    · exact sdiff_subset
  · have bound := room ⟨0, by omega⟩
    unfold r at bound
    omega

theorem removed (k : ℕ) (D I : Type) [Fintype D] [Fintype I] :
    Fintype.card ((D ⊕ I) ⊕ Cell k) = Fintype.card (D ⊕ I) + (k-1)*k := by
  simp [Cell, Fintype.card_sum, Fintype.card_prod]

#print axioms fit_inner
#print axioms ordinary_distinct
#print axioms pad
#print axioms extend_score
#print axioms internal_test
#print axioms cut_enough
#print axioms strict_reduction
#print axioms removed

end U3DiffOverlap.Shrink
~~~

## 9　[LECC_U3_DIFF_OVERLAP.py](LECC_U3_DIFF_OVERLAP.py)

SHA256 

~~~text
4E6D763E698A54CEE1BC3BA99A3E033CBC0F166A530547E2D7335BED1F8A2E33
~~~

~~~python
"""Reproducible construction from LECC_U3_DIFF_OVERLAP.md.
Python 3.11+, standard library.  All actual colors are nonnegative integers.
Tests use assertions.  Run without -O.
"""
from collections import Counter, deque
from random import Random


def incidence(kept, d, counts):
    """Edge-color the bipartite graph joining columns to symbols in d colors."""
    ports = {}
    by_vertex = {}
    palette = set(range(d))

    def endpoints(e):
        i, v = e
        return ((0, i), (1, v))

    def put(e, t):
        assert e not in ports
        ports[e] = t
        for u in endpoints(e):
            assert t not in by_vertex[u]
            by_vertex[u][t] = e

    for i, col in enumerate(kept):
        assert len(col) == d
        for v in sorted(col):
            edge = (i, v)
            x, y = endpoints(edge)
            missing_x = palette - by_vertex.setdefault(x, {}).keys()
            missing_y = palette - by_vertex.setdefault(y, {}).keys()
            if missing_x & missing_y:
                a = min(missing_x & missing_y)
            else:
                a, b = min(missing_x), min(missing_y)
                # Swap the alternating path through the column x.
                u, t, path = x, b, []
                while t in by_vertex[u]:
                    e = by_vertex[u][t]
                    path.append((e, t))
                    p, r = endpoints(e)
                    u = r if u == p else p
                    assert u != y and len(path) <= len(ports)
                    t = a + b - t
                for e, t in path:
                    del ports[e]
                    for w in endpoints(e):
                        del by_vertex[w][t]
                for e, t in path:
                    put(e, a + b - t)
                a = b
                counts["incidence_swaps"] += 1
            put(edge, a)
    table = {(row, i): val for (i, val), row in ports.items()}
    assert len(table) == len(ports) == len(kept) * d
    for row in palette:
        assert len({table[row, i] for i in range(len(kept))}) == len(kept)
    for i, col in enumerate(kept):
        assert {table[row, i] for row in palette} == col
    return table


def stable(label, edges):
    """Rows prefer smaller labels, columns prefer larger labels."""
    wish = {}
    for e in sorted(edges, key=lambda f: -label[f]):
        wish.setdefault(e[0], []).append(e)
    free = deque(sorted(wish))
    cols = {}
    while free:
        b = free.popleft()
        while wish[b]:
            e = wish[b].pop()
            i = e[1]
            old = cols.get(i)
            if old is None or label[e] > label[old]:
                if old is not None:
                    free.append(old[0])
                cols[i] = e
                break
    rows = {e[0]: e for e in cols.values()}
    assert len(rows) == len(cols)
    for e in set(edges) - set(cols.values()):
        b, i = e
        assert ((b in rows and label[rows[b]] < label[e])
                or (i in cols and label[cols[i]] > label[e]))
    return rows, cols


def avoid(q, label, lists, veto, selected, counts):
    """Construct Theorem 2, including the stated varying-list extension."""
    assert q >= 1 and len(set(selected)) == len(selected) == q - 1
    row_edge = {(b, s): (b, i) for (b, i), s in label.items()}
    col_edge = {(i, s): (b, i) for (b, i), s in label.items()}
    assert len(row_edge) == len(col_edge) == len(label)
    for e, s in label.items():
        assert 1 <= s <= q and len(lists[e]) == q
        for t, c in enumerate(selected, 1):
            w = row_edge.get((e[0], t))
            if t < s and c in lists[e] and w is not None:
                assert c in lists[w]
    for i, x in veto.items():
        g = selected.index(x) + 1 if x in selected else q
        assert (i, g) not in col_edge

    result, stages = {}, {}
    pending = set(label)
    for t, c in enumerate(selected, 1):
        active = {e for e in pending if label[e] <= t
                  and c in lists[e] and veto.get(e[1]) != c}
        rows, cols = stable(label, active)
        stages[t] = rows, cols
        for e in rows.values():
            pending.remove(e)
            result[e] = c
            counts["selected_edges"] += 1

    def preferred(e):
        b, i = e
        s = label[e]
        slots = {(0, t): row_edge.get((b, t)) for t in range(1, s)}
        slots.update({(1, t): col_edge.get((i, t)) for t in range(s + 1, q + 1)})
        assert len(slots) == q - 1
        return slots

    remaining = {}
    above = {}
    for e in sorted(pending):
        b, i = e
        s, original = label[e], lists[e]
        slots, charged = preferred(e), {}
        for t, c in enumerate(selected, 1):
            if c not in original:
                continue
            rows, cols = stages[t]
            if s <= t and veto.get(i) == c:
                slot, w, case = (1, t), None, "column_gap"
            elif s <= t:
                if b in rows and label[rows[b]] < s:
                    w, case = rows[b], "preferred_row"
                    slot = (0, label[w])
                else:
                    w, case = cols[i], "preferred_column"
                    slot = (1, label[w])
            elif b in rows:
                w, case = rows[b], "early_row"
                slot = (0, label[w])
            else:
                slot, w, case = (0, t), None, "row_gap"
            assert slots[slot] == w and slot not in charged
            assert w is None or result[w] == c
            charged[slot] = c
            counts[case] += 1
        if veto.get(i) in original and veto[i] not in selected:
            slot = (1, q)
            assert slots[slot] is None and slot not in charged
            charged[slot] = veto[i]
            counts["last_gap"] += 1
        above[e] = set(slots.values()) & pending
        remaining[e] = original - set(selected) - {veto.get(i)}
        assert len(charged) == len(set(charged.values()))
        assert set(charged.values()) == original - remaining[e]
        assert all(slots[w] not in pending for w in charged)
        assert len(above[e]) < len(remaining[e])
    while pending:
        color = min(remaining[min(pending)])
        active = {e for e in pending if color in remaining[e]}
        rows, _ = stable(label, active)
        assert rows
        for e in rows.values():
            result[e] = color
            pending.remove(e)
            counts["residual_edges"] += 1
        for e in pending:
            remaining[e].discard(color)
            assert len(above[e] & pending) < len(remaining[e])
    assert set(result) == set(label)
    assert all(c in lists[e] and c != veto.get(e[1]) for e, c in result.items())
    for axis in (0, 1):
        assert len({(e[axis], c) for e, c in result.items()}) == len(result)
    return result


def construct(U, C, x, counts=None):
    """Return a (row, column) -> actual color dictionary, given Theorem 1."""
    counts = Counter() if counts is None else counts
    k = len(C)
    assert k >= 2 and len(U) == k - 1 and len(x) == k
    assert all(len(u) + len(c) == k and not u & c for u in U for c in C)
    assert all(min(s, default=0) >= 0 for s in U + C)
    common = set.intersection(*C)
    P, E = [u | common for u in U], [c - common for c in C]
    q = len(P[0])
    veto = {i: a for i, a in enumerate(x) if a not in E[i]}
    names = sorted(set(veto.values()))
    assert len(names) >= q
    selected = names[:max(0, q - 1)]
    index = {c: t for t, c in enumerate(selected, 1)}
    kept = []
    for i, pool in enumerate(E):
        # Ordinary label t has virtual symbol -t.
        col = pool | set(range(-q, 0))
        if i not in veto:
            col.remove(x[i])
        elif q:
            col.remove(-index.get(x[i], q))
        else:
            col.remove(min(col))
        kept.append(col)
    tab = incidence(kept, k - 1, counts)
    label = {e: -a for e, a in tab.items() if a < 0}
    if q:
        lists = {e: P[e[0]] for e in label}
        tab.update(avoid(q, label, lists, veto, selected, counts))
    assert len(tab) == k * (k - 1)
    for (b, i), color in tab.items():
        assert color in U[b] | C[i] and color != x[i]
    for b in range(k - 1):
        assert len({tab[b, i] for i in range(k)}) == k
    for i in range(k):
        assert len({tab[b, i] for b in range(k - 1)}) == k - 1
    counts["boards"] += 1
    counts["board_cells"] += len(tab)
    counts["q_zero"] += int(q == 0)
    counts["q_full"] += int(q == k)
    counts["common_moved"] += int(bool(common))
    counts["repeat_veto"] += int(len(names) < len(veto))
    counts["overlapping_rows"] += int(any(
        u & v and u != v for b, u in enumerate(U) for v in U[:b]))
    return tab


def trial(k, h, rng, counts):
    a = rng.randint(0, k - h)
    q = h + a
    U = [set(rng.sample(range(h + 2), h)) for _ in range(k - 1)]
    common = set(range(100, 100 + a))
    size = k - q
    # First two rows of the incidence graph have disjoint real parts.
    E = [set(range(200, 200 + size)), set(range(200 + size, 200 + 2 * size))]
    E += [set(rng.sample(range(200, 201 + 2 * size), size)) for _ in range(k - 2)]
    C = [e | common for e in E]
    x = rng.sample(sorted(set.union(*U, common) | set(range(400, 400 + k))), q)
    for i in range(q, k):
        x.append(rng.choice(sorted(E[i])) if not x or rng.randrange(2)
                 else rng.choice(x + [500 + i]))
    order = list(range(k))
    rng.shuffle(order)
    return construct(U, [C[i] for i in order], [x[i] for i in order], counts)


def varied(q, rng, counts):
    # Subgraphs of a q-by-q Latin square.  Multiple gaps are allowed.
    label = {(b, i): 1 + (b + i) % q for b in range(q) for i in range(q)
             if rng.randrange(4) != 0}
    selected = list(range(1, q))
    veto = {}
    for i in range(q):
        gaps = sorted(set(range(1, q + 1)) -
                      {s for (b, j), s in label.items() if i == j})
        if gaps:
            t = rng.choice(gaps)
            veto[i] = t if t < q else q + rng.randrange(q)
    lists = {}
    for e, s in sorted(label.items(), key=lambda kv: kv[1]):
        b, i = e
        special = {t for t in selected if rng.randrange(2) and
                   (t >= s or t in lists.get((b, (t - 1 - b) % q), {t}))}
        lists[e] = special | set(rng.sample(range(q, 3 * q), q - len(special)))
    avoid(q, label, lists, veto, selected, counts)
    counts["varying_instances"] += 1


def main():
    assert __debug__
    seed = 20270101
    rng, counts = Random(seed), Counter()
    for k in range(2, 17):
        for h in range(k + 1):
            for _ in range(10):
                trial(k, h, rng, counts)
    for q in range(1, 15):
        for _ in range(48):
            varied(q, rng, counts)
    for case in ("row_gap", "column_gap", "early_row", "preferred_row",
                 "preferred_column", "last_gap", "overlapping_rows", "q_zero",
                 "q_full", "repeat_veto", "common_moved", "incidence_swaps"):
        assert counts[case] > 0
    print("seed", seed)
    for name, value in sorted(counts.items()):
        print(name, value)


if __name__ == "__main__":
    main()
~~~
