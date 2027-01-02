# 短表根的双中心替换与同边数选择

2026-12-31 UTC　[Lean 源码](LECC_U3_CENTERS.lean) · [端口定义及严格少边版本](LECC_U3_TWIN.md) · [短表极小性的范围](LECC_D4_DEPENDENCIES_2026-12-30.md#root) · [末尾含三份完整 Lean 源码](#package)

**结论。** 两片图各自允许普通两端同行。给两片加短表输入中心、全长表输出中心，若异色输入总迫使两输出同色，则得到一个真实短表坏例，边数为两片内部边数之和加四。三色时，若没有超过原来最少边坏例的边数，且两个输入基点各有两条内部关联边，就可在相同最少边数上选到短根的两个邻点均为三度的坏例。下文还给出如何从单端取解推出所需内度。

在线检查　先读取两片内表、两张输入表和两张输出表。  
核定向检查　普通行各自重排，用于保持见证，不假设线图核完美可定向。  
DP 检查　两输出边在同一顶点按全局真色判断是否相等，任意对应不能直接套用。

<a id="two"></a>
## 1　两个中心与四条实边

固定 $k\ge3$。左片 $X$ 为有限连通无自环多重图，含 $h_X$ 条内部边，输入和输出基点为 $a,b$，内表 $L$ 各长 $k$。右片 $Y$ 同样定义，边数 $h_Y$，基点 $u,v$，内表 $M$。两片可以不同，也可为同一片的两份互不相交副本。每片均有普通 $k$ 行正常边染色，可在两基点各加一条私叶边并让这两条边同行。该假设推出 $a\ne b$、$u\ne v$。

$R_X(x,p)$ 意味着一份真实左片内解可同时在 $a$ 避开 $x$、在 $b$ 避开 $p$。端口模型另要求基点重合时端色不同。$R_Y(y,q)$ 同理。设 $S,T$ 是任意两张长 $k-1$ 的表，$P,Q$ 是任意两张长 $k$ 的表。$P,Q$ 可以不同。记 $r$ 为短表根，$w$ 为另一个新点。只添下表四边，不添 $rw$。

| 新边 | 列表 | 选用的普通行 |
|---|---|---|
| $ra$ | $S$ | 0 |
| $ru$ | $T$ | 1 |
| $wb$ | $P$ | 0 |
| $wv$ | $Q$ | 1 |

左片整体换行号，让两口用 0。右片整体换行号令两口用 1。在两个新点分别正常，根 $r$ 度二并空着行 2。两片各由自己的输入臂通到 $r$，另一个中心沿左片输出臂可达。两片内部实边和新增四边分别计数，共 $h_X+h_Y+4$ 条。见 [`net` 至 `connected`](LECC_U3_CENTERS.lean#L24-L73)、[`ordinary`](LECC_U3_CENTERS.lean#L164-L180)。

<a id="criterion"></a>
## 2　真实无解的充要条件

新图无列表解当且仅当下式成立。Lean 中的名字为 [`Collide`](LECC_U3_CENTERS.lean#L183-L197)。

$
\forall x\in S,\ y\in T,\ p\in P,\ q\in Q,\qquad
x\ne y\ \land R_X(x,p)\land R_Y(y,q)
\ \Longrightarrow\ p=q .
$

一份新图解会在 $r$ 给出 $x\ne y$，在 $w$ 给出 $p\ne q$，限制到两片便违反上式。反之，违反上式的四个颜色各有一份对应的左、右内解。两片实边互不相交，将这两份内解加上四条指定颜色的臂就是新图解。[`solve_iff`](LECC_U3_CENTERS.lean#L144-L162) 两向均从实际边染色读回。这个等价不需要普通行或极小性。

[`bad`](LECC_U3_CENTERS.lean#L371-L391) 将普通行、真解、表长、无自环、连通、根度二和精确边数全部放在同一个新图上。若上游只给出两片抽象关系，必须先证明它们描述真实内解。这里只需要每个真实内解都满足式中的限制，允许以包含所有真解的上界来证明该限制。

<a id="reselect"></a>
## 3　等边数怎样改选反例

`Small 3 n` 表示每个严格少于 $n$ 条边的连通三列表短根实例都可染，根必须正度且普通缺行。上游若取了最少边坏例，$n$ 即其边数。不能从这条假设直接给边数为 $n$ 的新图取解。

假设第二节条件成立，且 $h_X+h_Y+4\le n$。由 [`BadAt.lower`](LECC_U3_CENTERS.lean#L404-L416)，若边数严格较少就得矛盾，故

$h_X+h_Y+4=n.$

若 $a$ 在左片已有两条不同关联实边，则 $a$ 在新图至少三度，普通三行又给出上界三。同理，$u$ 也恰为三度。$a,u$ 分属两片，互不相同，且它们恰好是新根的全部邻点。平行边按实边计。[`fullThree`](LECC_U3_CENTERS.lean#L393-L402) 核对了这个结论。

[`reselect`](LECC_U3_CENTERS.lean#L419-L435) 合并为三个结论，分别是边数等于 $n$、同一新图为 $n$ 边短根坏例、同一根有两个不同的三度邻点。因此在并列最少边坏例中最大化满度根邻点数时，凡能完成这里替换的原坏例都不必保留二度根邻点。没有推出所有并列最少边坏例的根邻点自动满度，也未继承其他附加极值条件。

<a id="degree"></a>
## 4　如何消去输入点内度假设

这里可用任意 $k\ge3$。除第一、二节条件外，只需右片每个短表输入和左片每个全长输出各自有见证。

$
\begin{aligned}
 &\forall y\in T,\ \exists q\in Q,\ R_Y(y,q),\\
 &\forall p\in P,\ \exists z,\ R_X(z,p).
\end{aligned}
$

第二行的 $z$ **不要求属于 $S$**。各行、各颜色的见证都可以不同。

对每个 $x\in S$，在 $T$ 中取一个不同的 $y$，再取第一行给出的 $q$，记为 $f(x)$。由第二节条件，任何 $p\in P$ 满足 $R_X(x,p)$ 都有 $p=f(x)$。因为 $|S|=k-1<k=|P|$，可选 $p_0\in P\setminus f(S)$。第二行给出一份左片内解，在 $b$ 避开 $p_0$。若这份解在 $a$ 避开任何 $x\in S$，由 $a\ne b$ 可把输入换成 $x$ 而保留输出 $p_0$，违反 $p_0\notin f(S)$。故**同一份真实内解在 $a$ 同时占完 $S$**，由普通缺行又知内度至多 $k-1$，所以恰为 $k-1$。见 [`Collide.forces`、`cover` 与 `Collide.inputDegree`](LECC_U3_CENTERS.lean#L246-L300)。

反向使用左右互换的两个条件可得 $u$ 的内度也为 $k-1$。三色时 [`Collide.twoInputs`](LECC_U3_CENTERS.lean#L308-L322) 正好交出 `reselect` 所需的两份 `Two`。在极小反例应用中，这些单端见证各自可由严格小片的单点避色取得，再在另一基点剩下的完整 $k$ 元表中选一项。此处单端见证作为明列假设，未给同一解附加另一项任意避色要求。

<a id="scope"></a>
## 5　接口、旧稿及复查

所有新声明位于 `LECC.Twin.Centers`。输入顺序如下。

```text
hit.twoInputs r₁ r₂ sz tz ps qs in₁ in₂ out₁ out₂
reselect sm budget ng nh cg ch r₁ r₂ l r sz tz ps qs hit lg rh
```

`sm` 是上游严格小图权限，`budget` 是边数上界。`ng nh` 为无自环，`cg ch` 是从输入基点出发的连通，`r₁ r₂` 是普通同行见证。`l r` 是内表大小，`sz tz ps qs` 分别指四张表 $S,T,P,Q$ 的大小。`hit` 为第二节条件，`lg rh` 是 `Two g a` 与 `Two h u`。`in₁ in₂` 对应各片输入有见证，`out₁ out₂` 对应各片输出有见证。[`linked`](LECC_U3_CENTERS.lean#L200-L221) 另将顶点连通转为任意非平凡实边割两侧有相邻边。

旧稿 [P0 第 671–682 行](../A53/P0_FIRST_OBSTRUCTION.md#L671-L682) 使用三份同片接到两个中心或在一串两端另加短边。[Goel 的双中心检验](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L479-L496) 在相同全表的 $k$ 份副本上，用固定 $k$ 的 LECC 推出完美匹配。此处使用两片、一个短表中心和一个全表中心，按 $h_X+h_Y+4$ 的实际边数与上游极小性比较。若用一条共享输出边并要求至少一片普通异行，见 [`LECC.Twin.mixed`](LECC_U3_TWIN.md#mixed)。

本轮沿用[同批文献与代码核查](LECC_U3_TWIN.md#sources)，补查 arXiv 两种拼法加双中心、强制输出、缺度、短表与单点指定色，复核 Palomar 两拼写修订 4680、Goel 原文及 Goldbach 两份根星和连接源码、OMA 题面。未发现可直接完成一般静态 LECC 的已核实证明。此模块没有证明每个极小坏例都必能提供所需两片和第二节条件。

<a id="package"></a>
## 6　复核包

以下三份 Lean 文件使用 Lean 4.35.0 及同版 Mathlib。将代码块按标题文件名保存到同一目录，在有 Mathlib 的 Lean 环境把该目录加入 `LEAN_PATH`，依次编译。复编使用空项目输出目录，启用警告即错误。本模块 25 条公理打印只涉及 `propext`、`Classical.choice`、`Quot.sound` 的子集。

```text
lean -DwarningAsError=true -o GeneralListEdgeColoringSpec.olean GeneralListEdgeColoringSpec.lean
lean -DwarningAsError=true -o LECC_U3_TWIN.olean LECC_U3_TWIN.lean
lean -DwarningAsError=true -o LECC_U3_CENTERS.olean LECC_U3_CENTERS.lean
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

### LECC_U3_TWIN.lean

```lean
import GeneralListEdgeColoringSpec
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic

/-!
# A short root and a shared output on two connected fragments

Edges, including parallel edges, have identities. The two ordinary port
colours need to differ on at least one side. The fragments can have
different graphs, internal lists and input lists. A strict edge bound
suffices, with no assumption on a disconnected unrooted component.
-/

open LECC.General Finset
namespace LECC.Twin

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {k n i j z w x y q : ℕ}
  {L : E → Finset ℕ} {M : D → Finset ℕ} {S T Q : Finset ℕ}

/-- Every property that holds at the base and propagates along edges
holds on the whole vertex set. -/
def ConnectedAt (g : E → Sym2 V) (p : V) : Prop :=
  ∀ P : V → Prop, P p → (∀ e r t, r ∈ g e → t ∈ g e → P r → P t) → ∀ t, P t

/-- The smaller-instance hypothesis only concerns connected instances.
The marked root is incident to an edge and misses an ordinary colour. -/
def Small (k n : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E], Fintype.card E < n →
    ∀ (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ p, ConnectedAt g p → (∃ e, p ∈ g e) →
    ∀ s : E → ℕ, Proper g s → (∀ e, s e < k) →
    (∃ j < k, ∀ e, p ∈ g e → s e ≠ j) →
    ∀ L : E → Finset ℕ, (∀ e, p ∈ g e → (L e).card = k - 1) →
      (∀ e, p ∉ g e → (L e).card = k) →
      ∃ c, Proper g c ∧ ∀ e, c e ∈ L e

/-- Attaching two leaf edges of colours x, q to bases a, b is proper. -/
def Fits (g : E → Sym2 V) (a b : V) (c : E → ℕ) (x q : ℕ) : Prop :=
  Proper g c ∧ (∀ e, a ∈ g e → c e ≠ x) ∧ (∀ e, b ∈ g e → c e ≠ q) ∧
  (a = b → x ≠ q)

def Rows (g : E → Sym2 V) (a b : V) (k x q : ℕ) : Prop :=
  x < k ∧ q < k ∧ ∃ s, Fits g a b s x q ∧ ∀ e, s e < k

def Realizes (g : E → Sym2 V) (a b : V) (L : E → Finset ℕ) (x q : ℕ) : Prop :=
  ∃ c, Fits g a b c x q ∧ ∀ e, c e ∈ L e

abbrev Vertex (V W : Type) := Option (V ⊕ W)
abbrev Edge (E D : Type) := (E ⊕ D) ⊕ Option Bool

def net (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W) :
    Edge E D → Sym2 (Vertex V W)
  | .inl (.inl e) => (g e).map (fun r => some (.inl r))
  | .inl (.inr d) => (h d).map (fun t => some (.inr t))
  | .inr (some false) => s(none,some (.inl a))
  | .inr (some true) => s(none,some (.inr u))
  | .inr none => s(some (.inl b),some (.inr v))

def pack {A : Type} (l : E → A) (r : D → A) (x y q : A) : Edge E D → A
  | .inl (.inl e) => l e
  | .inl (.inr d) => r d
  | .inr (some false) => x
  | .inr (some true) => y
  | .inr none => q

theorem card [Fintype E] [Fintype D] :
    Fintype.card (Edge E D) = Fintype.card E + Fintype.card D + 3 := by
  simp [Edge]

theorem loopFree (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  rintro ((e | d) | (_ | (_ | _)))
  · exact fun he => ng e ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Option.some.inj eq))).mp he)
  · exact fun hd => nh d ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Option.some.inj eq))).mp hd)
  all_goals simp [net,Sym2.mk_isDiag_iff]

theorem connected (hg : ConnectedAt g a) (hh : ConnectedAt h u) :
    ConnectedAt (net g a b h u v) none := by
  intro P root step
  have left : P (some (.inl a)) :=
    step (.inr (some false)) none _ (by simp [net]) (by simp [net]) root
  have right : P (some (.inr u)) :=
    step (.inr (some true)) none _ (by simp [net]) (by simp [net]) root
  rintro (_ | (t | r))
  · exact root
  · apply hg (fun s => P (some (.inl s))) left _ t
    intro e r s hr hs
    exact step (.inl (.inl e)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)
  · apply hh (fun s => P (some (.inr s))) right _ r
    intro d r s hr hs
    exact step (.inl (.inr d)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)

theorem glued {l : E → ℕ} {r : D → ℕ} (hl : Fits g a b l x q)
    (hr : Fits h u v r y q) (xy : x ≠ y) :
    Proper (net g a b h u v) (pack l r x y q) := by
  obtain ⟨pl,la,lb,lab⟩ := hl
  obtain ⟨pr,ru,rv,ruv⟩ := hr
  rintro e f ⟨ne,(_ | (t | s)),he,hf⟩
  · rcases e with ((e | d) | (_ | (_ | _))) <;>
      rcases f with ((f | j) | (_ | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact xy
    · exact xy.symm
  · rcases e with ((e | d) | (_ | (_ | _))) <;>
      rcases f with ((f | j) | (_ | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pl e f ⟨ne,t,he,hf⟩
    · exact lb e (hf ▸ he)
    · exact la e (hf ▸ he)
    · exact (lb f (he ▸ hf)).symm
    · exact (lab (hf.symm.trans he)).symm
    · exact (la f (he ▸ hf)).symm
    · exact lab (he.symm.trans hf)
  · rcases e with ((e | d) | (_ | (_ | _))) <;>
      rcases f with ((f | j) | (_ | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pr d j ⟨ne,s,he,hf⟩
    · exact rv d (hf ▸ he)
    · exact ru d (hf ▸ he)
    · exact (rv j (he ▸ hf)).symm
    · exact (ruv (hf.symm.trans he)).symm
    · exact (ru j (he ▸ hf)).symm
    · exact ruv (he.symm.trans hf)

theorem read {c : Edge E D → ℕ} (pc : Proper (net g a b h u v) c) :
    c (.inr (some false)) ≠ c (.inr (some true)) ∧
    Fits g a b (fun e => c (.inl (.inl e))) (c (.inr (some false))) (c (.inr none)) ∧
    Fits h u v (fun d => c (.inl (.inr d))) (c (.inr (some true))) (c (.inr none)) := by
  refine ⟨pc _ _ ⟨by simp, none, by simp [net], by simp [net]⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rintro e f ⟨ne,t,he,hf⟩
    exact pc _ _ ⟨by simpa using ne, some (.inl t),
      Sym2.mem_map.mpr ⟨t,he,rfl⟩,Sym2.mem_map.mpr ⟨t,hf,rfl⟩⟩
  · intro e he
    exact pc _ _ ⟨by simp,some (.inl a),Sym2.mem_map.mpr ⟨a,he,rfl⟩, by simp [net]⟩
  · intro e he
    exact pc _ _ ⟨by simp,some (.inl b),Sym2.mem_map.mpr ⟨b,he,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,some (.inl a),by simp [net],by simp [net]⟩
  · rintro d j ⟨ne,t,hd,hj⟩
    exact pc _ _ ⟨by simpa using ne,some (.inr t),
      Sym2.mem_map.mpr ⟨t,hd,rfl⟩,Sym2.mem_map.mpr ⟨t,hj,rfl⟩⟩
  · intro d hd
    exact pc _ _ ⟨by simp,some (.inr u),Sym2.mem_map.mpr ⟨u,hd,rfl⟩, by simp [net]⟩
  · intro d hd
    exact pc _ _ ⟨by simp,some (.inr v),Sym2.mem_map.mpr ⟨v,hd,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,some (.inr u),by simp [net],by simp [net]⟩

theorem atRoot (f : Edge E D) :
    none ∈ net g a b h u v f ↔
      f = .inr (some false) ∨ f = .inr (some true) := by
  rcases f with ((e | d) | (_ | (_ | _))) <;> simp [net,Sym2.mem_map]

/-- This specification works before any induction assumption. In
particular if every jointly admissible output forces equal inputs, the
actual joined graph is not colourable from the displayed lists. -/
theorem solve_iff :
    (∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M S T Q e) ↔
    ∃ x ∈ S, ∃ y ∈ T, ∃ q ∈ Q,
      x ≠ y ∧ Realizes g a b L x q ∧ Realizes h u v M y q := by
  constructor
  · rintro ⟨c,ok,mem⟩
    obtain ⟨xy,left,right⟩ := read ok
    exact ⟨_,mem (.inr (some false)),_,mem (.inr (some true)),_,mem (.inr none),
      xy,⟨_,left,fun e => mem (.inl (.inl e))⟩,⟨_,right,fun d => mem (.inl (.inr d))⟩⟩
  · rintro ⟨x,hx,y,hy,q,hq,ne,⟨l,hl,ml⟩,⟨r,hr,mr⟩⟩
    refine ⟨pack l r x y q, glued hl hr ne,?_⟩
    rintro ((e | d) | (_ | (_ | _)))
    · exact ml e
    · exact mr d
    · exact hq
    · exact hx
    · exact hy

theorem Rows.swap (ord : Rows g a b k x q) (hi : i < k) (hj : j < k) :
    Rows g a b k (Equiv.swap i j x) (Equiv.swap i j q) := by
  obtain ⟨hx,hq,c,⟨ok,left,right,both⟩,bd⟩ := ord
  have maps (t : ℕ) (ht : t < k) : Equiv.swap i j t < k := by
    simp only [Equiv.swap_apply_def]
    split
    · exact hj
    split
    · exact hi
    exact ht
  have inj := (Equiv.swap i j).injective
  exact ⟨maps x hx,maps q hq,(fun e => Equiv.swap i j (c e)),
    ⟨fun e f hadj => inj.ne (ok e f hadj),fun e he => inj.ne (left e he),
      fun e he => inj.ne (right e he),fun he => inj.ne (both he)⟩,
    fun e => maps _ (bd e)⟩

/-- Renumber ordinary colours in one copy, preserving equality type. -/
theorem Rows.align (ord : Rows g a b k x q) (hi : i < k) (hj : j < k)
    (same : x = q ↔ i = j) : Rows g a b k i j := by
  have p := ord.swap ord.2.1 hj
  rw [Equiv.swap_apply_left] at p
  by_cases h : x = q
  · rw [h,Equiv.swap_apply_left] at p
    rw [same.mp h]
    exact p
  have free : Equiv.swap q j x ≠ j := by
    have hn := (Equiv.swap q j).injective.ne h
    rwa [Equiv.swap_apply_left] at hn
  have ne : i ≠ j := fun e => h (same.mpr e)
  have t := p.swap p.1 hi
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne free.symm ne.symm] at t
  exact t

theorem ordinary (three : 3 ≤ k) (r₁ : Rows g a b k i z)
    (r₂ : Rows h u v k j w) (diff : i ≠ z ∨ j ≠ w) :
    ∃ s, Proper (net g a b h u v) s ∧ (∀ f, s f < k) ∧
      (∃ r < k, ∀ f, none ∈ net g a b h u v f → s f ≠ r) := by
  let x := if i = z then 0 else 1
  let y := if j = w then 0 else 2
  have hx : x < k := by unfold x; split <;> omega
  have hy : y < k := by unfold y; split <;> omega
  have hq : 0 < k := by omega
  have ix : i = z ↔ x = 0 := by simp [x]
  have jy : j = w ↔ y = 0 := by simp [y]
  have xy : x ≠ y := by
    unfold x y
    split <;> split <;> omega
  obtain ⟨_,_,l,left,el⟩ := r₁.align hx hq ix
  obtain ⟨_,_,r,right,er⟩ := r₂.align hy hq jy
  have few : ({x,y} : Finset ℕ).card < (range k).card := by
    rw [card_range]
    exact (card_insert_le _ _).trans_lt (by simp; omega)
  obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card few
  simp only [mem_insert,mem_singleton,not_or] at nc
  refine ⟨pack l r x y 0, glued left right xy,?_,c,mem_range.mp hc,?_⟩
  · rintro ((e | d) | (_ | (_ | _)))
    · exact el e
    · exact er d
    · exact hq
    · exact hx
    · exact hy
  · rintro ((e | d) | (_ | (_ | _))) he <;> simp [net,Sym2.mem_map] at he
    · exact Ne.symm nc.1
    · exact Ne.symm nc.2

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

/-- Different fragments and lists are allowed. The new root has precisely
the two short input edges; the single output edge is shared. -/
theorem mixed (three : 3 ≤ k) (sm : Small k n)
    (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b k i z) (r₂ : Rows h u v k j w) (diff : i ≠ z ∨ j ≠ w)
    (l : ∀ e, (L e).card = k) (r : ∀ d, (M d).card = k)
    (sz : S.card = k - 1) (tz : T.card = k - 1) (qz : Q.card = k) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ q ∈ Q,
      x ≠ y ∧ Realizes g a b L x q ∧ Realizes h u v M y q := by
  have count : Fintype.card (Edge E D) < n := by rwa [card]
  obtain ⟨s,hs,bd,miss⟩ := ordinary three r₁ r₂ diff
  have sh : ∀ f, none ∈ net g a b h u v f → (pack L M S T Q f).card = k - 1 := by
    rintro ((e | d) | (_ | (_ | _))) he <;> simp [net,Sym2.mem_map] at he
    · exact sz
    · exact tz
  have lg : ∀ f, none ∉ net g a b h u v f → (pack L M S T Q f).card = k := by
    rintro ((e | d) | (_ | (_ | _))) he <;> simp [net,Sym2.mem_map] at he
    · exact l e
    · exact r d
    · exact qz
  exact solve_iff.mp (sm _ _ count _ (loopFree ng nh)
    none (connected cg ch) ⟨.inr (some false),by simp [net]⟩ s hs bd miss _ sh lg)

/-- On two identical copies some output occurs with two distinct inputs.
The two witnessing internal colourings may differ. -/
theorem overlap (three : 3 ≤ k) (sm : Small k n) (less : 2 * Fintype.card E + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (cg : ConnectedAt g a)
    (ord : Rows g a b k i z) (diff : i ≠ z)
    (l : ∀ e, (L e).card = k) (sz : S.card = k - 1) (qz : Q.card = k) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ q ∈ Q,
      x ≠ y ∧ Realizes g a b L x q ∧ Realizes g a b L y q :=
  mixed three sm (by omega) ng ng cg cg ord ord (.inl diff) l l sz sz qz

theorem bound (three : 3 ≤ k) (sm : Small k n)
    (ng : ∀ e, ¬ (g e).IsDiag) (cg : ConnectedAt g a)
    (ord : Rows g a b k i z) (diff : i ≠ z)
    (l : ∀ e, (L e).card = k) (sz : S.card = k - 1) (qz : Q.card = k)
    (unique : ∀ x ∈ S, ∀ y ∈ S, ∀ q ∈ Q,
      Realizes g a b L x q → Realizes g a b L y q → x = y) :
    n ≤ 2 * Fintype.card E + 3 := by
  apply le_of_not_gt
  intro less
  obtain ⟨x,hx,y,hy,q,hq,ne,h₁,h₂⟩ := overlap three sm less ng cg ord diff l sz qz
  exact ne (unique x hx y hy q hq h₁ h₂)

/-- A common output is blocked if no two distinct inputs can use it
on the two sides. Every finite set of such outputs has size at most k-1. -/
theorem blocked (three : 3 ≤ k) (sm : Small k n)
    (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b k i z) (r₂ : Rows h u v k j w) (diff : i ≠ z ∨ j ≠ w)
    (l : ∀ e, (L e).card = k) (r : ∀ d, (M d).card = k)
    (sz : S.card = k - 1) (tz : T.card = k - 1)
    (deny : ∀ q ∈ Q, ∀ x ∈ S, ∀ y ∈ T,
      Realizes g a b L x q → Realizes h u v M y q → x = y) :
    Q.card < k := by
  apply lt_of_not_ge
  intro big
  obtain ⟨B,sub,cardB⟩ := exists_subset_card_eq big
  obtain ⟨x,hx,y,hy,q,hq,ne,p₁,p₂⟩ :=
    mixed three sm less ng nh cg ch r₁ r₂ diff l r sz tz cardB
  exact ne (deny q (sub hq) x hx y hy p₁ p₂)

/-- The binary input test only examines the two opposite orders. -/
theorem mixedThree {s t : ℕ} (sm : Small 3 n)
    (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b 3 i z) (r₂ : Rows h u v 3 j w) (diff : i ≠ z ∨ j ≠ w)
    (l : ∀ e, (L e).card = 3) (r : ∀ d, (M d).card = 3) (st : s ≠ t)
    (deny : ∀ q ∈ Q,
      (¬ Realizes g a b L s q ∨ ¬ Realizes h u v M t q) ∧
      (¬ Realizes g a b L t q ∨ ¬ Realizes h u v M s q)) :
    Q.card ≤ 2 := by
  have sz : ({s,t} : Finset ℕ).card = 3 - 1 := by simp [st]
  have hit : ∀ q ∈ Q, ∀ x ∈ ({s,t} : Finset ℕ), ∀ y ∈ ({s,t} : Finset ℕ),
      Realizes g a b L x q → Realizes h u v M y q → x = y := by
    intro q hq x hx y hy p₁ p₂
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact ((deny q hq).1.elim (fun no => no p₁) (fun no => no p₂)).elim
    · exact ((deny q hq).2.elim (fun no => no p₁) (fun no => no p₂)).elim
    · rfl
  exact Nat.le_of_lt_succ (blocked le_rfl sm less ng nh cg ch r₁ r₂ diff l r sz sz hit)

#print axioms card
#print axioms loopFree
#print axioms connected
#print axioms glued
#print axioms read
#print axioms atRoot
#print axioms solve_iff
#print axioms Rows.swap
#print axioms Rows.align
#print axioms ordinary
#print axioms mixed
#print axioms overlap
#print axioms bound
#print axioms blocked
#print axioms mixedThree

end LECC.Twin
```

### LECC_U3_CENTERS.lean

```lean
import LECC_U3_TWIN

/-!
# Two centres, with a short root and a separate full-list output centre

Two fragments may have different internal lists and different output
lists. Each permits two equal ordinary port colours. At the new root
the two inputs must differ, and at the second centre the outputs must
also differ. The selected root can have two neighbours of full degree.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Twin.Centers
noncomputable section

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {k n i j x y p q : ℕ}
  {L : E → Finset ℕ} {M : D → Finset ℕ} {S T P Q : Finset ℕ}

abbrev Vertex (V W : Type) := Bool ⊕ (V ⊕ W)
abbrev Edge (E D : Type) := (E ⊕ D) ⊕ (Bool ⊕ Bool)

def net (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W) :
    Edge E D → Sym2 (Vertex V W)
  | .inl (.inl e) => (g e).map (fun r => .inr (.inl r))
  | .inl (.inr d) => (h d).map (fun t => .inr (.inr t))
  | .inr (.inl false) => s(.inl true,.inr (.inl b))
  | .inr (.inl true) => s(.inl true,.inr (.inr v))
  | .inr (.inr false) => s(.inl false,.inr (.inl a))
  | .inr (.inr true) => s(.inl false,.inr (.inr u))

def pack {A : Type} (l : E → A) (r : D → A) (x y p q : A) : Edge E D → A
  | .inl (.inl e) => l e
  | .inl (.inr d) => r d
  | .inr (.inl false) => p
  | .inr (.inl true) => q
  | .inr (.inr false) => x
  | .inr (.inr true) => y

theorem card [Fintype E] [Fintype D] :
    Fintype.card (Edge E D) = Fintype.card E + Fintype.card D + 4 := by
  simp [Edge]

theorem loopFree (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  rintro ((e | d) | ((_ | _) | (_ | _)))
  · exact fun he => ng e ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Sum.inr.inj eq))).mp he)
  · exact fun hd => nh d ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Sum.inr.inj eq))).mp hd)
  all_goals simp [net,Sym2.mk_isDiag_iff]

theorem connected (hg : ConnectedAt g a) (hh : ConnectedAt h u) :
    ConnectedAt (net g a b h u v) (.inl false) := by
  intro A root step
  have left : ∀ t, A (.inr (.inl t)) := by
    apply hg (fun s => A (.inr (.inl s)))
    · exact step (.inr (.inr false)) (.inl false) _ (by simp [net]) (by simp [net]) root
    intro e r s hr hs
    exact step (.inl (.inl e)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)
  rintro ((_ | _) | (t | r))
  · exact root
  · exact step (.inr (.inl false)) _ _ (by simp [net]) (by simp [net]) (left b)
  · exact left t
  · apply hh (fun s => A (.inr (.inr s))) _ _ r
    · exact step (.inr (.inr true)) (.inl false) _ (by simp [net]) (by simp [net]) root
    intro d r s hr hs
    exact step (.inl (.inr d)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)

theorem glued {l : E → ℕ} {r : D → ℕ} (hl : Fits g a b l x p)
    (hr : Fits h u v r y q) (xy : x ≠ y) (pq : p ≠ q) :
    Proper (net g a b h u v) (pack l r x y p q) := by
  obtain ⟨pl,la,lb,lab⟩ := hl
  obtain ⟨pr,ru,rv,ruv⟩ := hr
  rintro e f ⟨ne,((_ | _) | (t | s)),he,hf⟩
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact xy
    · exact xy.symm
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pq
    · exact pq.symm
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pl e f ⟨ne,t,he,hf⟩
    · exact lb e (hf ▸ he)
    · exact la e (hf ▸ he)
    · exact (lb f (he ▸ hf)).symm
    · exact (lab (hf.symm.trans he)).symm
    · exact (la f (he ▸ hf)).symm
    · exact lab (he.symm.trans hf)
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pr d j ⟨ne,s,he,hf⟩
    · exact rv d (hf ▸ he)
    · exact ru d (hf ▸ he)
    · exact (rv j (he ▸ hf)).symm
    · exact (ruv (hf.symm.trans he)).symm
    · exact (ru j (he ▸ hf)).symm
    · exact ruv (he.symm.trans hf)

theorem read {c : Edge E D → ℕ} (pc : Proper (net g a b h u v) c) :
    c (.inr (.inr false)) ≠ c (.inr (.inr true)) ∧
    c (.inr (.inl false)) ≠ c (.inr (.inl true)) ∧
    Fits g a b (fun e => c (.inl (.inl e))) (c (.inr (.inr false))) (c (.inr (.inl false))) ∧
    Fits h u v (fun d => c (.inl (.inr d))) (c (.inr (.inr true))) (c (.inr (.inl true))) := by
  refine ⟨pc _ _ ⟨by simp, .inl false, by simp [net], by simp [net]⟩,
    pc _ _ ⟨by simp, .inl true, by simp [net], by simp [net]⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rintro e f ⟨ne,t,he,hf⟩
    exact pc _ _ ⟨by simpa using ne, .inr (.inl t),
      Sym2.mem_map.mpr ⟨t,he,rfl⟩,Sym2.mem_map.mpr ⟨t,hf,rfl⟩⟩
  · intro e he
    exact pc _ _ ⟨by simp,.inr (.inl a),Sym2.mem_map.mpr ⟨a,he,rfl⟩, by simp [net]⟩
  · intro e he
    exact pc _ _ ⟨by simp,.inr (.inl b),Sym2.mem_map.mpr ⟨b,he,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,.inr (.inl a),by simp [net],by simp [net]⟩
  · rintro d j ⟨ne,t,hd,hj⟩
    exact pc _ _ ⟨by simpa using ne,.inr (.inr t),
      Sym2.mem_map.mpr ⟨t,hd,rfl⟩,Sym2.mem_map.mpr ⟨t,hj,rfl⟩⟩
  · intro d hd
    exact pc _ _ ⟨by simp,.inr (.inr u),Sym2.mem_map.mpr ⟨u,hd,rfl⟩, by simp [net]⟩
  · intro d hd
    exact pc _ _ ⟨by simp,.inr (.inr v),Sym2.mem_map.mpr ⟨v,hd,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,.inr (.inr u),by simp [net],by simp [net]⟩

theorem atRoot (f : Edge E D) :
    Sum.inl false ∈ net g a b h u v f ↔
      f = .inr (.inr false) ∨ f = .inr (.inr true) := by
  rcases f with ((e | d) | ((_ | _) | (_ | _))) <;> simp [net,Sym2.mem_map]

theorem solve_iff :
    (∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M S T P Q e) ↔
    ∃ x ∈ S, ∃ y ∈ T, ∃ p ∈ P, ∃ q ∈ Q,
      x ≠ y ∧ p ≠ q ∧ Realizes g a b L x p ∧ Realizes h u v M y q := by
  constructor
  · rintro ⟨c,ok,mem⟩
    obtain ⟨xy,pq,left,right⟩ := read ok
    exact ⟨_,mem (.inr (.inr false)),_,mem (.inr (.inr true)),
      _,mem (.inr (.inl false)),_,mem (.inr (.inl true)),
      xy,pq,⟨_,left,fun e => mem (.inl (.inl e))⟩,⟨_,right,fun d => mem (.inl (.inr d))⟩⟩
  · rintro ⟨x,hx,y,hy,p,hp,q,hq,xy,pq,⟨l,hl,ml⟩,⟨r,hr,mr⟩⟩
    refine ⟨pack l r x y p q, glued hl hr xy pq,?_⟩
    rintro ((e | d) | ((_ | _) | (_ | _)))
    · exact ml e
    · exact mr d
    · exact hp
    · exact hq
    · exact hx
    · exact hy

theorem ordinary (three : 3 ≤ k) (r₁ : Rows g a b k i i) (r₂ : Rows h u v k j j) :
    ∃ s, Proper (net g a b h u v) s ∧ (∀ f, s f < k) ∧
      (∀ f, Sum.inl false ∈ net g a b h u v f → s f ≠ 2) := by
  have h₀ : 0 < k := by omega
  have h₁ : 1 < k := by omega
  obtain ⟨_,_,l,left,el⟩ := r₁.align h₀ h₀ (by simp)
  obtain ⟨_,_,r,right,er⟩ := r₂.align h₁ h₁ (by simp)
  refine ⟨pack l r 0 1 0 1, glued left right (by decide) (by decide),?_,?_⟩
  · rintro ((e | d) | ((_ | _) | (_ | _)))
    · exact el e
    · exact er d
    · exact h₀
    · exact h₁
    · exact h₀
    · exact h₁
  · intro f hf
    rcases (atRoot f).mp hf with rfl | rfl <;> simp [pack]

/-- Input disagreement implies output agreement for every feasible pair. -/
def Collide (g : E → Sym2 V) (a b : V) (L : E → Finset ℕ)
    (h : D → Sym2 W) (u v : W) (M : D → Finset ℕ) (S T P Q : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ∀ p ∈ P, ∀ q ∈ Q,
    x ≠ y → Realizes g a b L x p → Realizes h u v M y q → p = q

theorem fail_iff :
    (¬ ∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M S T P Q e) ↔
    Collide g a b L h u v M S T P Q := by
  rw [solve_iff]
  constructor
  · intro no x hx y hy p hp q hq xy left right
    by_contra ne
    exact no ⟨x,hx,y,hy,p,hp,q,hq,xy,ne,left,right⟩
  · rintro hit ⟨x,hx,y,hy,p,hp,q,hq,xy,ne,left,right⟩
    exact ne (hit x hx y hy p hp q hq xy left right)

/-- This is the real-edge cut formulation on the support. -/
theorem linked {p : V} (cg : ConnectedAt g p) :
    ∀ A : E → Prop, (∃ e, A e) → (∃ f, ¬ A f) →
      ∃ e f, A e ∧ ¬ A f ∧ Adj g e f := by
  rintro A ⟨i,hi⟩ ⟨j,hj⟩
  by_contra no
  let R (v : V) := ∃ e, A e ∧ v ∈ g e
  have step (f : E) (r : V) (hr : r ∈ g f) (a : R r) : A f := by
    obtain ⟨e,he,er⟩ := a
    by_contra neg
    exact no ⟨e,f,he,neg,fun eq => neg (eq ▸ he),r,er,hr⟩
  have path : ∀ v, R p ↔ R v := by
    apply cg (fun v => R p ↔ R v) Iff.rfl
    intro f r t hr ht eq
    exact eq.trans ⟨fun h => ⟨f,step f r hr h,ht⟩,
      fun h => ⟨f,step f t ht h,hr⟩⟩
  have point (s : Sym2 V) : ∃ t, t ∈ s := by
    induction s using Sym2.inductionOn with
    | _ r t => exact ⟨r,by simp⟩
  obtain ⟨l,hl⟩ := point (g i)
  obtain ⟨r,hr⟩ := point (g j)
  exact hj (step j r hr ((path r).mp ((path l).mpr ⟨i,hi,hl⟩)))

/-- Degrees count real edges, keeping parallel edges separate. -/
def starAt [Fintype E] (g : E → Sym2 V) (r : V) : Finset E :=
  univ.filter (fun e => r ∈ g e)

def Two (g : E → Sym2 V) (a : V) : Prop :=
  ∃ e f, e ≠ f ∧ a ∈ g e ∧ a ∈ g f

def Next (g : E → Sym2 V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ e, a ∈ g e ∧ b ∈ g e

theorem next_iff (t : Vertex V W) :
    Next (net g a b h u v) (.inl false) t ↔
      t = .inr (.inl a) ∨ t = .inr (.inr u) := by
  constructor
  · rintro ⟨ne,f,hf,ht⟩
    rcases (atRoot f).mp hf with rfl | rfl
    · exact .inl ((Sym2.mem_iff.mp ht).resolve_left (Ne.symm ne))
    · exact .inr ((Sym2.mem_iff.mp ht).resolve_left (Ne.symm ne))
  · rintro (rfl | rfl)
    · exact ⟨by simp,.inr (.inr false),by simp [net],by simp [net]⟩
    · exact ⟨by simp,.inr (.inr true),by simp [net],by simp [net]⟩

/-- Actual right-side witnesses suffice. For each left input, choose
a different right input; all corresponding left outputs must agree. -/
theorem Collide.forces (hit : Collide g a b L h u v M S T P Q)
    (sz : 1 < T.card) (give : ∀ y ∈ T, ∃ q ∈ Q, Realizes h u v M y q) :
    ∃ f : ℕ → ℕ, ∀ x ∈ S, ∀ p ∈ P, Realizes g a b L x p → p = f x := by
  have each (x : ℕ) : ∃ w, x ∈ S → ∀ p ∈ P, Realizes g a b L x p → p = w := by
    have small : ({x} : Finset ℕ).card < T.card := by simpa using sz
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card small
    obtain ⟨q,hq,r⟩ := give y hy
    exact ⟨q,fun hx p hp l => hit x hx y hy p hp q hq
      (fun eq => ne (mem_singleton.mpr eq.symm)) l r⟩
  choose f hf using each
  exact ⟨f,hf⟩

theorem Collide.symm (hit : Collide g a b L h u v M S T P Q) :
    Collide h u v M g a b L T S Q P :=
  fun y hy x hx q hq p hp ne ry rx => (hit x hx y hy p hp q hq ne.symm rx ry).symm

/-- Every short input colour is occupied simultaneously in one real
internal colouring. Only an output witness for each p is needed. -/
theorem cover [Fintype E] (ab : a ≠ b) (sz : S.card < P.card)
    (out : ∀ p ∈ P, ∃ z, Realizes g a b L z p)
    (forced : ∃ f : ℕ → ℕ, ∀ x ∈ S, ∀ p ∈ P, Realizes g a b L x p → p = f x) :
    ∃ c, Proper g c ∧ (∀ e, c e ∈ L e) ∧ S ⊆ (starAt g a).image c := by
  obtain ⟨f,hf⟩ := forced
  obtain ⟨p,hp,nf⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image f).card < P.card from card_image_le.trans_lt sz)
  obtain ⟨_,c,⟨ok,_,free,_⟩,mem⟩ := out p hp
  refine ⟨c,ok,mem,?_⟩
  intro x hx
  by_contra no
  have away (e) (ha : a ∈ g e) : c e ≠ x :=
    fun eq => no (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,ha⟩,eq⟩)
  have real : Realizes g a b L x p := ⟨c,⟨ok,away,free,fun eq => (ab eq).elim⟩,mem⟩
  exact nf (mem_image.mpr ⟨x,hx,(hf x hx p hp real).symm⟩)

/-- The internal degree equals k-1. This conclusion only uses the
displayed port projections, with no simultaneous avoidance postulate. -/
theorem Collide.inputDegree [Fintype E] (hit : Collide g a b L h u v M S T P Q)
    (ord : Rows g a b k i i) (sz : S.card = k - 1) (ps : P.card = k)
    (tz : 1 < T.card)
    (out : ∀ p ∈ P, ∃ z, Realizes g a b L z p)
    (give : ∀ y ∈ T, ∃ q ∈ Q, Realizes h u v M y q) :
    (starAt g a).card = k - 1 := by
  obtain ⟨hi,_,s,⟨pr,miss,_,both⟩,bd⟩ := ord
  have ab : a ≠ b := fun eq => both eq rfl
  obtain ⟨c,_,_,sub⟩ := cover ab (by omega : S.card < P.card) out (hit.forces tz give)
  have lo : S.card ≤ (starAt g a).card := (card_le_card sub).trans card_image_le
  have hi' : (starAt g a).card ≤ ((range k).erase i).card := by
    apply card_le_card_of_injOn s
    · intro e he
      exact mem_erase.mpr ⟨miss e (mem_filter.mp he).2,mem_range.mpr (bd e)⟩
    intro e he f hf eq
    by_contra ne
    exact pr _ _ ⟨ne,a,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩ eq
  rw [card_erase_of_mem (mem_range.mpr hi),card_range] at hi'
  exact le_antisymm hi' (sz ▸ lo)

theorem two_of_degree [Fintype E] (big : 1 < (starAt g a).card) : Two g a := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp big
  exact ⟨e,f,ne,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩

/-- Both degree hypotheses in reselect follow from separate input and
output projections supplied by smaller fragments. -/
theorem Collide.twoInputs [Fintype E] [Fintype D] (hit : Collide g a b L h u v M S T P Q)
    (r₁ : Rows g a b 3 i i) (r₂ : Rows h u v 3 j j)
    (sz : S.card = 2) (tz : T.card = 2) (ps : P.card = 3) (qs : Q.card = 3)
    (in₁ : ∀ x ∈ S, ∃ p ∈ P, Realizes g a b L x p)
    (in₂ : ∀ y ∈ T, ∃ q ∈ Q, Realizes h u v M y q)
    (out₁ : ∀ p ∈ P, ∃ z, Realizes g a b L z p)
    (out₂ : ∀ q ∈ Q, ∃ z, Realizes h u v M z q) :
    Two g a ∧ Two h u := by
  constructor
  · apply two_of_degree
    rw [hit.inputDegree r₁ sz ps (by omega) out₁ in₂]
    decide
  · apply two_of_degree
    rw [hit.symm.inputDegree r₂ tz qs (by omega) out₂ in₁]
    decide

variable [Fintype E] [Fintype D]

theorem rootDegree :
    (starAt (net g a b h u v) (.inl false)).card = 2 := by
  have pair : starAt (net g a b h u v) (.inl false) =
      {.inr (.inr false), .inr (.inr true)} := by
    ext f
    simp only [starAt, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact atRoot f
  rw [pair]
  simp

theorem degreeLe {s : E → ℕ} (pr : Proper g s) (bd : ∀ f, s f < k) (t : V) :
    (starAt g t).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn s
  · intro f _
    exact mem_range.mpr (bd f)
  · intro i hi j hj eq
    by_contra ne
    exact pr _ _ ⟨ne,t,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩ eq

theorem degreeGe {t : V} {e f r : E} (ne : e ≠ f) (er : e ≠ r) (fr : f ≠ r)
    (he : t ∈ g e) (hf : t ∈ g f) (hr : t ∈ g r) :
    3 ≤ (starAt g t).card := by
  have sub : ({e,f,r} : Finset E) ⊆ starAt g t := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [starAt,he,hf,hr]
  have sz : ({e,f,r} : Finset E).card = 3 := by simp [ne,er,fr]
  rw [← sz]
  exact card_le_card sub

theorem bothLarge (lg : Two g a) (rh : Two h u) :
    3 ≤ (starAt (net g a b h u v) (.inr (.inl a))).card ∧
    3 ≤ (starAt (net g a b h u v) (.inr (.inr u))).card := by
  obtain ⟨e,f,ne,he,hf⟩ := lg
  obtain ⟨d,t,nt,hd,ht⟩ := rh
  constructor
  · exact degreeGe (e := .inl (.inl e)) (f := .inl (.inl f)) (r := .inr (.inr false))
      (by simpa using ne) (by simp) (by simp)
      (Sym2.mem_map.mpr ⟨a,he,rfl⟩) (Sym2.mem_map.mpr ⟨a,hf,rfl⟩) (by simp [net])
  · exact degreeGe (e := .inl (.inr d)) (f := .inl (.inr t)) (r := .inr (.inr true))
      (by simpa using nt) (by simp) (by simp)
      (Sym2.mem_map.mpr ⟨u,hd,rfl⟩) (Sym2.mem_map.mpr ⟨u,ht,rfl⟩) (by simp [net])

/-- A genuine rooted failure, with a prescribed count of real edges. -/
structure BadAt (k n : ℕ) (g : E → Sym2 V) (root : V) (L : E → Finset ℕ) : Prop where
  count : Fintype.card E = n
  loopless : ∀ e, ¬ (g e).IsDiag
  connected : ConnectedAt g root
  degree : (starAt g root).card = 2
  rows : ∃ s, Proper g s ∧ (∀ e, s e < k) ∧ (∃ j < k, ∀ e, root ∈ g e → s e ≠ j)
  sizes : ∀ e, (L e).card = if root ∈ g e then k - 1 else k
  fail : ¬ ∃ c, Proper g c ∧ ∀ e, c e ∈ L e

theorem bad (three : 3 ≤ k) (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b k i i) (r₂ : Rows h u v k j j)
    (l : ∀ e, (L e).card = k) (r : ∀ d, (M d).card = k)
    (sz : S.card = k - 1) (tz : T.card = k - 1) (ps : P.card = k) (qs : Q.card = k)
    (hit : Collide g a b L h u v M S T P Q) :
    BadAt k (Fintype.card E + Fintype.card D + 4)
      (net g a b h u v) (.inl false) (pack L M S T P Q) := by
  obtain ⟨s,hs,bd,away⟩ := ordinary three r₁ r₂
  refine ⟨card,loopFree ng nh,connected cg ch,rootDegree,
    ⟨s,hs,bd,2,three,away⟩,?_,fail_iff.mpr hit⟩
  rintro ((e | d) | ((_ | _) | (_ | _))) <;> simp [net,pack,Sym2.mem_map,l,r,sz,tz,ps,qs]

def FullNeighbors (g : E → Sym2 V) (root : V) : Prop :=
  ∃ m n, m ≠ n ∧ (∀ t, Next g root t ↔ t = m ∨ t = n) ∧
    (starAt g m).card = 3 ∧ (starAt g n).card = 3

theorem fullThree (r₁ : Rows g a b 3 i i) (r₂ : Rows h u v 3 j j)
    (lg : Two g a) (rh : Two h u) : FullNeighbors (net g a b h u v) (.inl false) := by
  obtain ⟨s,hs,bd,_⟩ := ordinary le_rfl r₁ r₂
  obtain ⟨left,right⟩ := bothLarge (b := b) (v := v) lg rh
  exact ⟨.inr (.inl a),.inr (.inr u),by simp,fun t => next_iff t,
    le_antisymm (degreeLe hs bd _) left,le_antisymm (degreeLe hs bd _) right⟩

theorem BadAt.lower [Fintype V] {root : V} {m : ℕ}
    (fail : BadAt k m g root L) (sm : Small k n) : n ≤ m := by
  apply le_of_not_gt
  intro lt
  obtain ⟨s,pr,bd,missing⟩ := fail.rows
  have pos : 0 < (starAt g root).card := by rw [fail.degree]; decide
  obtain ⟨e,he⟩ := card_pos.mp pos
  apply fail.fail
  exact sm V E (fail.count.trans_lt lt) g fail.loopless root fail.connected
    ⟨e,(mem_filter.mp he).2⟩ s pr bd missing L
    (fun i hi => by rw [fail.sizes,ite_eq_left hi])
    (fun i hi => by rw [fail.sizes,ite_eq_right hi])

/-- If this construction stays within the original minimum, it attains
that same minimum and the root may be selected with full neighbours. -/
theorem reselect [Fintype V] [Fintype W] (sm : Small 3 n)
    (budget : Fintype.card E + Fintype.card D + 4 ≤ n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b 3 i i) (r₂ : Rows h u v 3 j j)
    (l : ∀ e, (L e).card = 3) (r : ∀ d, (M d).card = 3)
    (sz : S.card = 2) (tz : T.card = 2) (ps : P.card = 3) (qs : Q.card = 3)
    (hit : Collide g a b L h u v M S T P Q)
    (lg : Two g a) (rh : Two h u) :
    Fintype.card E + Fintype.card D + 4 = n ∧
    BadAt 3 n (net g a b h u v) (.inl false) (pack L M S T P Q) ∧
    FullNeighbors (net g a b h u v) (.inl false) := by
  have bad' := bad le_rfl ng nh cg ch r₁ r₂ l r sz tz ps qs hit
  have eq := le_antisymm budget (bad'.lower sm)
  exact ⟨eq,eq ▸ bad',fullThree r₁ r₂ lg rh⟩

#print axioms card
#print axioms loopFree
#print axioms connected
#print axioms glued
#print axioms read
#print axioms atRoot
#print axioms solve_iff
#print axioms ordinary
#print axioms fail_iff
#print axioms linked
#print axioms next_iff
#print axioms rootDegree
#print axioms degreeLe
#print axioms degreeGe
#print axioms bothLarge
#print axioms bad
#print axioms fullThree
#print axioms BadAt.lower
#print axioms reselect

#print axioms Collide.forces
#print axioms Collide.symm
#print axioms cover
#print axioms Collide.inputDegree
#print axioms two_of_degree
#print axioms Collide.twoInputs

end
end LECC.Twin.Centers
```
