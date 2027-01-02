# 从两片与相邻二度点读出原图

2026-12-31 UTC　[Lean 源码](LECC_U3_PATH.lean) · [端口定义](LECC_U3_TWIN.md#assumptions) · [下游换根](LECC_U3_SHIFT.lean) · [完整复核包](#package)

**已证。** 给定两片的分解，原图任一普通边染色都能在两片上给出兼容的端口行号。原图有列表解，当且仅当两片各有与同一条跨片边相容的真实内解，另外三条边也满足沿路径的两个异色要求。原图顶点和实边可用任意类型编号，通过保持端点的两组双射送到这个结论。没有预设两张短表相同。

在线检查　两侧均读取完整静态列表，可各自重选内部解。  
核定向检查　同一份原图普通染色限制到左右两片，未假定核完美定向。  
DP 检查　跨片边两头共用一个真色和一个普通行号，任意对应不满足这一点。

<a id="model"></a>
## 1　四条实边的身份

设左片 $X$ 的内部边由 $E$ 编号，端点函数 $g:E\to\operatorname{Sym}^2(V)$，输入、输出基点分别为 $a,b$，内部列表为 $L$。右片 $Y$ 由 $D,h,W,u,v,M$ 同样给出。$p$ 是短表根，$q$ 是与根相邻的二度点。左右两片取不交并，另加 $p,q$ 和下面四条边。每条内部边都保留自己的编号。

| 边 | 表 | 真色 | Lean 编号 |
|---|---|---|---|
| $pa$ | $A$ | $x$ | `.inr (.inr false)` |
| $pq$ | $B$ | $y$ | `.inr (.inr true)` |
| $bu$ | $Q$ | $m$ | `.inr (.inl false)` |
| $qv$ | $P$ | $z$ | `.inr (.inl true)` |

[`Path.net` 与 `Path.pack`](LECC_U3_PATH.lean#L20-L42) 的参数顺序为 `net g a b h u v` 与 `pack L M A B Q P`。在顶点类型 `Bool ⊕ (V ⊕ W)` 中，$p,q$ 分别为 `.inl false` 和 `.inl true`。实边数为 $|E|+|D|+4$。左片两个基点可以重合，右片也可以，此时相应端口必须异色。

三列表应用中，$A,B$ 各有两项，$Q,P$ 与各内部表均有三项。[`sizes`](LECC_U3_PATH.lean#L186-L198) 直接从以 $p$ 为根的表长条件读出这些大小。该引理也处理一般 $k$，根表长为 $k-1$，其余为 $k$。

<a id="real"></a>
## 2　从实际内解到完整列表解

$R_X(x,m)$ 表示左片有一份真实内解，可同时在 $a$ 避开 $x$、在 $b$ 避开 $m$。若 $a=b$ 另要求 $x\ne m$。$R_Y(m,z)$ 的顺序为 $u,v$。两片内部解不需要相同或相关，只有 $bu$ 的颜色 $m$ 必须一致。

[`Path.solve_iff`](LECC_U3_PATH.lean#L143-L161) 证明原图列表可染恰好等价于

$
\exists x\in A,\ y\in B,\ m\in Q,\ z\in P,\qquad
x\ne y,\quad y\ne z,\quad R_X(x,m),\quad R_Y(m,z).
$

任一解按四边读回给出右式。反之，把两片内解和四个指定真色放到对应实边上，$p$ 和 $q$ 处分别由 $x\ne y$ 和 $y\ne z$ 保证正常。$a,b,u,v$ 处已经由同一侧的两口条件保证，其他点均为原内解。若有 $x=z$，两条对应边并不共端，故这里不添加额外限制。实际回填可直接调用 [`Path.solve`](LECC_U3_PATH.lean#L163-L166)。

[`Path.rows`](LECC_U3_PATH.lean#L168-L172) 把一份给定的原图普通正常 $k$ 边染色限制成

$
\exists i,j,w,\quad
\operatorname{Rows}(g,a,b,k,i,j)\ \land\
\operatorname{Rows}(h,u,v,k,j,w).
$

这里 $i,j,w$ 是 $pa,bu,qv$ 的普通行号。三条边的普通行号无需与真色 $x,m,z$ 相同。这个方向只取原图见证，既不增加普通同行假设，也不从任意两片的普通染色直接断言原图可染。

<a id="presentation"></a>
## 3　原图仍可使用自己的编号

原图顶点类型为 $U$，实边类型为 $F$，无序端点函数为 $G:F\to\operatorname{Sym}^2(U)$。给定 [`d : Path.Presentation g a b h u v G`](LECC_U3_PATH.lean#L203-L207)，即两组双射和端点保持式

$
d_V:\operatorname{Vertex}(V,W)\simeq U,\qquad
d_E:\operatorname{Edge}(E,D)\simeq F,\qquad
G(d_E f)=\operatorname{map}(d_V,\operatorname{net}(f)).
$

$d_E$ 的双射条件很重要。即使原图里有两条端点对完全相同的边，也不能合并其列表或混淆边的身份。原列表 $N:F\to\operatorname{Finset}(\mathbb N)$ 由边双射自动拉回，不需要另给内部和外部表之间的相容性假设。

| Lean 引理 | 输出 |
|---|---|
| `d.mem`、`d.adj` | 映射前后的关联及实边邻接均等价 |
| `d.proper_iff`、`d.connected_iff` | 正常边染色和从指定点的连通性均可双向传递 |
| `d.repack N` | 原列表经实边双射还原成 `pack L M A B Q P` |
| `d.solution` | 原图原列表可解与第 2 节四个真色条件直接等价 |
| `d.count`、`d.rows pr bd` | 原图实边数与两片上共用普通行 $j$ 的见证 |
| `d.loopFree nl`、`d.sizes sz` | 从原图无自环和原表长度得到新编号下的无自环与六组表长 |

`d.left N`、`d.right N`、`d.first N`、`d.second N`、`d.bridge N`、`d.last N` 按顺序是 $L,M,A,B,Q,P$。见 [`Presentation` 诸引理](LECC_U3_PATH.lean#L213-L318)。

<a id="limits"></a>
## 4　与下游的接口和边界

若已知两片连通，可由 `Path.connected` 得到原图连通。反向即使原图连通，仍可能由外边把一片的多个分量接到一起。应用于切桥时要从所选择的两岸分别取得连通性。这里没有证明任意给定图都能找到所需的两片分割。

在原图无解的反设下，第 2 节排除所有同时实现右式的取色。要送入 [`LECC.Series.changeRoot`](LECC_U3_SHIFT.lean)，还需用严格小图权限确定短表和输出表的结构，并证明所有可行输出都被迫交换。这些额外步骤没有作为当前文件的结论。尤其不会因 $pa,pq$ 相邻就默认 $A=B$。本文件不证明一般 LECC。

旧稿 §7.16 的[桥两岸关系](../A53/P0_FIRST_OBSTRUCTION.md#L694-L706)与 Goel 的[串接操作](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L479-L496)均沿同一真色合成。本文件依据原图的实际四边关系验证必要与充分两向，没有调用以一般 LECC 为前提的端口定理。本轮复用[一般两种拼写的检索](LECC_U3_TWIN.md#sources)，补检 arXiv 的边割、路径、桥和端口链，核对 Palomar 两拼写修订 4680、Goel 原文、Goldbach 两份 Lean 及 OMA 题面。相关结果没有给出已核实的一般静态证明。

<a id="package"></a>
## 5　独立复核包

底下三份源码使用 Lean 4.35.0 及同版 Mathlib。按标题文件名保存至同一目录，将该目录加入已有 Mathlib 的 `LEAN_PATH`，按下列顺序编译。此次在空项目输出目录复编并启用警告即错误。本模块 22 条公理打印只涉及 `propext`、`Classical.choice` 和 `Quot.sound` 的子集。

```text
lean -DwarningAsError=true -o GeneralListEdgeColoringSpec.olean GeneralListEdgeColoringSpec.lean
lean -DwarningAsError=true -o LECC_U3_TWIN.olean LECC_U3_TWIN.lean
lean -DwarningAsError=true -o LECC_U3_PATH.olean LECC_U3_PATH.lean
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

### LECC_U3_PATH.lean

```lean
import LECC_U3_TWIN

/-!
# The original two-piece graph with two consecutive degree-two vertices

A short root p connects to a and to q. The other edges are bu and qv.
In contrast with the two-centre replacement, the central edge bu now
has one ordinary row and one list colour on both fragments.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Twin.Path
noncomputable section

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {k x y m z : ℕ}
  {L : E → Finset ℕ} {M : D → Finset ℕ} {A B Q P : Finset ℕ}

abbrev Vertex (V W : Type) := Bool ⊕ (V ⊕ W)
abbrev Edge (E D : Type) := (E ⊕ D) ⊕ (Bool ⊕ Bool)

def net (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W) :
    Edge E D → Sym2 (Vertex V W)
  | .inl (.inl e) => (g e).map (fun r => .inr (.inl r))
  | .inl (.inr d) => (h d).map (fun t => .inr (.inr t))
  | .inr (.inl false) => s(.inr (.inl b),.inr (.inr u))
  | .inr (.inl true) => s(.inl true,.inr (.inr v))
  | .inr (.inr false) => s(.inl false,.inr (.inl a))
  | .inr (.inr true) => s(.inl false,.inl true)

def pack {C : Type} (l : E → C) (r : D → C) (x y m z : C) : Edge E D → C
  | .inl (.inl e) => l e
  | .inl (.inr d) => r d
  | .inr (.inl false) => m
  | .inr (.inl true) => z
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
  · exact step (.inr (.inr true)) _ _ (by simp [net]) (by simp [net]) root
  · exact left t
  · apply hh (fun s => A (.inr (.inr s))) _ _ r
    · exact step (.inr (.inl false)) _ _ (by simp [net]) (by simp [net]) (left b)
    intro d r s hr hs
    exact step (.inl (.inr d)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)

theorem glued {l : E → ℕ} {r : D → ℕ} (hl : Fits g a b l x m)
    (hr : Fits h u v r m z) (xy : x ≠ y) (yz : y ≠ z) :
    Proper (net g a b h u v) (pack l r x y m z) := by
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
    · exact yz.symm
    · exact yz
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
    · exact ru d (hf ▸ he)
    · exact rv d (hf ▸ he)
    · exact (ru j (he ▸ hf)).symm
    · exact ruv (he.symm.trans hf)
    · exact (rv j (he ▸ hf)).symm
    · exact (ruv (hf.symm.trans he)).symm

theorem read {c : Edge E D → ℕ} (pc : Proper (net g a b h u v) c) :
    c (.inr (.inr false)) ≠ c (.inr (.inr true)) ∧
    c (.inr (.inr true)) ≠ c (.inr (.inl true)) ∧
    Fits g a b (fun e => c (.inl (.inl e))) (c (.inr (.inr false))) (c (.inr (.inl false))) ∧
    Fits h u v (fun d => c (.inl (.inr d))) (c (.inr (.inl false))) (c (.inr (.inl true))) := by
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
    (∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M A B Q P e) ↔
    ∃ x ∈ A, ∃ y ∈ B, ∃ m ∈ Q, ∃ z ∈ P,
      x ≠ y ∧ y ≠ z ∧ Realizes g a b L x m ∧ Realizes h u v M m z := by
  constructor
  · rintro ⟨c,ok,mem⟩
    obtain ⟨xy,yz,left,right⟩ := read ok
    exact ⟨_,mem (.inr (.inr false)),_,mem (.inr (.inr true)),
      _,mem (.inr (.inl false)),_,mem (.inr (.inl true)),
      xy,yz,⟨_,left,fun e => mem (.inl (.inl e))⟩,⟨_,right,fun d => mem (.inl (.inr d))⟩⟩
  · rintro ⟨x,hx,y,hy,m,hm,z,hz,xy,yz,⟨l,hl,ml⟩,⟨r,hr,mr⟩⟩
    refine ⟨pack l r x y m z, glued hl hr xy yz,?_⟩
    rintro ((e | d) | ((_ | _) | (_ | _)))
    · exact ml e
    · exact mr d
    · exact hm
    · exact hz
    · exact hx
    · exact hy

theorem solve (hx : x ∈ A) (hy : y ∈ B) (hm : m ∈ Q) (hz : z ∈ P)
    (xy : x ≠ y) (yz : y ≠ z) (l : Realizes g a b L x m) (r : Realizes h u v M m z) :
    ∃ c, Proper (net g a b h u v) c ∧ ∀ f, c f ∈ pack L M A B Q P f :=
  solve_iff.mpr ⟨x,hx,y,hy,m,hm,z,hz,xy,yz,l,r⟩

theorem rows {s : Edge E D → ℕ} (pr : Proper (net g a b h u v) s) (bd : ∀ f, s f < k) :
    ∃ i j w, Rows g a b k i j ∧ Rows h u v k j w := by
  obtain ⟨_,_,left,right⟩ := read pr
  exact ⟨_,_,_,⟨bd _,bd _,_,left,fun e => bd (.inl (.inl e))⟩,
    ⟨bd _,bd _,_,right,fun d => bd (.inl (.inr d))⟩⟩

theorem splitLoopFree (nl : ∀ f, ¬ (net g a b h u v f).IsDiag) :
    (∀ e, ¬ (g e).IsDiag) ∧ ∀ d, ¬ (h d).IsDiag := by
  constructor
  · intro e diag
    exact nl (.inl (.inl e)) ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Sum.inr.inj eq))).mpr diag)
  · intro d diag
    exact nl (.inl (.inr d)) ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Sum.inr.inj eq))).mpr diag)

theorem sizes {k : ℕ} (sz : ∀ f, (pack L M A B Q P f).card =
    if Sum.inl false ∈ net g a b h u v f then k - 1 else k) :
    (∀ e, (L e).card = k) ∧ (∀ d, (M d).card = k) ∧
    A.card = k - 1 ∧ B.card = k - 1 ∧ Q.card = k ∧ P.card = k := by
  simp only [atRoot] at sz
  refine ⟨fun e => ?_,fun d => ?_,?_,?_,?_,?_⟩
  · simpa [pack] using sz (.inl (.inl e))
  · simpa [pack] using sz (.inl (.inr d))
  · simpa [pack] using sz (.inr (.inr false))
  · simpa [pack] using sz (.inr (.inr true))
  · simpa [pack] using sz (.inr (.inl false))
  · simpa [pack] using sz (.inr (.inl true))

variable {U F : Type} {G : F → Sym2 U} {N : F → Finset ℕ}

/-- A supplied identification of the original graph with this decomposition.
The edge equivalence identifies real edges, even if their ends coincide. -/
structure Presentation (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W)
    (G : F → Sym2 U) where
  vert : Vertex V W ≃ U
  edge : Edge E D ≃ F
  preserves : ∀ f, G (edge f) = (net g a b h u v f).map vert

namespace Presentation

variable (d : Presentation g a b h u v G)

theorem mem (t : Vertex V W) (f : Edge E D) :
    d.vert t ∈ G (d.edge f) ↔ t ∈ net g a b h u v f := by
  rw [d.preserves,Sym2.mem_map]
  constructor
  · rintro ⟨r,hr,eq⟩
    exact d.vert.injective eq ▸ hr
  · exact fun ht => ⟨t,ht,rfl⟩

theorem adj (e f : Edge E D) :
    Adj G (d.edge e) (d.edge f) ↔ Adj (net g a b h u v) e f := by
  constructor
  · rintro ⟨ne,t,he,hf⟩
    obtain ⟨r,rfl⟩ := d.vert.surjective t
    exact ⟨fun eq => ne (congrArg d.edge eq),r,(d.mem r e).mp he,(d.mem r f).mp hf⟩
  · rintro ⟨ne,r,he,hf⟩
    exact ⟨d.edge.injective.ne ne,d.vert r,(d.mem r e).mpr he,(d.mem r f).mpr hf⟩

theorem proper_iff (s : F → ℕ) :
    Proper G s ↔ Proper (net g a b h u v) (s ∘ d.edge) := by
  constructor
  · exact fun pr e f h => pr _ _ ((d.adj e f).mpr h)
  intro pr e f h
  obtain ⟨i,rfl⟩ := d.edge.surjective e
  obtain ⟨j,rfl⟩ := d.edge.surjective f
  exact pr i j ((d.adj i j).mp h)

theorem connected_iff (r : Vertex V W) :
    ConnectedAt G (d.vert r) ↔ ConnectedAt (net g a b h u v) r := by
  constructor
  · intro cg H start step t
    have hs : H (d.vert.symm (d.vert r)) := by simpa using start
    have pr : H (d.vert.symm (d.vert t)) := by
      apply cg (fun s => H (d.vert.symm s)) hs _ (d.vert t)
      intro e x y hx hy h
      obtain ⟨i,rfl⟩ := d.edge.surjective e
      obtain ⟨a',rfl⟩ := d.vert.surjective x
      obtain ⟨b',rfl⟩ := d.vert.surjective y
      simp only [Equiv.symm_apply_apply] at h ⊢
      exact step i a' b' ((d.mem _ _).mp hx) ((d.mem _ _).mp hy) h
    simpa using pr
  · intro cg H start step t
    obtain ⟨x,rfl⟩ := d.vert.surjective t
    exact cg (fun s => H (d.vert s)) start (fun i a' b' ha hb =>
      step (d.edge i) (d.vert a') (d.vert b') ((d.mem _ _).mpr ha) ((d.mem _ _).mpr hb)) x

theorem solve_iff :
    (∃ c, Proper G c ∧ ∀ e, c e ∈ N e) ↔
    (∃ c, Proper (net g a b h u v) c ∧ ∀ f, c f ∈ N (d.edge f)) := by
  constructor
  · rintro ⟨c,pr,all⟩
    exact ⟨c ∘ d.edge,(d.proper_iff _).mp pr,fun i => all _⟩
  · rintro ⟨c,pr,all⟩
    refine ⟨c ∘ d.edge.symm,(d.proper_iff _).mpr ?_,?_⟩
    · simpa [Function.comp_def] using pr
    · intro e
      obtain ⟨i,rfl⟩ := d.edge.surjective e
      simpa using all i

def left (N : F → Finset ℕ) (e : E) := N (d.edge (.inl (.inl e)))
def right (N : F → Finset ℕ) (i : D) := N (d.edge (.inl (.inr i)))
def first (N : F → Finset ℕ) := N (d.edge (.inr (.inr false)))
def second (N : F → Finset ℕ) := N (d.edge (.inr (.inr true)))
def bridge (N : F → Finset ℕ) := N (d.edge (.inr (.inl false)))
def last (N : F → Finset ℕ) := N (d.edge (.inr (.inl true)))

theorem repack (N : F → Finset ℕ) :
    N ∘ d.edge = pack (d.left N) (d.right N) (d.first N) (d.second N) (d.bridge N) (d.last N) := by
  funext f
  rcases f with ((e | i) | ((_ | _) | (_ | _))) <;> rfl

theorem solution :
    (∃ c, Proper G c ∧ ∀ e, c e ∈ N e) ↔
    ∃ x ∈ d.first N, ∃ y ∈ d.second N, ∃ m ∈ d.bridge N, ∃ z ∈ d.last N,
      x ≠ y ∧ y ≠ z ∧ Realizes g a b (d.left N) x m ∧ Realizes h u v (d.right N) m z := by
  rw [d.solve_iff]
  change (∃ c, Proper (net g a b h u v) c ∧ ∀ f, c f ∈ (N ∘ d.edge) f) ↔ _
  rw [d.repack,Path.solve_iff]

include d in
theorem count [Fintype E] [Fintype D] [Fintype F] :
    Fintype.card F = Fintype.card E + Fintype.card D + 4 :=
  (Fintype.card_congr d.edge).symm.trans Path.card

include d in
theorem rows {s : F → ℕ} (pr : Proper G s) (bd : ∀ f, s f < k) :
    ∃ i j w, Rows g a b k i j ∧ Rows h u v k j w :=
  Path.rows ((d.proper_iff s).mp pr) (fun f => bd (d.edge f))

include d in
theorem loopFree (nl : ∀ f, ¬ (G f).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  intro f diag
  apply nl (d.edge f)
  rw [d.preserves]
  exact (Sym2.isDiag_map d.vert.injective).mpr diag

theorem sizes (sz : ∀ f, (N f).card =
    if d.vert (.inl false) ∈ G f then k - 1 else k) :
    (∀ e, (d.left N e).card = k) ∧ (∀ i, (d.right N i).card = k) ∧
    (d.first N).card = k - 1 ∧ (d.second N).card = k - 1 ∧
    (d.bridge N).card = k ∧ (d.last N).card = k := by
  apply Path.sizes (g := g) (a := a) (b := b) (h := h) (u := u) (v := v)
  rw [← d.repack]
  intro f
  simp only [Function.comp_apply,sz,d.mem]

end Presentation

#print axioms card
#print axioms loopFree
#print axioms connected
#print axioms glued
#print axioms read
#print axioms atRoot
#print axioms solve_iff
#print axioms solve
#print axioms rows
#print axioms splitLoopFree
#print axioms sizes
#print axioms Presentation.mem
#print axioms Presentation.adj
#print axioms Presentation.proper_iff
#print axioms Presentation.connected_iff
#print axioms Presentation.solve_iff
#print axioms Presentation.repack
#print axioms Presentation.solution
#print axioms Presentation.count
#print axioms Presentation.rows
#print axioms Presentation.loopFree
#print axioms Presentation.sizes

end
end LECC.Twin.Path
```
