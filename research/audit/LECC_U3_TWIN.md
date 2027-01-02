# 两片图共用一条输出边时的严格缩图

2026-12-31 UTC　[Lean 源码](LECC_U3_TWIN.lean) · [项目实边定义](GeneralListEdgeColoringSpec.lean) · [短表根的归纳对象](LECC_D4_DEPENDENCIES_2026-12-30.md#root) · [同片三色旧证](../A53/P0_FIRST_OBSTRUCTION.md)

**能推出什么。** 在任意 $k\ge 3$，给两片连通图，各有输入口和输出口且能接两条普通叶边，至少一片允许普通两口取不同的行号。若拼成的新图的边数严格小于最少边短表坏例的边数，则两片一定能选到**不同输入、相同输出**。两片可有不同的图、内部列表和输入表。若两片都只能普通同行，结论所需的普通见证就不存在。此文只形式化这项有条件的缩图，不证明一般 LECC。

在线检查　拼接时预先给定两个输入表、输出表和全部内表。  
核定向检查　只重排普通行，不用一般线图的核完美定向。  
DP 检查　同一条输出实边的两头使用同一真色，任意对应不保证这一点。

<a id="assumptions"></a>
## 1　小图权限与真实端口

所有图有限、无自环，允许平行边并分别计数。$U_k$ 的标记根 $p$ 有 $1\le\deg(p)<k$，每条根边的表长为 $k-1$，其他表长为 $k$，另有普通正常 $k$ 边染色。设边数严格小于 $n$ 的每个**连通** $U_k$ 实例均有列表解。这正是最少边坏例的上游假设。

[第 24–48 行](LECC_U3_TWIN.lean#L24-L48)的 `ConnectedAt` 用沿实边传递的性质定义连通。若某点从根不可达，取性质为从根可达就否定这个条件。反向沿路传播即可。`Small k n` 要求图连通、根有边、普通根星缺一个行号，另要求各表恰长。普通正常染色下，正根度和缺一行恰给上式的根度范围。没有用 [`Ports.Shorter`](LECC_PIN_PORT.lean) 给无缺度的其他分量取解。

左片 $X$ 的输入、输出基点为 $a,b$，内表为 $L$。令 $R_X(x,q)$ 表示有一份真实内解，同时在 $a$ 避开 $x$、在 $b$ 避开 $q$，若 $a=b$ 还要求 $x\ne q$。这等价于在两处各接指定色的私叶边可正常延拓。右片 $Y$ 的基点为 $u,v$，内表为 $M$，关系 $R_Y(y,q)$ 同理。此处 $R_X,R_Y$ 未要求端口色属于某一固定表，调用时再限制范围。`Rows` 用普通行号取代上述真色，另要求所有行号小于 $k$。

<a id="mixed"></a>
## 2　两片可不同

两片内部均有普通 $k$ 行见证，在各自见证上能再接两条普通叶边。要求至少一片的两条普通叶边行号不同。设两片内部边数为 $h_X,h_Y$，内表皆长 $k$，任选 $|S|=|T|=k-1$，$|Q|=k$。若

$$h_X+h_Y+3<n,$$

则 [`LECC.Twin.mixed`](LECC_U3_TWIN.lean#L253-L274) 给出

$$
\exists x\in S,\ y\in T,\ q\in Q,\qquad
x\ne y,\quad R_X(x,q),\quad R_Y(y,q).
$$

**证明。** 先把两片按顶点与实边各自分开。加一个新根 $p$，添 $pa,pu,bv$ 三条边，表依次为 $S,T,Q$。两份顶点互不相交，输出边不会变成自环。两片连通，每片都由一条输入边通到新根，故新图连通。新根的关联边恰有两条。

每片独立重排行号，令两输出皆为 $0$。左片若两口原先同行就令输入为 $0$，否则为 $1$。右片按同一原则选择 $0$ 或 $2$。两个输入不同，根只占两行，故仍有一行空着。重排由至多两次换位实现，第一次把原输出换到 $0$，第二次在需要时把现输入换到指定非零行，保留 $0$。这也说明为什么 $k\ge 3$ 足够。

任意新图列表解读出两个输入色 $x,y$ 和共用实边色 $q$。根强制 $x\ne y$，限制到两片给出所需的两个关系。反向将两片内解与这三个色拼合即为新图解。同片端点重合的冲突已在关系中处理。这个双向等价 [`solve_iff`](LECC_U3_TWIN.lean#L166-L182) 不依赖极小性。只有为新图取解才调用 `Small`。$\square$

<a id="bound"></a>
## 3　接回极小反例时怎样用

**同片两份。** 令 $X=Y$、$L=M$、$S=T$，假设可普通异行。若对每个 $q\in Q$，至多有一个 $x\in S$ 满足 $R_X(x,q)$，则 [`bound`](LECC_U3_TWIN.lean#L286-L296) 给出

$$n\le 2h_X+3.$$

并不要求每个输入能取到输出，也不要求同一个输入只能有一个输出。只需对每个输出限制它能与多少个输入同用。若某一切割已另外证明 $n=h_X+h_Y+4$、$h_X\le h_Y$，则 $2h_X+3<n$。有上述限制的小片只能普通同行。切割本身和对它的端口限制须由应用另证。

**异片的禁色数。** 称 $q$ 被阻止，当所有 $x\in S,y\in T$ 同时满足 $R_X(x,q),R_Y(y,q)$ 时必有 $x=y$。在第二节条件下，任何被阻止的有限真色集的大小都小于 $k$，见 [`blocked`](LECC_U3_TWIN.lean#L300-L315)。否则取其中 $k$ 个作 $Q$，与第二节冲突。

**三色分别核两个次序。** $S=T=\{s,t\}$，$s\ne t$。写 $D_X(s)=\{q:\neg R_X(s,q)\}$ 等。若有限集 $B$ 满足

$$
B\subseteq
 (D_X(s)\cup D_Y(t))\cap(D_X(t)\cup D_Y(s)),
$$

则 $|B|\le 2$，见 [`mixedThree`](LECC_U3_TWIN.lean#L318-L338)。同片同表时右侧化为 $D_X(s)\cup D_X(t)$。异片时取两个次序的交集至关重要。若三种不同真色都能阻止两种次序，就直接排除该异片拼接的上游条件。

**使用边界。** 两片只能普通同行时，共用输出强制普通输入也相同，新根无法正常染色。等边数时不能直接用 `Small`。这两处都尚需其他理由。此文件不含任意桥必给出上述端口限制的证明，也没有得到所有短表实例的解。

<a id="sources"></a>
## 4　旧证、外部资料和验收范围

- [§7.16 的“两行不能合挡三色”](../A53/P0_FIRST_OBSTRUCTION.md#L653)已使用三色同片两副本、一个二度短根、一条共用输出实边的构造。该处从完整三色命题推出限制。这里把输入改为严格少边的连通短表归纳，处理任意 $k\ge3$、两片可不同、两张输入表也可不同，并给出 Lean 证明。三色同片的构造沿用旧稿。
- Goel 的[端口定义与主张](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L111-L127)及[双中心与串接](https://github.com/david44hello/paper_rainbow_matchings_cyclic_packings/blob/d85b988d0a7bddc8821b21f5479934bd2af3f9e0/paper/rainbow_matchings_cyclic_packings_v1.tex#L479-L496)使用普通两端同行、两基点不同且先假设固定 $k$ 的 LECC。上述证明没有调用其条件性结论。
- 此轮查 arXiv 两拼写及短表、叶边、端口、二端延拓，复用同轮 multipoles 检索并另查相关原文。检索到的[普通三色端口研究](https://arxiv.org/abs/1308.0480)、[平面预染延拓](https://arxiv.org/abs/1709.04027)和[特殊无穷族](https://arxiv.org/abs/2608.22895)的题目与摘要均未给出一般静态结论。核对了 [Palomar 英式](https://data.palomar-registry.org/api/v1/results?q=list+edge+colouring)和[美式](https://data.palomar-registry.org/api/v1/results?q=list+edge+coloring)修订 4680、[Goldbach 总连接](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring/OfflineParentConnector.lean)、[根星源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fdb79669a423ab300b49b647704829b2013b3eac/lean/Conjectures/ListEdgeColouring/TransportedStarPalettes.lean)和 [OMA 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-list-edge-colouring-conjecture.lean)。本轮只核有关条件，未重建外部项目。

**本地复编。** Lean 4.35.0 与同版 Mathlib，空项目输出目录中依次编译 `GeneralListEdgeColoringSpec.lean`、`LECC_U3_TWIN.lean`，启用 `-DwarningAsError=true`。本文件 15 条 `#print axioms` 均只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。上游 `Small` 是显式条件。没有形式化一般反例通向该条件的归约或整个猜想。

<a id="reproduction"></a>
## 5　独立复核包

将下面两个 Lean 代码块按标题文件名保存到同一空目录。在有 Mathlib 4.35.0 的 Lean 4.35.0 环境中将当前目录加入 `LEAN_PATH`，依次执行下列命令。

```text
lean -DwarningAsError=true -o GeneralListEdgeColoringSpec.olean GeneralListEdgeColoringSpec.lean
lean -DwarningAsError=true -o LECC_U3_TWIN.olean LECC_U3_TWIN.lean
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
