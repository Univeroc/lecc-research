import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

/-!
Local descent statements.  No assumed graph theorem.
A small-graph witness and its quantitative conditions are explicit inputs.
-/
namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V I C : Type}

def Touch (ends : E → Sym2 V) (v : V) (e : E) : Prop := v ∈ ends e

def Legal (ends : E → Sym2 V) (L : E → Finset C) (τ : E → C) : Prop :=
  (∀ e, τ e ∈ L e) ∧ ∀ (e f : E), e ≠ f →
    ∀ v, Touch ends v e → Touch ends v f → τ e ≠ τ f

def Free (ends : E → Sym2 V) (τ : E → C) (v : V) (x : C) : Prop :=
  ∀ e, Touch ends v e → τ e ≠ x

def Covers (ends : E → Sym2 V) (τ : E → C) (v : V) (P : Finset C) : Prop :=
  ∀ x ∈ P, ∃ e, Touch ends v e ∧ τ e = x

variable {ends : E → Sym2 V} {L : E → Finset C} {τ : E → C}
variable {u v w : V} {a x : C} {A B : Finset C}

theorem hitOnRight (ha : Free ends τ u a)
    (bad : ∀ b ∈ B, b ≠ a → ¬ (Free ends τ u a ∧ Free ends τ v b)) :
    Covers ends τ v (B.erase a) := by
  intro b hb
  obtain ⟨h1, h2⟩ := mem_erase.mp hb
  by_contra! absent
  exact bad b h2 h1 ⟨ha, absent⟩

theorem forceProbe (Q : Finset C) (z : C)
    (probe : z ∈ insert x Q)
    (freeV : Free ends τ v z) (freeW : Free ends τ w z)
    (blocked : ∀ c ∈ Q, ¬ (Free ends τ v c ∧ Free ends τ w c)) :
    Free ends τ v x ∧ Free ends τ w x := by
  rcases mem_insert.mp probe with e | h
  · subst z
    exact ⟨freeV, freeW⟩
  · exact False.elim (blocked _ h ⟨freeV, freeW⟩)

/-- Replace an old edge by a colour that the probe made simultaneously free.
    Its old colour is released in the SAME solution. -/
theorem freeOld (ok : Legal ends L τ) (ha : Free ends τ u a)
    (f : E) (hf : ends f = s(v,w)) (hu : ¬Touch ends u f)
    (hx : x ∈ L f) (hv : Free ends τ v x) (hw : Free ends τ w x) :
    ∃ σ, Legal ends L σ ∧ Free ends σ u a ∧ Free ends σ v (τ f) := by
  let σ := fun e => if e = f then x else τ e
  have safe : ∀ y, Touch ends y f → Free ends τ y x := by
    intro y hy
    change y ∈ ends f at hy
    rw [hf, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl
    · exact hv
    · exact hw
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e
    by_cases h : e = f
    · subst e; simpa [σ] using hx
    · simpa [σ, h] using ok.1 e
  · intro i j hij y hi hj
    by_cases h : i = f
    · subst i
      simpa [σ, Ne.symm hij] using (safe y hi j hj).symm
    by_cases g : j = f
    · subst j
      simpa [σ, h] using safe y hj i hi
    simpa [σ, h, g] using ok.2 i j hij y hi hj
  · intro e he
    have ne : e ≠ f := fun eq => hu (eq ▸ he)
    simpa [σ, ne] using ha e he
  · intro e he
    have hvf : Touch ends v f := by simp [Touch, hf]
    by_cases h : e = f
    · subst e
      simpa [σ] using (hv f hvf).symm
    simpa [σ, h] using ok.2 e f h v he hvf

/-- Once the opposite list is saturated, a parallel edge can be read back. -/
theorem readProbe (ok : Legal ends L τ) (ha : Free ends τ u a)
    (occupied : Covers ends τ v B) (onlyB : ∀ e, Touch ends v e → τ e ∈ B)
    (outside : a ∉ B) (f : E) (hf : ends f = s(v,w)) (hu : ¬ Touch ends u f)
    (hx : x ∈ L f) (z : C) (hz : z ∈ insert x B)
    (hv : Free ends τ v z) (hw : Free ends τ w z) :
    ∃ b ∈ B, b ≠ a ∧ ∃ σ, Legal ends L σ ∧ Free ends σ u a ∧ Free ends σ v b := by
  have mem : τ f ∈ B := onlyB f (by simp [Touch, hf])
  have fr := forceProbe B z hz hv hw (fun c hc hc' => by
    obtain ⟨e, he, eq⟩ := occupied c hc
    exact hc'.1 e he eq)
  refine ⟨τ f, mem, fun eq => outside (eq ▸ mem), ?_⟩
  exact freeOld ok ha f hf hu hx fr.1 fr.2

#print axioms hitOnRight
#print axioms forceProbe
#print axioms freeOld
#print axioms readProbe

end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I J : Type}
variable {ends : E → Sym2 V} {L : E → Finset C} {τ : E → C}
variable {u v w : V} {a x : C} {P : Finset C}

/-- Every old colour of a replaceable parallel edge must fall outside P.
    The universal statement is applied to a newly constructed legal solution. -/
theorem outOfCore (ok : Legal ends L τ) (ha : Free ends τ u a)
    (must : ∀ σ, Legal ends L σ → Free ends σ u a → Covers ends σ v P)
    (f : E) (hf : ends f = s(v,w)) (hu : ¬Touch ends u f)
    (hx : x ∈ L f) (hv : Free ends τ v x) (hw : Free ends τ w x) :
    τ f ∉ P := by
  intro mem
  obtain ⟨σ, hs, hu', hf'⟩ := freeOld ok ha f hf hu hx hv hw
  obtain ⟨e, he, eq⟩ := must σ hs hu' _ mem
  exact hf' e he eq

/-- A set of colours listed on at least two parallel edges cannot be used
    by the extra probe if at most one old edge lies outside P. -/
theorem twoPositions (ok : Legal ends L τ) (ha : Free ends τ u a)
    (must : ∀ σ, Legal ends L σ → Free ends σ u a → Covers ends σ v P)
    (few : ∀ i j, Touch ends v i → Touch ends v j → τ i ∉ P → τ j ∉ P → i = j)
    (B : Finset C)
    (double : ∀ z ∈ B, z ∉ P →
      ∃ i j, i ≠ j ∧ ends i = s(v,w) ∧ ends j = s(v,w) ∧
        ¬ Touch ends u i ∧ ¬ Touch ends u j ∧ z ∈ L i ∧ z ∈ L j)
    (hz : x ∈ B) (hv : Free ends τ v x) (hw : Free ends τ w x) : False := by
  have hp : x ∉ P := by
    intro h
    obtain ⟨e, he, eq⟩ := must τ ok ha x h
    exact hv e he eq
  obtain ⟨i,j,ne,ei,ej,ui,uj,mi,mj⟩ := double x hz hp
  exact ne (few i j (by simp [Touch, ei]) (by simp [Touch, ej])
    (outOfCore ok ha must i ei ui mi hv hw)
    (outOfCore ok ha must j ej uj mj hv hw))

/-- A simultaneous decoding, from overlapping colour requests to a single
    legal solution. Sets D e name the colours one has to omit on that edge. -/
theorem decode (choices D : E → Finset C) (req : I → C) (q : I → V)
    (inside : ∀ e, choices e ⊆ L e)
    (separate : ∀ e f, e ≠ f → ∀ y, Touch ends y e → Touch ends y f →
      Disjoint (choices e) (choices f))
    (forbid : ∀ i e, Touch ends (q i) e → req i ∈ choices e → req i ∈ D e)
    (room : ∀ e, (D e).card < (choices e).card) :
    ∃ σ, Legal ends L σ ∧ ∀ i, Free ends σ (q i) (req i) := by
  have ex : ∀ e, ∃ z, z ∈ choices e ∧ z ∉ D e := by
    intro e
    by_contra! h
    have sub : choices e ⊆ D e := fun z hz => h z hz
    exact (Nat.not_le.mpr (room e)) (card_le_card sub)
  choose σ hσ using ex
  refine ⟨σ, ⟨fun e => inside e (hσ e).1, ?_⟩, ?_⟩
  · intro e f ef y ey fy eq
    exact disjoint_left.mp (separate e f ef y ey fy)
      (hσ e).1 (eq.symm ▸ (hσ f).1 : σ e ∈ choices f)
  · intro i e he eq
    have mem : req i ∈ choices e := eq ▸ (hσ e).1
    exact (hσ e).2 (eq.symm ▸ forbid i e he mem)

/-- The spare colour is used exactly once and the other probes use up
    the entire complement of the old colours inside K. -/
theorem fillAll (old : Finset C) (probes : Finset J) (K : Finset C) (x : C)
    (h : old ⊆ K) (hx : x ∉ K) (z : J → C)
    (range : ∀ j ∈ probes, z j ∈ insert x K)
    (distinct : Set.InjOn z probes) (fresh : ∀ j ∈ probes, z j ∉ old)
    (total : old.card + probes.card = K.card + 1) :
    (∃! j, j ∈ probes ∧ z j = x) ∧
    ∀ b ∈ K, b ∉ old → ∃ j ∈ probes, z j = b ∧ z j ≠ x := by
  have sep : Disjoint old (probes.image z) := by
    rw [disjoint_left]
    intro b hb hb'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
    exact fresh j hj hb
  have all : old ∪ probes.image z = insert x K := by
    apply eq_of_subset_of_card_le
    · intro b hb
      rcases mem_union.mp hb with ho|hp
      · exact mem_insert_of_mem (h ho)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      exact range j hj
    · rw [card_union_of_disjoint sep, card_image_of_injOn distinct,
        card_insert_of_notMem hx, total]
  have hit : ∀ b ∈ insert x K, b ∉ old → ∃ j ∈ probes, z j = b := by
    intro b hb hn
    rw [← all, mem_union] at hb
    exact mem_image.mp (hb.resolve_left hn)
  constructor
  · obtain ⟨j,hj,hz⟩ := hit x (mem_insert_self _ _) (fun g => hx (h g))
    refine ⟨j, ⟨hj,hz⟩, ?_⟩
    intro i hi
    exact distinct hi.1 hj (hi.2.trans hz.symm)
  · intro b hb hn
    obtain ⟨j,hj,hz⟩ := hit b (mem_insert_of_mem hb) hn
    exact ⟨j,hj,hz,fun he => hx ((hz.symm.trans he) ▸ hb)⟩

#print axioms outOfCore
#print axioms twoPositions
#print axioms decode
#print axioms fillAll
end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I : Type} [Finite I]

/-- No matching from a subset of the colour union to distinct surviving
    positions consumes too many colours. This has no particular solution
    or prescribed ordinary colouring among its parameters. -/
def Budget (A : I → Finset C) (B : E → Finset C) (T : Finset E) : Prop :=
  ∀ S : Finset I, ∀ U : Finset C, U ⊆ S.biUnion A →
    (∃ f : (↑U : Set C) → E, Function.Injective f ∧
      ∀ z, f z ∈ T ∧ z.val ∈ B (f z)) →
    S.card + U.card ≤ (S.biUnion A).card

theorem protectBundle {A : I → Finset C} {B : E → Finset C} {T : Finset E}
    (lim : Budget A B T) (τ : E → C) (ok : ∀ e, τ e ∈ B e) :
    ∃ r : I → C, Function.Injective r ∧
      ∀ i, r i ∈ A i ∧ ∀ e ∈ T, τ e ≠ r i := by
  let used := T.image τ
  let R := fun i => A i \ used
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion R).card := by
    intro S
    let U := S.biUnion A ∩ used
    have choices : ∀ z : (↑U : Set C), ∃ e, e ∈ T ∧ τ e = z.val := by
      intro z
      exact mem_image.mp (mem_inter.mp z.prop).2
    choose f hf using choices
    have mono : Function.Injective f := by
      intro b c he
      apply Subtype.ext
      exact (hf b).2.symm.trans ((congrArg τ he).trans (hf c).2)
    have h := lim S U inter_subset_left
      ⟨f, mono, fun z => ⟨(hf z).1, (hf z).2 ▸ ok (f z)⟩⟩
    have eq : S.biUnion R = S.biUnion A \ used := by
      ext z
      simp [R, mem_biUnion]
      constructor
      · rintro ⟨a,ha,hz,hn⟩
        exact ⟨⟨a,ha,hz⟩,hn⟩
      · rintro ⟨⟨a,ha,hz⟩,hn⟩
        exact ⟨a,ha,hz,hn⟩
    rw [eq]
    exact Nat.le_of_add_le_add_right
      (h.trans_eq (card_sdiff_add_card_inter (S.biUnion A) used).symm)
  obtain ⟨r,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  refine ⟨r, inj, fun i => ⟨(mem_sdiff.mp (mem i)).1, ?_⟩⟩
  intro e he eq
  exact (mem_sdiff.mp (mem i)).2 (mem_image.mpr ⟨e,he,eq⟩)

/-- Reinsert ALL removed arms at once, after separating a portion of an
    incident star. Only new adjacencies lost in the smaller instance
    need the disjointness certificate. -/
theorem shiftReadBack (old new : E → Sym2 V) (L B : E → Finset C)
    (p u : V) (A : I → Finset C) (T : Finset E)
    (atEnd : ∀ e, Touch old p e ∨ Touch old u e → e ∈ T)
    (sub : ∀ e, B e ⊆ L e)
    (restore : ∀ e f, e ≠ f → ∀ y, Touch old y e → Touch old y f →
      (∃ z, Touch new z e ∧ Touch new z f) ∨ Disjoint (B e) (B f))
    (lim : Budget A B T) (small : ∃ τ, Legal new B τ) :
    ∃ σ, Legal (Sum.elim old (fun _ : I => s(p,u))) (Sum.elim L A) σ := by
  obtain ⟨τ, ht⟩ := small
  obtain ⟨r, inj, hr⟩ := protectBundle lim τ ht.1
  have pin : ∀ (e : E) (i : I) y, Touch old y e → y ∈ s(p,u) → τ e ≠ r i := by
    intro e i y hy hp
    apply (hr i).2 e
    apply atEnd
    rw [Sym2.mem_iff] at hp
    rcases hp with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  refine ⟨Sum.elim τ r, ⟨?_, ?_⟩⟩
  · rintro (e|i)
    · exact sub e (ht.1 e)
    · exact (hr i).1
  · rintro (e|i) (f|j) h y he hf
    · have ne : e ≠ f := fun eq => h (congrArg Sum.inl eq)
      rcases restore e f ne y he hf with ⟨z,hz,hy⟩ | disj
      · exact ht.2 e f ne z hz hy
      · change τ e ≠ τ f
        intro eq
        exact disjoint_left.mp disj (ht.1 e) (eq.symm ▸ ht.1 f : τ e ∈ B f)
    · exact pin e j y he hf
    · exact (pin f i y hf he).symm
    · exact fun eq => h (congrArg Sum.inr (inj eq))

#print axioms protectBundle
#print axioms shiftReadBack
end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I : Type} [Finite I]

/-- For any set S of removed arms and any set U of colours, cover each
    required occurrence of those colours by vertex-disjoint positions of
    that colour.  Positions cannot do double duty across different colours. -/
def CanBlock (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) (S : Finset I) (U : Finset C) : Prop :=
  ∃ M : C → E → Prop,
    (∀ c e, M c e → c ∈ B e) ∧
    (∀ c b e, M c e → M b e → c = b) ∧
    (∀ c e f, M c e → M c f → ∀ y, Touch old y e → Touch old y f → e = f) ∧
    ∀ i ∈ S, ∀ c ∈ U, c ∈ A i →
      ∃ e, M c e ∧ (Touch old p e ∨ Touch old (q i) e)

def JointBudget (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) : Prop :=
  ∀ (S : Finset I) (U : Finset C), U ⊆ S.biUnion A →
    CanBlock old B A p q S U → S.card + U.card ≤ (S.biUnion A).card

theorem batchReadBack (old new : E → Sym2 V) (L B : E → Finset C)
    (p : V) (q : I → V) (A : I → Finset C)
    (sub : ∀ e, B e ⊆ L e)
    (restore : ∀ e f, e ≠ f → ∀ y, Touch old y e → Touch old y f →
      (∃ z, Touch new z e ∧ Touch new z f) ∨ Disjoint (B e) (B f))
    (lim : JointBudget old B A p q) (small : ∃ τ, Legal new B τ) :
    ∃ σ, Legal (Sum.elim old (fun i => s(p,q i))) (Sum.elim L A) σ := by
  obtain ⟨τ, ht⟩ := small
  have prev : Legal old B τ := by
    refine ⟨ht.1, ?_⟩
    intro e f ef y ey fy
    rcases restore e f ef y ey fy with ⟨z, ez, fz⟩ | sep
    · exact ht.2 e f ef z ez fz
    · intro eq
      exact disjoint_left.mp sep (ht.1 e) (eq.symm ▸ ht.1 f : τ e ∈ B f)
  let sees (i : I) (e : E) := Touch old p e ∨ Touch old (q i) e
  let R := fun i => (A i).filter fun c => ∀ e, sees i e → τ e ≠ c
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion R).card := by
    intro S
    let U := S.biUnion A \ S.biUnion R
    have blocked : CanBlock old B A p q S U := by
      refine ⟨fun c e => τ e = c, ?_, ?_, ?_, ?_⟩
      · intro c e he
        exact he ▸ ht.1 e
      · intro c b e h g
        exact h.symm.trans g
      · intro c e f he hf y ey fy
        by_contra ne
        exact prev.2 e f ne y ey fy (he.trans hf.symm)
      · intro i hi c hc hca
        by_contra! hn
        apply (mem_sdiff.mp hc).2
        refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hca,?_⟩⟩
        intro e hseen eq
        exact hseen.elim (hn e eq).1 (hn e eq).2
    have h := lim S U sdiff_subset blocked
    have su : S.biUnion R ⊆ S.biUnion A := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hc).1⟩
    have eq : U.card + (S.biUnion R).card = (S.biUnion A).card :=
      card_sdiff_add_card_eq_card su
    omega
  obtain ⟨r,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hall
  have pin : ∀ e i y, Touch old y e → y ∈ s(p,q i) → τ e ≠ r i := by
    intro e i y he hy
    apply (mem_filter.mp (mem i)).2 e
    rw [Sym2.mem_iff] at hy
    rcases hy with eq|eq
    · exact Or.inl (eq ▸ he)
    · exact Or.inr (eq ▸ he)
  refine ⟨Sum.elim τ r, ⟨?_,?_⟩⟩
  · rintro (e|i)
    · exact sub e (ht.1 e)
    · exact (mem_filter.mp (mem i)).1
  · rintro (e|i) (f|j) h y he hf
    · exact prev.2 e f (fun eq => h (congrArg Sum.inl eq)) y he hf
    · exact pin e j y he hf
    · exact (pin f i y hf he).symm
    · exact fun eq => h (congrArg Sum.inr (inj eq))

#print axioms batchReadBack
end LECC.RootDescent

namespace LECC.RootDescent
open Finset
open scoped Classical

variable {E V C I : Type}

/-- A local matching saturating a single removed arm refutes JointBudget.
    It is not asserted to extend to a legal colouring. -/
theorem singletonBarrier (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) (i : I)
    (pick : (↑(A i) : Set C) → E) (inj : Function.Injective pick)
    (listed : ∀ z, z.val ∈ B (pick z)) (sees : ∀ z, Touch old (q i) (pick z)) :
    ¬ JointBudget old B A p q := by
  intro lim
  have b : CanBlock old B A p q {i} (A i) := by
    let M (c : C) (e : E) := ∃ z, z.val = c ∧ pick z = e
    refine ⟨M,?_,?_,?_,?_⟩
    · rintro c e ⟨z,rfl,rfl⟩
      exact listed z
    · rintro c d e ⟨z,rfl,rfl⟩ ⟨t,rfl,h⟩
      exact congrArg Subtype.val (inj h.symm)
    · rintro c e f ⟨z,rfl,rfl⟩ ⟨t,eq,rfl⟩ y _ _
      exact congrArg pick (Subtype.ext eq.symm)
    · intro j hj c hc _
      have h : j = i := mem_singleton.mp hj
      subst j
      exact ⟨pick ⟨c,hc⟩, ⟨⟨c,hc⟩,rfl,rfl⟩, Or.inr (sees _)⟩
  have h := lim {i} (A i) (by simp) b
  simp at h
  omega

/-- Every position loses at most one entry and one position is untouched.
    Then the entire set of requested colours admits an injection to positions. -/
theorem incidentBarrier (old : E → Sym2 V) (B : E → Finset C) (A : I → Finset C)
    (p : V) (q : I → V) (i : I) (F : Finset E)
    (cnt : (A i).card ≤ F.card) (atQ : ∀ e ∈ F, Touch old (q i) e)
    (wide : ∀ e ∈ F, ∀ c ∈ A i, ∀ d ∈ A i, c ≠ d → c ∈ B e ∨ d ∈ B e)
    (full : ∃ e ∈ F, A i ⊆ B e) :
    ¬ JointBudget old B A p q := by
  let N : (↑(A i) : Set C) → Finset E := fun z => F.filter fun e => z.val ∈ B e
  have hall : ∀ S : Finset (↑(A i) : Set C), S.card ≤ (S.biUnion N).card := by
    intro S
    by_cases many : 1 < S.card
    · obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp many
      have h : F ⊆ S.biUnion N := by
        intro e he
        rcases wide e he c.val c.prop d.val d.prop (fun eq => ne (Subtype.ext eq))
          with h1|h2
        · exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,h1⟩⟩
        · exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨he,h2⟩⟩
      have size : S.card ≤ (A i).card := by
        rw [← card_image_of_injective S Subtype.val_injective]
        apply card_le_card
        intro x hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        exact y.prop
      exact size.trans (cnt.trans (card_le_card h))
    · by_cases empty : S = ∅
      · simp [empty]
      obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨e,he,sub⟩ := full
      have h : e ∈ S.biUnion N := mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,sub c.prop⟩⟩
      have pos := card_pos.mpr (show (S.biUnion N).Nonempty from ⟨e,h⟩)
      omega
  obtain ⟨pick,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact singletonBarrier old B A p q i pick inj (fun z => (mem_filter.mp (mem z)).2)
    (fun z => atQ _ (mem_filter.mp (mem z)).1)

#print axioms singletonBarrier
#print axioms incidentBarrier
end LECC.RootDescent
