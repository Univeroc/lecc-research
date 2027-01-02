import LECC_U3_DIFF_ESTIMATE

/-!
# Propagating an almost constant name through a hypergraph
A cut argument replaces shortest hyperedge chains.
-/
noncomputable section
namespace U3DiffPrivate

open Finset
open scoped Classical
namespace Profile
namespace Flood
variable {α : Type} [Fintype α] [DecidableEq α]
    {N U V : Finset α} {e : Finset α → Prop}
    {r t z : α} {f : α → ℕ} {d : ℕ}

def Stable (e : Finset α → Prop) (U : Finset α) : Prop :=
  ∀ B, e B → ∀ b ∈ B, b ∈ U → B ⊆ U

def Same (e : Finset α → Prop) (r t : α) : Prop :=
  ∀ U, Stable e U → r ∈ U → t ∈ U

omit [Fintype α] [DecidableEq α] in
theorem refl (e : Finset α → Prop) (r : α) : Same e r r := fun _ _ h => h

theorem Stable.complement (s : Stable e U) : Stable e Uᶜ := by
  intro B edge b mb mu a ma
  exact mem_compl.mpr fun hit => mem_compl.mp mu (s B edge a ma hit mb)

theorem Same.symm (h : Same e r t) : Same e t r := by
  intro S stable mt
  by_contra out
  exact mem_compl.mp (h _ stable.complement (mem_compl.mpr out)) mt

omit [Fintype α] [DecidableEq α] in
theorem Same.trans (h : Same e r t) (g : Same e t z) : Same e r z :=
  fun _ stable mr => g _ stable (h _ stable mr)

omit [Fintype α] [DecidableEq α] in
theorem edge {B : Finset α} (yes : e B) (mr : r ∈ B) (mt : t ∈ B) : Same e r t :=
  fun _ s m => s B yes r mr m mt

structure Frontier (N : Finset α) (e : Finset α → Prop) (r : α) (f : α → ℕ)
    (U V : Finset α) : Prop where
  first : r ∈ V
  sub : U ⊆ V
  top : V ⊆ N
  done : ∀ B, e B → ∀ b ∈ B, b ∈ U → B ⊆ V
  bound : ∀ b ∈ V, f b + 1 ≤ f r + U.card + V.card

def grow (N : Finset α) (e : Finset α → Prop) (V : Finset α) :=
  N.filter (fun b => b ∈ V ∨ ∃ B, e B ∧ b ∈ B ∧ ∃ c ∈ B, c ∈ V)

theorem Frontier.step (h : Frontier N e r f U V) (inside : ∀ B, e B → B ⊆ N)
    (gap : ∀ B, e B → ∀ b ∈ B, ∀ c ∈ B, f b ≤ f c + B.card) :
    Frontier N e r f V (grow N e V) := by
  let W := grow N e V
  have inc : V ⊆ W := fun _ mv => mem_filter.mpr ⟨h.top mv,.inl mv⟩
  have covered (B) (yes : e B) (c) (mc : c ∈ B) (mv : c ∈ V) : B ⊆ W :=
    fun b mb => mem_filter.mpr ⟨inside B yes mb,.inr ⟨B,yes,mb,c,mc,mv⟩⟩
  refine ⟨inc h.first,inc,filter_subset _ _,covered,?_⟩
  intro b mb
  change f b + 1 ≤ f r + V.card + W.card
  by_cases known : b ∈ V
  · have cap := h.bound b known
    have le := card_le_card (Subset.trans h.sub inc)
    omega
  obtain ⟨B,yes,hit,c,mc,mv⟩ := (mem_filter.mp mb).2.resolve_left known
  have out : Disjoint U B := disjoint_left.mpr (fun a ma maB => known (h.done B yes a maB ma hit))
  have sub : U ∪ B ⊆ W := union_subset (Subset.trans h.sub inc) (covered B yes c mc mv)
  have sizes := card_le_card sub
  rw [card_union_of_disjoint out] at sizes
  have old := h.bound c mv
  have le := gap B yes b hit c mc
  omega

theorem reach_bound (mr : r ∈ N) (same : Same e r t)
    (inside : ∀ B, e B → B ⊆ N)
    (gap : ∀ B, e B → ∀ b ∈ B, ∀ c ∈ B, f b ≤ f c + B.card) :
    f t + 1 ≤ f r + 2*N.card := by
  let H := N.powerset.filter (fun V => ∃ U, Frontier N e r f U V)
  have start : Frontier N e r f ∅ {r} := by
    refine ⟨mem_singleton_self _,empty_subset _,singleton_subset_iff.mpr mr,?_,?_⟩
    · simp
    simp
  have ne : H.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr start.top,_,start⟩⟩
  obtain ⟨V,mv,best⟩ := exists_max_image H card ne
  obtain ⟨U,h⟩ := (mem_filter.mp mv).2
  have step := h.step inside gap
  have m : grow N e V ∈ H := mem_filter.mpr ⟨mem_powerset.mpr step.top,_,step⟩
  have eq := eq_of_subset_of_card_le step.sub (best _ m)
  have stable : Stable e V := fun B yes b mb hit =>
    Subset.trans (step.done B yes b mb hit) (subset_of_eq eq.symm)
  have le := h.bound t (same V stable h.first)
  have left := card_le_card h.sub
  have right := card_le_card h.top
  omega

#print axioms Same.symm
#print axioms reach_bound


variable {k : ℕ} {R : α → Finset ℕ} {w : α → ℕ → ℕ} {a y : ℕ}

structure Signal (N : Finset α) (e : Finset α → Prop) (R : α → Finset ℕ)
    (w : α → ℕ → ℕ) (d k : ℕ) : Prop where
  width : 2*d + 2*N.card ≤ k
  support : ∀ B, e B → B ⊆ N
  smooth : ∀ a B, e B → ∀ b ∈ B, ∀ c ∈ B, w b a ≤ w c a + B.card
  separate : ∀ b ∈ N, ∀ a y, a ≠ y → k ≤ w b a + w b y
  outside : ∀ b ∈ N, ∀ a ∈ R b, k ≤ w b a

def Claim (N : Finset α) (e : Finset α → Prop) (w : α → ℕ → ℕ) (d : ℕ)
    (b : α) (a : ℕ) : Prop :=
  ∃ r ∈ N, Same e r b ∧ w r a ≤ d

theorem Signal.unique (h : Signal N e R w d k) (one : Claim N e w d t a)
    (two : Claim N e w d t y) : a = y := by
  obtain ⟨b,mb,bt,near⟩ := one
  obtain ⟨c,mc,ct,small⟩ := two
  have le := reach_bound (f := fun r => w r a) mb (bt.trans ct.symm)
    h.support (h.smooth a)
  change w c a + 1 ≤ w b a + _ at le
  by_contra diff
  have wide := h.width
  have sep := h.separate c mc a y diff
  omega

theorem Signal.clean (h : Signal N e R w d k) (mt : t ∈ N)
    (one : Claim N e w d t a) : a ∉ R t := by
  obtain ⟨b,mb,bt,near⟩ := one
  have le := reach_bound (f := fun r => w r a) mb bt h.support (h.smooth a)
  change w t a + 1 ≤ w b a + _ at le
  intro fit
  have out := h.outside t mt a fit
  have wide := h.width
  omega

theorem Signal.assign (h : Signal N e R w d k) :
    ∃ v : α → ℕ, (∀ b ∈ N, v b ∉ R b) ∧
      (∀ b ∈ N, ∀ a, w b a ≤ d → v b = a) ∧
      ∀ B, e B → ∀ b ∈ B, ∀ c ∈ B, v b = v c := by
  let new := (N.biUnion R).sup id + 1
  have no (b) (mb : b ∈ N) : new ∉ R b := by
    intro fit
    have le := le_sup (f := id) (mem_biUnion.mpr ⟨b,mb,fit⟩)
    exact (Nat.not_succ_le_self _) le
  let v (b : α) := if ex : ∃ a, Claim N e w d b a then ex.choose else new
  have same (b : α) (a) (claim : Claim N e w d b a) : v b = a := by
    unfold v
    split
    next yes => exact h.unique yes.choose_spec claim
    next nope => exact (nope ⟨a,claim⟩).elim
  refine ⟨v,?_,?_,?_⟩
  · intro b mb
    unfold v
    split
    next yes => exact h.clean mb yes.choose_spec
    exact no b mb
  · intro b mb y near
    exact same b y ⟨b,mb,refl e b,near⟩
  intro B yes b mb c mc
  have bc := edge yes mb mc
  have eqv (u : ℕ) : Claim N e w d b u ↔ Claim N e w d c u := by
    constructor
    · rintro ⟨r,mr,rb,near⟩
      exact ⟨r,mr,rb.trans bc,near⟩
    rintro ⟨r,mr,rc,near⟩
    exact ⟨r,mr,rc.trans bc.symm,near⟩
  by_cases ex : ∃ a, Claim N e w d b a
  · obtain ⟨a,one⟩ := ex
    exact (same _ _ one).trans (same _ _ ((eqv _).mp one)).symm
  have no2 : ¬∃ a, Claim N e w d c a :=
    fun ⟨a,one⟩ => ex ⟨a,(eqv _).mpr one⟩
  simp [v,ex,no2]

#print axioms Signal.assign

end Flood
end Profile
end U3DiffPrivate
end
