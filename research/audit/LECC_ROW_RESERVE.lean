import GeneralListEdgeColoringSpec
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod

/-!
# Two ordinary rows with a simultaneous reservation at every vertex

The argument uses a system of distinct endpoint representatives. An edge with
different preferred colours at its ends can decline the preference at its
representative. Preferences on other edges propagate along a partial function.
No decomposition into paths and cycles is required. Parallel edges are allowed.
-/

open LECC.General Finset
open scoped Classical

namespace LECC.RowReserve
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {r : E → Bool}

def TwoRows (g : E → Sym2 V) (r : E → Bool) : Prop :=
  ∀ e f, Adj g e f → r e ≠ r f

theorem ownerExists [Finite E] (hl : ∀ e, ¬ (g e).IsDiag) (hr : TwoRows g r) :
    ∃ o : E → V, Function.Injective o ∧ ∀ e, o e ∈ g e := by
  let a (e : E) := (g e).out.1
  have ha (e : E) : a e ∈ g e := Sym2.out_fst_mem _
  let p (e : E) (i : Bool) := if i then a e else Sym2.Mem.other (ha e)
  have hp (e : E) (i : Bool) : p e i ∈ g e := by
    cases i
    · exact Sym2.other_mem (ha e)
    · exact ha e
  have hi (e : E) : Function.Injective (p e) := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact (Sym2.other_ne (hl e) (ha e) h).elim
    · exact (Sym2.other_ne (hl e) (ha e) h.symm).elim
    · rfl
  let t (e : E) := (g e).toFinset
  have hcard : ∀ s : Finset E, s.card ≤ (s.biUnion t).card := by
    intro s
    let f : E × Bool → V × Bool := fun z => (p z.1 z.2, r z.1)
    have hf : (s ×ˢ (univ : Finset Bool)).card ≤
        ((s.biUnion t) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn f
      · intro z hz
        exact mem_product.mpr ⟨mem_biUnion.mpr
          ⟨z.1, (mem_product.mp hz).1, Sym2.mem_toFinset.mpr (hp _ _)⟩, mem_univ _⟩
      · rintro ⟨e,i⟩ _ ⟨d,j⟩ _ h
        have he : p e i = p d j := congrArg Prod.fst h
        have hrow : r e = r d := congrArg Prod.snd h
        have hd : e = d := by
          by_contra ne
          exact hr e d ⟨ne, p e i, hp e i, he.symm ▸ hp d j⟩ hrow
        subst d
        exact Prod.ext rfl (hi e he)
    rw [card_product, card_product, card_univ, Fintype.card_bool] at hf
    omega
  obtain ⟨o, ho, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hcard
  exact ⟨o, ho, fun e => Sym2.mem_toFinset.mp (hm e)⟩

private inductive Wants (o m : E → V) (r : E → Bool) (A : E → Prop) : V → Prop
  | start (e : E) (v : V) : o e = v → ¬A e → r e = false → Wants o m r A v
  | step (e : E) (v : V) : o e = v → A e → Wants o m r A (m e) → Wants o m r A v

private theorem flags {o : E → V} (ho : Function.Injective o) (m : E → V)
    (r : E → Bool) (A : E → Prop) :
    ∃ b : V → Bool, ∀ e, (A e → b (o e) = b (m e)) ∧ (¬A e → r e ≠ b (o e)) := by
  let W := Wants o m r A
  have law (e : E) : W (o e) ↔ (¬A e ∧ r e = false) ∨ (A e ∧ W (m e)) := by
    constructor
    · intro h
      cases h with
      | start d _ hd hA hrow =>
        have := ho hd
        subst d
        exact Or.inl ⟨hA, hrow⟩
      | step d _ hd hA hW =>
        have := ho hd
        subst d
        exact Or.inr ⟨hA, hW⟩
    · rintro (⟨hA,hrow⟩ | ⟨hA,hW⟩)
      · exact Wants.start e _ rfl hA hrow
      · exact Wants.step e _ rfl hA hW
  refine ⟨fun v => decide (W v), fun e => ⟨?_, ?_⟩⟩
  · intro ha
    apply Bool.eq_iff_iff.mpr
    simp [law e, ha]
  · intro ha
    cases h : r e <;> simp [law e, ha, h]

private theorem boolPair (a b x : Bool) (h : a ≠ b) : a = x ∨ b = x := by
  cases a <;> cases b <;> cases x <;> simp_all

private theorem pairSize (x y : ℕ) : ({x,y} : Finset ℕ).card ≤ 2 := by
  have h := card_insert_le x ({y} : Finset ℕ)
  rw [card_singleton] at h
  exact h

variable {L : E → Finset ℕ} {P : V → Finset ℕ}

/-- At each vertex, take a common option outside the protected set if one exists.
If a preferred option is available on a different incident edge, it was common. -/
private theorem preferences (hr : TwoRows g r)
    (free : ∀ v e, v ∈ g e → ∃ x ∈ L e, x ∉ P v) :
    ∃ p : V → E → ℕ,
      (∀ v e, v ∈ g e → p v e ∈ L e ∧ p v e ∉ P v) ∧
      ∀ v e f, v ∈ g e → v ∈ g f → p v e ∈ L f → p v e = p v f := by
  have atV (v : V) : ∃ q : E → ℕ,
      (∀ e, v ∈ g e → q e ∈ L e ∧ q e ∉ P v) ∧
      ∀ e f, v ∈ g e → v ∈ g f → q e ∈ L f → q e = q f := by
    by_cases h : ∃ x, x ∉ P v ∧ ∀ e, v ∈ g e → x ∈ L e
    · obtain ⟨x,hx,hl⟩ := h
      exact ⟨fun _ => x, fun e he => ⟨hl e he,hx⟩, fun _ _ _ _ _ => rfl⟩
    have pointwise (e : E) : ∃ x, v ∈ g e → x ∈ L e ∧ x ∉ P v := by
      by_cases hve : v ∈ g e
      · obtain ⟨x,hx,hy⟩ := free v e hve
        exact ⟨x, fun _ => ⟨hx,hy⟩⟩
      exact ⟨0, fun h' => (hve h').elim⟩
    choose q hq using pointwise
    refine ⟨q, hq, ?_⟩
    intro e f he hf hx
    by_cases eq : e = f
    · rw [eq]
    exfalso
    apply h
    refine ⟨q e, (hq e he).2, ?_⟩
    intro d hd
    rcases boolPair (r e) (r f) (r d) (hr e f ⟨eq,v,he,hf⟩) with hd' | hd'
    · have ed : e = d := by
        by_contra ne
        exact hr e d ⟨ne,v,he,hd⟩ hd'
      exact ed ▸ (hq e he).1
    · have fd : f = d := by
        by_contra ne
        exact hr f d ⟨ne,v,hf,hd⟩ hd'
      exact fd ▸ hx
  choose q hq using atV
  exact ⟨q, fun v => (hq v).1, fun v => (hq v).2⟩

private theorem edgeChoice {S : Finset ℕ} (size : 3 ≤ S.card) {a b : ℕ}
    (hb : b ∈ S) {U W : Prop}
    (same : a = b → (U ↔ W)) (diff : a ≠ b → ¬U) :
    ∃ x ∈ S, (x = a ↔ U) ∧ (x = b ↔ W) := by
  by_cases hW : W
  · refine ⟨b, hb, ⟨fun h => (same h.symm).mpr hW, ?_⟩, iff_of_true rfl hW⟩
    intro hU
    by_contra h
    exact diff (Ne.symm h) hU
  have hU : ¬U := by
    intro hu
    by_cases h : a = b
    · exact hW ((same h).mp hu)
    exact diff h hu
  obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (pairSize a b) (show 2 < S.card from size))
  simp only [mem_insert,mem_singleton] at hy
  exact ⟨x, hx, iff_of_false (fun h => hy (.inl h)) hU,
    iff_of_false (fun h => hy (.inr h)) hW⟩

/-- A complete list colouring in which at most one incidence per vertex
can use the local protected set. The set may have any size. -/
theorem reserve [Finite E] (hl : ∀ e, ¬ (g e).IsDiag) (hr : TwoRows g r)
    (size : ∀ e, 3 ≤ (L e).card)
    (free : ∀ v e, v ∈ g e → ∃ x ∈ L e, x ∉ P v) :
    ∃ c : E → ℕ, Proper g c ∧ (∀ e, c e ∈ L e) ∧
      ∀ v e f, v ∈ g e → v ∈ g f → c e ∈ P v → c f ∈ P v → e = f := by
  obtain ⟨o,ho,hm⟩ := ownerExists hl hr
  obtain ⟨p,hp,hcommon⟩ := preferences hr free
  let m (e : E) := Sym2.Mem.other (hm e)
  have hm' (e : E) : m e ∈ g e := Sym2.other_mem (hm e)
  let A (e : E) := p (o e) e = p (m e) e
  obtain ⟨b,hb⟩ := flags ho m r A
  have localChoice (e : E) : ∃ x ∈ L e, ∀ v, v ∈ g e → (x = p v e ↔ r e = b v) := by
    obtain ⟨x,hx,h1,h2⟩ := edgeChoice (size e)
      (a := p (o e) e) (hp _ _ (hm' e)).1
      (U := r e = b (o e)) (W := r e = b (m e))
      (fun h => by rw [(hb e).1 h]) (hb e).2
    refine ⟨x,hx,?_⟩
    intro v hv
    rw [← Sym2.other_spec (hm e), Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact h1
    · exact h2
  choose c hc using localChoice
  have safe (v : V) (e f : E) (he : v ∈ g e) (hf : v ∈ g f)
      (ne : e ≠ f) (heq : r e = b v) : c e ≠ c f ∧ c e ∉ P v := by
    have hpe := ((hc e).2 v he).mpr heq
    refine ⟨?_,hpe.symm ▸ (hp v e he).2⟩
    intro eq
    have hmem : p v e ∈ L f := by rw [← hpe, eq]; exact (hc f).1
    have hpf : c f = p v f := eq.symm.trans (hpe.trans (hcommon v e f he hf hmem))
    exact hr e f ⟨ne,v,he,hf⟩ (heq.trans (((hc f).2 v hf).mp hpf).symm)
  refine ⟨c,?_,fun e => (hc e).1,?_⟩
  · rintro e f ⟨ne,v,he,hf⟩
    rcases boolPair (r e) (r f) (b v) (hr e f ⟨ne,v,he,hf⟩) with h|h
    · exact (safe v e f he hf ne h).1
    · exact (safe v f e hf he ne.symm h).1.symm
  · intro v e f he hf hx hy
    by_contra ne
    rcases boolPair (r e) (r f) (b v) (hr e f ⟨ne,v,he,hf⟩) with h|h
    · exact (safe v e f he hf ne h).2 hx
    · exact (safe v f e hf he (Ne.symm ne) h).2 hy

/-- The simultaneous two-colour reservation in the original formulation. -/
theorem avoidPair [Finite E] (hl : ∀ e, ¬ (g e).IsDiag) (hr : TwoRows g r)
    (size : ∀ e, 3 ≤ (L e).card) (pair : ∀ v, (P v).card = 2) :
    ∃ c : E → ℕ, Proper g c ∧ (∀ e, c e ∈ L e) ∧
      ∀ v, ∃ x ∈ P v, ∀ e, v ∈ g e → c e ≠ x := by
  have free (v : V) (e : E) (_ : v ∈ g e) : ∃ x ∈ L e, x ∉ P v :=
    exists_mem_notMem_of_card_lt_card (by rw [pair]; exact size e)
  obtain ⟨c,hc,hL,hP⟩ := reserve hl hr size free
  refine ⟨c,hc,hL,?_⟩
  intro v
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (P v).card by rw [pair]; decide)
  by_cases h : ∃ e, v ∈ g e ∧ c e = x
  · obtain ⟨e,he,rfl⟩ := h
    refine ⟨y,hy,?_⟩
    intro f hf hfy
    have ef := hP v e f he hf hx (hfy.symm ▸ hy)
    exact hxy ((congrArg c ef).trans hfy)
  · exact ⟨x,hx,fun e he hex => h ⟨e,he,hex⟩⟩

#print axioms reserve
#print axioms avoidPair

end
end LECC.RowReserve
