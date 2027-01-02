import LECC_SCALES_SITES

/-!
# Gluing incidence heights along a forest of edges

Foresthood is expressed by the leaf property for every nonempty subset.
No edge, incidence or list of the colouring problem is removed. Only a
single equality of heights is set aside during each induction step.
-/

open LECC.General LECC.Ranks Finset
open scoped Classical
namespace LECC.Scales
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {r h : V → E → ℕ} {R : Finset E}

def LeafProperty (g : E → Sym2 V) (R : Finset E) : Prop :=
  ∀ S ⊆ R, S.Nonempty → ∃ e ∈ S, ∃ u v, g e = s(u,v) ∧
    ∀ f ∈ S, f ≠ e → u ∉ g f

def Level (g : E → Sym2 V) (R : Finset E) (h : V → E → ℕ) : Prop :=
  ∀ e ∈ R, ∀ u v, g e = s(u,v) → h u e = h v e

theorem glue (r : V → E → ℕ) (leaf : LeafProperty g R) :
    ∃ h, Ordered g r h ∧ Level g R h := by
  induction R using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hne
    · subst S
      exact ⟨r,fun _ _ _ _ _ lt => lt,fun _ ht => (notMem_empty _ ht).elim⟩
    obtain ⟨e,he,u,v,ends,hu⟩ := leaf S (Subset.refl S) hne
    have small : LeafProperty g (S.erase e) := by
      intro A ha
      exact leaf A (ha.trans (erase_subset _ _))
    obtain ⟨b,ob,lv⟩ := ih _ (erase_ssubset he) small
    let a (w : V) (f : E) := if w = u then b v e + r u f else b w f + r u e
    refine ⟨a,?_,?_⟩
    · intro w f d hf hd lt
      by_cases hw : w = u
      · subst w
        simpa [a] using lt
      simpa [a,hw] using ob w f d hf hd lt
    intro f hf x y heq
    by_cases hfe : f = e
    · subst f
      have huv : a u e = a v e := by
        simp [a]
      have hx : x = u ∨ x = v := Sym2.mem_iff.mp (by rw [← ends,heq]; simp)
      have hy : y = u ∨ y = v := Sym2.mem_iff.mp (by rw [← ends,heq]; simp)
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact huv | exact huv.symm
    have no := hu f hf hfe
    rw [heq,Sym2.mem_iff] at no
    have hx : x ≠ u := fun i => no (.inl i.symm)
    have hy : y ≠ u := fun i => no (.inr i.symm)
    simp [a,hx,hy,lv f (mem_erase.mpr ⟨hfe,hf⟩) x y heq]

/-- R may include extra edges. Only the edges outside R need additive labels. -/
theorem forest [Finite E] {k : ℕ} {s : E → ℕ} (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g s) (bd : ∀ e, s e < k) (size : ∀ e, k ≤ (L e).card)
    (leaf : LeafProperty g R) (split : ∀ e, e ∉ R → SplitAt g L e) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨r,dis,comp⟩ := fromRows nl hr bd
  obtain ⟨a,ord,lv⟩ := glue r leaf
  let _ := Fintype.ofFinite (Comparison g r)
  apply fromHeights dis comp ord _ size
  intro e u v he
  by_cases h : e ∈ R
  · exact Or.inl (lv e h u v he)
  exact Or.inr (split e h)

/-- A failed instance contains a nonempty set of nonsplitting edges
with no end of degree one in that set. -/
theorem obstruction [Fintype E] {k : ℕ} {s : E → ℕ} (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g s) (bd : ∀ e, s e < k) (size : ∀ e, k ≤ (L e).card)
    (bad : ¬ ∃ f, Proper g f ∧ ∀ e, f e ∈ L e) :
    ∃ S : Finset E, S.Nonempty ∧ (∀ e ∈ S, ¬ SplitAt g L e) ∧
      ∀ e ∈ S, ∀ u ∈ g e, ∃ f ∈ S, f ≠ e ∧ u ∈ g f := by
  let R := univ.filter (fun e => ¬ SplitAt g L e)
  have fail : ¬ LeafProperty g R := by
    intro leaf
    apply bad
    apply forest nl hr bd size leaf
    intro e ne
    by_contra hs
    exact ne (mem_filter.mpr ⟨mem_univ _,hs⟩)
  unfold LeafProperty at fail
  push Not at fail
  obtain ⟨S,hS,hn,h⟩ := fail
  refine ⟨S,hn,fun e he => (mem_filter.mp (hS he)).2,?_⟩
  intro e he u hu
  exact h e he u (Sym2.Mem.other hu) (Sym2.other_spec hu).symm

#print axioms glue
#print axioms forest
#print axioms obstruction

end
end LECC.Scales
