import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fintype.Prod

/-! Compactness with finite per-edge states, including pinned exterior colours.
    This requires every finite set of edge variables WITH their identifications.
    It does not infer finite satisfiability from solvability on a tree cover. -/
namespace LECC.Interface

variable {E C : Type}

theorem compactStates {S : E → Type} [∀ e, Finite (S e)]
    (legal : ∀ e, S e → Prop) (link : ∀ e f, S e → S f → Prop)
    (h : ∀ t : Finset E, ∃ x : (e : t) → S e,
      (∀ e : t, legal e (x e)) ∧ (∀ e f : t, link e f (x e) (x f))) :
    ∃ x : (e : E) → S e, (∀ e, legal e (x e)) ∧ (∀ e f, link e f (x e) (x f)) := by
  classical
  choose g hg using h
  obtain ⟨x,hx⟩ := Finset.rado_selection_subtype (β := S) g
  refine ⟨x, ?_, ?_⟩
  · intro e
    obtain ⟨t,st,ht⟩ := hx {e}
    let a : (↑({e} : Finset E) : Set E) := ⟨e,by simp⟩
    exact (ht a).symm ▸ (hg t).1 (Set.inclusion st a)
  · intro e f
    obtain ⟨t,st,ht⟩ := hx {e,f}
    let a : (↑({e,f} : Finset E) : Set E) := ⟨e,by simp⟩
    let b : (↑({e,f} : Finset E) : Set E) := ⟨f,by simp⟩
    change link a b (x a) (x b)
    rw [ht a,ht b]
    exact (hg t).2 (Set.inclusion st a) (Set.inclusion st b)

abbrev State (L M : E → Finset C) (e : E) := (↥(L e)) × (↥(M e))

/-- The unary predicate can impose compatibility plus any fixed boundary data. -/
theorem compactPaired (L M : E → Finset C) (adj : E → E → Prop)
    (legal : ∀ e, State L M e → Prop)
    (h : ∀ t : Finset E, ∃ x : (e : t) → State L M e,
      (∀ e : t, legal e (x e)) ∧ (∀ e f : t, adj e f →
         (x e).1.val ≠ (x f).1.val ∧ (x e).2.val ≠ (x f).2.val)) :
    ∃ x : (e : E) → State L M e, (∀ e, legal e (x e)) ∧ (∀ e f, adj e f →
        (x e).1.val ≠ (x f).1.val ∧ (x e).2.val ≠ (x f).2.val) :=
  compactStates (S := State L M) legal
    (fun e f u v => adj e f → u.1.val ≠ v.1.val ∧ u.2.val ≠ v.2.val) h

#print axioms LECC.Interface.compactPaired
end LECC.Interface
