import LECC_START_WEIGHT
import Mathlib.LinearAlgebra.Span.Basic

namespace LECC.StartWeight
open Finset Submodule
open scoped Classical
variable {E D F V : Type} [Fintype E] [Fintype D] [Fintype F]
  [AddCommGroup V] [Module ℚ V]

theorem generators (w : E → ℚ) (m : D → ℕ) (y : F → ℚ)
    (q : D → V) (B : E → Finset V) (onEdge : E → D → Prop)
    (inc : F → D → ℚ) (k threshold : ℚ)
    (hw : ∀ e, 0 ≤ w e)
    (cover : ∀ f, ∑ d, (m d : ℚ) * inc f d = k)
    (dual : ∀ d, (∑ e, w e * (if onEdge e d ∧ q d ∉ span ℚ (B e : Set V)
      then (1 : ℚ) else 0)) ≤ ∑ f, y f * inc f d)
    (gap : (∑ e, w e * (B e).card) + k * ∑ f, y f < threshold * ∑ e, w e) :
    ∃ e, 0 < w e ∧ ∃ G : Finset V, (G.card : ℚ) < threshold ∧
      ∀ d, 0 < m d → onEdge e d → q d ∈ span ℚ (G : Set V) := by
  let P := fun e d => onEdge e d ∧ q d ∉ span ℚ (B e : Set V)
  let S := fun e => univ.filter fun d => 0 < m d ∧ P e d
  let G := fun e => B e ∪ (S e).image q
  have bd (e : E) : ((G e).card : ℚ) ≤ ((B e).card : ℚ) +
      ∑ d, (m d : ℚ) * (if P e d then (1 : ℚ) else 0) := by
    have h : (G e).card ≤ (B e).card + (S e).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h' : ((G e).card : ℚ) ≤ ((B e).card : ℚ) + (S e).card := by exact_mod_cast h
    refine h'.trans (add_le_add_right ?_ _)
    rw [show ((S e).card : ℚ) = ∑ d : D, if 0 < m d ∧ P e d then (1 : ℚ) else 0 by
      rw [← Finset.sum_filter]; simp [S]]
    refine sum_le_sum fun d _ => ?_
    by_cases hd : P e d
    · simp only [hd, and_true, ite_true, mul_one]
      split
      · exact_mod_cast (show 1 ≤ m d by assumption)
      · positivity
    · simp [hd]
  obtain ⟨e,he,hg⟩ := start w _ _ (fun d => (m d : ℚ)) y _ inc k threshold hw
    (fun d => by positivity) cover bd dual gap
  refine ⟨e,he,G e,hg,fun d hm ho => ?_⟩
  by_cases h : q d ∈ span ℚ (B e : Set V)
  · exact span_mono (show (B e : Set V) ⊆ (G e : Set V) from
      fun _ hx => mem_union_left _ hx) h
  exact subset_span (show q d ∈ G e from mem_union_right _ (mem_image_of_mem q
    (mem_filter.mpr ⟨mem_univ _,hm,ho,h⟩)))

#print axioms generators
end LECC.StartWeight

