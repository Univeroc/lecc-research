import Mathlib.Data.Finset.Card

/-! Local algebra of the two-layer splice. The lists at a matched pair of
copies have at least r+2 common entries. A transverse edge only needs to
avoid its copied boundary value and the at most r incident colours on Q. -/
namespace LECC.Layers
open Finset
variable {C : Type} [DecidableEq C]

theorem room (A B : Finset C) (r s : ℕ)
    (h : r + s ≤ A.card) (hB : B.card ≤ s) :
    r ≤ (A \ B).card := by
  have hu : A ⊆ (A \ B) ∪ B := by
    intro x hx
    by_cases hx' : x ∈ B <;> simp [hx, hx']
  have h₁ := card_le_card hu
  have h₂ := card_union_le (A \ B) B
  omega

theorem commonRoom (L R : Finset C) (x y : C) (r : ℕ)
    (h : r + 2 ≤ (L ∩ R).card) :
    r ≤ ((L ∩ R) \ {x,y}).card := by
  apply room _ _ r 2 h
  have hi := card_insert_le x ({y} : Finset C)
  simpa using hi

theorem transverse (M Q : Finset C) (x : C) (r : ℕ)
    (hM : r + 2 ≤ M.card) (hQ : Q.card ≤ r) :
    ∃ z ∈ M, z ≠ x ∧ z ∉ Q := by
  have hi := card_insert_le x Q
  have h := room M (insert x Q) 1 (r+1) (by omega) (by omega)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp h
  exact ⟨z,(mem_sdiff.mp hz).1, by simpa using (mem_sdiff.mp hz).2⟩

#print axioms LECC.Layers.commonRoom
#print axioms LECC.Layers.transverse
end LECC.Layers
