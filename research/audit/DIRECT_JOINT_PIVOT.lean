import Mathlib.Data.Finset.Max
namespace LECC.JointPivot
open Finset
theorem joint {I A : Type} (W : Finset A) (ne : W.Nonempty)
    (R T : I → A → A → Prop) (rank : A → ℕ)
    (sub : ∀ i x y, T i x y → R i x y)
    (off : ∀ i x y, x ≠ y → R i x y → T i x y)
    (incoming : ∀ i x, x ∈ W → ∃ y ∈ W, R i y x)
    (order : ∀ i x y, x ∈ W → y ∈ W → rank x ≤ rank y → ∀ z, T i y z → T i x z) :
    ∃ x ∈ W, ∀ i, R i x x := by
  obtain ⟨x,hx,minimal⟩ := W.exists_min_image rank ne
  refine ⟨x,hx,?_⟩
  intro i
  obtain ⟨y,hy,h⟩ := incoming i x hx
  by_cases e : y = x
  · subst y
    exact h
  exact sub i x x (order i x y hx hy (minimal y hy) x (off i y x e h))
#print axioms joint
end LECC.JointPivot
