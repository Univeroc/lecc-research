import DIRECT_HALF_PATH
import Mathlib.Combinatorics.Hall.Finite
namespace LECC.JointPivot
open Finset
open scoped Classical
theorem move (X S D : Finset ℕ) (a : X.card ≤ D.card) (b : S.card ≤ D.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f X ∧ ∀ x ∈ X, f x ∈ D ∧ (x = f x ∨ x ∉ S ∨ f x ∉ S) := by
  let T (x : ↥X) := D.filter fun y => x.val = y ∨ x.val ∉ S ∨ y ∉ S
  have hall (U : Finset ↥X) : U.card ≤ (U.biUnion T).card := by
    let Y := U.image Subtype.val
    have eq : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
    by_cases h : Y ⊆ S
    · by_cases e : U.Nonempty
      · obtain ⟨u,hu⟩ := e
        have sub : D ⊆ U.biUnion T ∪ (S \ Y) := by
          intro z hz
          by_cases m : z ∈ Y
          · obtain ⟨v,hv,rfl⟩ := mem_image.mp m
            exact mem_union_left _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hz,.inl rfl⟩⟩)
          by_cases s : z ∈ S
          · exact mem_union_right _ (mem_sdiff.mpr ⟨s,m⟩)
          exact mem_union_left _ (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hz,.inr (.inr s)⟩⟩)
        have le := (card_le_card sub).trans (card_union_le _ _)
        rw [card_sdiff_of_subset h] at le
        have := card_le_card h
        omega
      · simp [not_nonempty_iff_eq_empty.mp e]
    · obtain ⟨z,m,n⟩ := not_subset.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      have sub : D ⊆ U.biUnion T := fun _ hz =>
        mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hz,.inr (.inl n)⟩⟩
      rw [← eq]
      exact (card_le_card (show Y ⊆ X by
        intro x hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        exact y.property)).trans (a.trans (card_le_card sub))
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨fun x => if h : x ∈ X then f ⟨x,h⟩ else 0,?_,?_⟩
  · intro x hx y hy h
    change x ∈ X at hx
    change y ∈ X at hy
    simp only [dite_eq_left hx,dite_eq_left hy] at h
    exact congrArg Subtype.val (inj h)
  · intro x hx
    simp only [dite_eq_left hx]
    exact mem_filter.mp (mem ⟨x,hx⟩)
#print axioms move
def Sized (W : Finset ℕ) : Steps → Finset ℕ → Prop
  | [], X => X ⊆ W
  | (s,d)::p, _ => W.card ≤ d.card ∧ s.card ≤ d.card ∧ Sized W p d

theorem transport (W X : Finset ℕ) (p : Steps) (h : Sized W p X)
    (A : Finset ℕ) (sub : A ⊆ X) (size : A.card = W.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f A ∧ ∀ x ∈ A, f x ∈ W ∧ reach p x (f x) := by
  induction p generalizing X A with
  | nil => exact ⟨id,Set.injOn_id _,fun _ m => ⟨h (sub m),rfl⟩⟩
  | cons e p ih =>
    obtain ⟨s,d⟩ := e
    obtain ⟨a,b,c⟩ := h
    obtain ⟨f,i,m⟩ := move A s d (size.le.trans a) b
    have eq : (A.image f).card = W.card := (card_image_of_injOn i).trans size
    obtain ⟨g,j,n⟩ := ih d c (A.image f) (image_subset_iff.mpr fun x hx => (m x hx).1) eq
    have mem (x) (hx : x ∈ A) := mem_image_of_mem f hx
    refine ⟨g ∘ f,?_,?_⟩
    · intro x hx y hy e
      exact i hx hy (j (mem x hx) (mem y hy) e)
    · intro x hx
      exact ⟨(n _ (mem x hx)).1,f x,(m x hx).1,(m x hx).2,(n _ (mem x hx)).2⟩

theorem autoFull (W : Finset ℕ) (p : Steps) (h : Sized W p W) : Full p W := by
  obtain ⟨f,i,m⟩ := transport W W p h W (Subset.refl _) rfl
  refine ⟨f,i,m,?_⟩
  have eq : W.image f = W := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun x hx => (m x hx).1) (card_image_of_injOn i).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (show x ∈ W.image f from eq.symm ▸ hx)
  exact ⟨y,hy,(m y hy).2⟩
#print axioms autoFull
theorem twoSized (W : Finset ℕ) (p q : Steps) (odd : W.card % 2 = 1)
    (hp : Sized W p W) (hq : Sized W q W) :
    ∃ x ∈ W, reach p x x ∧ reach q x x :=
  twoOdd p q W odd (autoFull W p hp) (autoFull W q hq)
#print axioms twoSized
end LECC.JointPivot
