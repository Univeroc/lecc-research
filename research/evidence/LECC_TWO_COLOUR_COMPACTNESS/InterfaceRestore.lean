import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Basic

/-! The algebraic read-back at a merged vertex. Graph operations and counting
    the lost interfaces are outside this file. The row type R is also used
    to index the common palette, using any fixed numbering of that palette. -/
namespace LECC.Interface
open Finset
variable {I R C : Type}

theorem extendPins (s : Finset I) (u v : I → R)
    (hu : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j)
    (hv : ∀ i ∈ s, ∀ j ∈ s, v i = v j → i = j) :
    ∃ p : Equiv.Perm R, ∀ i ∈ s, p (u i) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert a s ha ih =>
    have inc : ∀ i ∈ s, i ∈ insert a s := fun i hi => mem_insert_of_mem hi
    obtain ⟨p, hp⟩ := ih
      (fun i hi j hj => hu i (inc i hi) j (inc j hj))
      (fun i hi j hj => hv i (inc i hi) j (inc j hj))
    refine ⟨p.trans (Equiv.swap (p (u a)) (v a)), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact Equiv.swap_apply_left _ _
    have ne : i ≠ a := by rintro rfl; exact ha h
    have h₁ : p (u i) ≠ p (u a) :=
      fun e => ne (hu i hi a (mem_insert_self _ _) (p.injective e))
    have h₂ : p (u i) ≠ v a :=
      fun e => ne (hv i hi a (mem_insert_self _ _) ((hp i h).symm.trans e))
    exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans (hp i h)

/-- Every exterior edge at the merged vertex has a distinct row and colour.
    Each interior row adjacent to it must avoid its actual colour. -/
theorem restore (s : Finset I) (row : I → R) (ext : I → C) (pal : R → C)
    (hrow : ∀ i ∈ s, ∀ j ∈ s, row i = row j → i = j)
    (hext : ∀ i ∈ s, ∀ j ∈ s, ext i = ext j → i = j)
    (hpal : Function.Injective pal) :
    ∃ p : Equiv.Perm R, ∀ i ∈ s, ∀ r, r ≠ row i → pal (p r) ≠ ext i := by
  classical
  let v : I → R := fun i =>
    if h : ∃ r, pal r = ext i then Classical.choose h else row i
  let t := s.filter (fun i => ∃ r, pal r = ext i)
  have good : ∀ i ∈ t, pal (v i) = ext i := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact (congrArg pal (dite_eq_left h)).trans (Classical.choose_spec h)
  have ins : ∀ i ∈ t, i ∈ s := fun i hi => (mem_filter.mp hi).1
  obtain ⟨p, hp⟩ := extendPins t row v
    (fun i hi j hj => hrow i (ins i hi) j (ins j hj))
    (fun i hi j hj e => hext i (ins i hi) j (ins j hj)
      ((good i hi).symm.trans ((congrArg pal e).trans (good j hj))))
  refine ⟨p, ?_⟩
  intro i hi r hne eq
  have it : i ∈ t := mem_filter.mpr ⟨hi, p r, eq⟩
  exact hne (p.injective ((hpal (eq.trans (good i it).symm)).trans (hp i it).symm))

#print axioms LECC.Interface.restore
end LECC.Interface
