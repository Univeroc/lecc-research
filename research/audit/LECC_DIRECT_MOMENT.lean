import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs

namespace LECC.DirectMoment
open Finset
variable {C E : Type} [Fintype C]

def moment (R : (C → ℚ) → (E → ℚ)) (F : (E → ℚ) → ℚ)
    (w z : C → ℚ) := F (R z) + ∑ i, w i * (z i)^2

theorem detect [DecidableEq C] (R : (C → ℚ) → (E → ℚ))
    (F : (E → ℚ) → ℚ) (w u : C → ℚ) (c : C)
    (hu : ∀ z, R (z + u) = R z) (hc : u c = 1) (hw : w c ≠ 0) :
    ∃ z, moment R F w z ≠ 0 := by
  let v : C → ℚ := fun i => if i = c then 1 else 0
  have eq : moment R F w (v + u) - moment R F w v -
      (moment R F w u - moment R F w 0) = 2 * w c := by
    unfold moment
    simp only [hu, show R u = R 0 by simpa using hu 0, Pi.add_apply, Pi.zero_apply,
      add_sub_add_left_eq_sub]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
      sum_eq_single c]
    · simp [v, hc]; ring
    · intro i _ hi
      simp [v, hi]
    · simp
  by_contra h
  push Not at h
  simp [h, hw] at eq

#print axioms detect
end LECC.DirectMoment



