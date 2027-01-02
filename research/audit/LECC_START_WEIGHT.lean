import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace LECC.StartWeight
open Finset
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]

theorem interchange (w : E → ℚ) (m : D → ℚ) (a : E → D → ℚ) :
    (∑ e, w e * ∑ d, m d * a e d) = ∑ d, m d * ∑ e, w e * a e d := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => mul_left_comm _ _ _

theorem start (w rank dim : E → ℚ) (m : D → ℚ) (y : F → ℚ)
    (a : E → D → ℚ) (inc : F → D → ℚ) (k threshold : ℚ)
    (hw : ∀ e, 0 ≤ w e) (hm : ∀ d, 0 ≤ m d)
    (cover : ∀ f, ∑ d, m d * inc f d = k)
    (bound : ∀ e, rank e ≤ dim e + ∑ d, m d * a e d)
    (dual : ∀ d, ∑ e, w e * a e d ≤ ∑ f, y f * inc f d)
    (gap : (∑ e, w e * dim e) + k * ∑ f, y f < threshold * ∑ e, w e) :
    ∃ e, 0 < w e ∧ rank e < threshold := by
  by_contra! bad
  have h : threshold * ∑ e, w e ≤ ∑ e, w e * (dim e + ∑ d, m d * a e d) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [mul_comm threshold]
    rcases (hw e).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((bad e h).trans (bound e)) (hw e)
  simp only [mul_add, sum_add_distrib] at h
  rw [interchange w m a] at h
  have g := sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (dual d) (hm d)
  rw [← interchange y m inc] at g
  simp only [cover, ← Finset.sum_mul] at g
  rw [mul_comm _ k] at g
  linarith

#print axioms start
end LECC.StartWeight
