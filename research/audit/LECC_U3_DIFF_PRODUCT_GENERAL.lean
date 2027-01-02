import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Rational coefficient arrays in the truncated polynomial ring

An exponent is a function Fin k → Fin k. The `up` operator multiplies by one
monomial and drops overflows. The `down` operator lowers by a multi-index
without factorial weights. The two index lemmas verify its cut and its index.
The principal result is `vandermonde_divisor_nonzero`.
-/

open Finset
namespace LECC.DiffProduct
noncomputable section

variable {k : ℕ}
abbrev Exp (k : ℕ) := Fin k → Fin k
abbrev Poly (k : ℕ) := Exp k → ℚ

def rev (a : Exp k) : Exp k := fun i => Fin.rev (a i)
def sub (a b : Exp k) : Exp k :=
  fun i => ⟨(a i).val - (b i).val, (Nat.sub_le _ _).trans_lt (a i).isLt⟩

def up (F : Poly k) (b a : Exp k) : ℚ :=
  if b ≤ a then F (sub a b) else 0

/-- Coefficient of the truncated product at the output exponent a. -/
def mul (G F : Poly k) (a : Exp k) : ℚ :=
  ∑ b, G b * up F b a

def down (F : Poly k) (b x : Exp k) : ℚ :=
  if x ≤ rev b then F (rev (sub (rev b) x)) else 0

/-- A rational linear combination of all bounded lowering shifts of F. -/
def Generated (F G : Poly k) : Prop :=
  ∃ c : Poly k, ∀ x, G x = ∑ b, c b * down F b x

/-- At a surviving index, this is exactly lowering without coefficients. -/
theorem down_index (b x : Exp k) (h : x ≤ rev b) (i : Fin k) :
    ((rev (sub (rev b) x)) i).val = (b i).val + (x i).val := by
  have hi : (x i).val ≤ k - ((b i).val + 1) := by
    simpa only [rev, Fin.val_rev] using (Fin.le_def.mp (h i))
  simp only [rev, sub, Fin.val_rev]
  omega

theorem down_bound (b x : Exp k) :
    x ≤ rev b ↔ ∀ i, (b i).val + (x i).val < k := by
  simp only [Pi.le_def, rev, Fin.le_def, Fin.val_rev]
  exact forall_congr' fun i => by omega

theorem rev_rev (b : Exp k) : rev (rev b) = b := by
  funext i
  exact Fin.rev_rev (b i)

/-- Two monomial multiplications commute, including overflow. -/
theorem up_up (F : Poly k) (b x a : Exp k) :
    up (up F b) x a = up (up F x) b a := by
  have hh : x ≤ a ∧ b ≤ sub a x ↔ b ≤ a ∧ x ≤ sub a b := by
    simp only [Pi.le_def, sub, Fin.le_def]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨fun i => by specialize u i; specialize v i; omega,
             fun i => by specialize u i; specialize v i; omega⟩
    · rintro ⟨u,v⟩
      exact ⟨fun i => by specialize u i; specialize v i; omega,
             fun i => by specialize u i; specialize v i; omega⟩
  have hs : sub (sub a x) b = sub (sub a b) x := by
    funext i
    apply Fin.ext
    simp only [sub, Nat.sub_sub, Nat.add_comm (x i).val (b i).val]
  simp only [up, ← ite_and, hh, hs]

theorem up_mul (G F : Poly k) (x a : Exp k) :
    up (mul G F) x a = ∑ b, G b * up (up F b) x a := by
  by_cases hx : x ≤ a
  · simp only [up, hx, ite_true, mul]
  · simp only [up, hx, ite_false, mul_zero, sum_const_zero]

theorem convolution_swap (G Q F : Poly k) : mul G (mul Q F) = mul Q (mul G F) := by
  funext a
  change (∑ b, G b * up (mul Q F) b a) = ∑ x, Q x * up (mul G F) x a
  simp only [up_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro b _
  rw [up_up, mul_left_comm]

def reflection (F : Poly k) : Poly k := fun b => F (rev b)

theorem pairing (G F : Poly k) (b : Exp k) :
    mul G (reflection F) (rev b) = ∑ x, G x * down F b x := by
  simp only [mul, up, reflection, down]

theorem generated_nonzero (F G : Poly k) (hg : Generated F G) (hn : G ≠ 0) :
    mul G (reflection F) ≠ 0 := by
  intro hzero
  have hpair (b : Exp k) : ∑ x, G x * down F b x = 0 := by
    rw [← pairing, hzero]
    rfl
  obtain ⟨c, hc⟩ := hg
  have hsq : ∑ x, G x * G x = 0 := by
    calc
      _ = ∑ x, G x * (∑ b, c b * down F b x) := by
        apply sum_congr rfl
        intro x _
        rw [← hc]
      _ = ∑ b, c b * (∑ x, G x * down F b x) := by
        simp only [Finset.mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro x _
        exact mul_left_comm _ _ _
      _ = 0 := by simp only [hpair, mul_zero, sum_const_zero]
  apply hn
  funext x
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (univ : Finset (Exp k))) => mul_self_nonneg (G i))).mp hsq x (mem_univ _)
  exact mul_self_eq_zero.mp hz

theorem divisor_nonzero (P G F Q : Poly k) (hg : Generated P G) (hn : G ≠ 0)
    (hd : reflection P = mul Q F) : mul G F ≠ 0 := by
  intro hzero
  apply generated_nonzero P G hg hn
  rw [hd, convolution_swap, hzero]
  funext a
  simp [mul, up]

/-! The Vandermonde has coefficient zero at any repeated exponent.
At permutations, the product of pair signs is the permutation sign. -/

def pairSign (a b : Fin k) : ℚ :=
  if a = b then 0 else if a < b then 1 else -1

def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  univ.filter fun p => p.1 < p.2

def delta (k : ℕ) : Poly k := fun a =>
  ∏ p ∈ pairs k, pairSign (a p.1) (a p.2)

theorem pairSign_rev (a b : Fin k) :
    pairSign (Fin.rev a) (Fin.rev b) = (-1 : ℚ) * pairSign a b := by
  rcases lt_trichotomy a b with h | h | h
  · simp [pairSign, Fin.rev_lt_rev, h.ne, h, h.not_gt]
  · subst b
    simp [pairSign]
  · simp [pairSign, Fin.rev_lt_rev, h.ne', h, h.not_gt]

theorem delta_rev (a : Exp k) :
    reflection (delta k) a = (-1 : ℚ) ^ (pairs k).card * delta k a := by
  simp only [reflection, rev, delta, pairSign_rev, prod_mul_distrib, prod_const]

theorem mul_delta_rev (G : Poly k) (a : Exp k) :
    mul G (reflection (delta k)) a = (-1 : ℚ) ^ (pairs k).card * mul G (delta k) a := by
  simp only [mul, up, delta_rev, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : b ≤ a
  · simp only [h, ite_true, mul_left_comm (G b)]
  · simp [h]

theorem vandermonde_nonzero (G : Poly k) (hg : Generated (delta k) G) (hn : G ≠ 0) :
    mul G (delta k) ≠ 0 := by
  intro hzero
  apply generated_nonzero (delta k) G hg hn
  funext a
  rw [mul_delta_rev, hzero]
  exact mul_zero _

theorem vandermonde_divisor_nonzero (G F Q : Poly k)
    (hg : Generated (delta k) G) (hn : G ≠ 0) (hd : delta k = mul Q F) :
    mul G F ≠ 0 := by
  intro hzero
  apply vandermonde_nonzero G hg hn
  rw [hd, convolution_swap, hzero]
  funext a
  simp [mul, up]

#print axioms down_index
#print axioms down_bound
#print axioms rev_rev
#print axioms up_up
#print axioms up_mul
#print axioms convolution_swap
#print axioms pairing
#print axioms generated_nonzero
#print axioms divisor_nonzero
#print axioms pairSign_rev
#print axioms delta_rev
#print axioms mul_delta_rev
#print axioms vandermonde_nonzero
#print axioms vandermonde_divisor_nonzero

end
end LECC.DiffProduct
