import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-!
# Low moments of the two possible products in a pair test
The field need not carry an order. The two multipliers need not be nonnegative.
-/
namespace LECC.SignedPairs
open Finset
variable {K : Type} [Field K] [CharZero K]

/- A difference of two-point moments before division by the total mass. -/
omit [CharZero K] in
theorem centered (b c x y z w : K) :
    (b+c) * (b*x*z + c*y*w) - (b*x + c*y) * (b*z + c*w) =
    b*c*(x-y)*(z-w) := by
  ring

/-- The five scalar equations arise from X, Y, X², Y² and XY.
The right side represents the uniform sum over the k possible omissions. -/
theorem impossible {k : ℕ} (hk : 3 ≤ k) (b c x y z w : K)
    (mass : b + c = (k : K))
    (ex : b*x + c*y = (k : K) - 1)
    (ez : b*z + c*w = (k : K) - 1)
    (xx : b*x*(x-1) + c*y*(y-1) = 0)
    (zz : b*z*(z-1) + c*w*(w-1) = 0)
    (xz : b*x*z + c*y*w = (k : K) - 2) : False := by
  have x2 : b*x*x+c*y*y = (k : K)-1 := by
    rw [← ex]
    exact sub_eq_zero.mp (by rw [← xx]; ring)
  have z2 : b*z*z+c*w*w = (k : K)-1 := by
    rw [← ez]
    exact sub_eq_zero.mp (by rw [← zz]; ring)
  have a := centered b c x y x y
  have d := centered b c z w z w
  have m := centered b c x y z w
  rw [mass,x2,ex] at a
  rw [mass,z2,ez] at d
  rw [mass,xz,ex,ez] at m
  have bad : (k : K) * ((k : K)-2) = 0 := by
    calc
      _ = ((k : K)*(k-1)-(k-1)*(k-1))*((k : K)*(k-1)-(k-1)*(k-1))
          - ((k : K)*(k-2)-(k-1)*(k-1))*((k : K)*(k-2)-(k-1)*(k-1)) := by ring
      _ = 0 := by rw [congrArg₂ (· * ·) a d,m]; ring
  rcases mul_eq_zero.mp bad with zero|two
  · have : k = 0 := Nat.cast_eq_zero.mp zero
    omega
  · have eq : (k : K) = ((2 : ℕ) : K) := by simpa using sub_eq_zero.mp two
    have : k = 2 := Nat.cast_injective eq
    omega

/-- In the equal-table case the sum of the two exponents must be integral. -/
theorem noIntegral {d : ℕ} (hd : 2 ≤ d) (z : ℤ)
    (eq : (d : K) * (z : K) = (d : K) - 1) : False := by
  have he : (d : ℤ) * z = (d : ℤ) - 1 := by
    apply Int.cast_injective (α := K)
    simpa using eq
  by_cases u : z ≤ 0
  · have le := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) u
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.natCast_nonneg d)
    omega

/-- Two distinct name coordinates. The vector records mass, the negative
linear coefficients, twice the diagonal quadratics, and the mixed coefficient
in the product of two binomial series. -/
def jet (x y : K) : Fin 6 → K := fun i =>
  if i = 0 then 1 else if i = 1 then x else if i = 2 then y else
  if i = 3 then x * (x-1) else if i = 4 then y * (y-1) else x*y

variable {I : Type} [Fintype I] [DecidableEq I]

def keep (i d : I) : K := if i=d then 0 else 1

omit [CharZero K] in
theorem keepSum (d : I) : (∑ i, keep i d : K) = (Fintype.card I : K)-1 := by
  have aux (i : I) : (keep i d : K) = 1 - (if i=d then 1 else 0) := by
    by_cases h : i=d <;> simp [keep,h]
  simp only [aux,sum_sub_distrib,Fintype.sum_ite_eq',sum_const,card_univ,nsmul_eq_mul,mul_one]

omit [CharZero K] in
theorem keepSq (d : I) : (∑ i, keep i d * (keep i d-1) : K) = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : i=d <;> simp [keep,h]

omit [CharZero K] in
theorem keepMixed {d e : I} (ne : d ≠ e) :
    (∑ i, keep i d * keep i e : K) = (Fintype.card I : K)-2 := by
  have aux (i : I) : (keep i d * keep i e : K) = keep i d - (if i=e then 1 else 0) := by
    by_cases h : i=e
    · subst i; simp [keep,Ne.symm ne]
    · simp [show (keep i e : K) = 1 by simp [keep,h],h]
  simp only [aux,sum_sub_distrib,keepSum,Fintype.sum_ite_eq']
  ring

theorem noTwoJets {d e : I} (ne : d ≠ e) (size : 3 ≤ Fintype.card I)
    (b c x y z w : K)
    (eq : ∀ j, b * jet x z j + c * jet y w j =
        ∑ i, jet (keep i d) (keep i e) j) : False := by
  have mass := eq 0
  have ex := eq 1
  have ez := eq 2
  have xx := eq 3
  have zz := eq 4
  have xz := eq 5
  simp [jet] at mass
  simp only [jet,show (1 : Fin 6) ≠ 0 by decide,ite_false,ite_true,keepSum] at ex
  simp [jet,keepSum] at ez
  simp [jet,keepSq] at xx zz
  simp [jet,keepMixed ne] at xz
  refine impossible size b c x y z w mass ex ez ?_ ?_ ?_
  · simpa only [mul_assoc] using xx
  · simpa only [mul_assoc] using zz
  · simpa only [mul_assoc] using xz

#print axioms centered
#print axioms impossible
#print axioms noIntegral
#print axioms keepSum
#print axioms keepSq
#print axioms keepMixed
#print axioms noTwoJets
end LECC.SignedPairs
