import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Two moments after merging true color variables
This checks the scalar step with the same mixing coefficients for different groups.
The two evaluated identities are premises, not axioms about graphs.
-/
namespace LECC.SignedGroups

variable {K : Type} [Field K] [CharZero K]

def fourth (a : K) := (a^2-1)*(a^2-4)

omit [CharZero K] in
theorem eliminate (a b r : K)
    (h : 3*(r*a^2 + (1-r)*b^2) = 2)
    (g : 3*(r*fourth a + (1-r)*fourth b) = 4) :
    2*(a^2+b^2-1) = 3*a^2*b^2 := by
  unfold fourth at g
  apply sub_eq_zero.mp
  calc
    _ = (3*(r*((a^2-1)*(a^2-4)) + (1-r)*((b^2-1)*(b^2-4))) - 4)
      - (a^2+b^2-5)*(3*(r*a^2+(1-r)*b^2)-2) := by ring
    _ = 0 := by rw [h,g]; ring

theorem integerSquares (a b : ℤ) (h : 2*(a^2+b^2-1) = 3*a^2*b^2) :
    (a^2 = 1 ∧ b^2 = 0) ∨ (a^2 = 0 ∧ b^2 = 1) := by
  have na := sq_nonneg a
  have nb := sq_nonneg b
  by_cases aa : a^2 = 0
  · right
    rw [aa] at h
    constructor
    · exact aa
    · linarith
  by_cases bb : b^2 = 0
  · left
    rw [bb] at h
    constructor
    · linarith
    · exact bb
  have x : 1 ≤ a^2 := by omega
  have y : 1 ≤ b^2 := by omega
  have z := mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y)
  exfalso
  linarith

theorem lock (a b : ℤ) (r : K)
    (h : 3*(r*(a:K)^2 + (1-r)*(b:K)^2) = 2)
    (g : 3*(r*fourth (a:K) + (1-r)*fourth (b:K)) = 4) :
    (a^2 = 1 ∧ b^2 = 0 ∧ 3*r = 2) ∨ (a^2 = 0 ∧ b^2 = 1 ∧ 3*r = 1) := by
  have s : 2*(a^2+b^2-1) = 3*a^2*b^2 := by
    apply Int.cast_injective (α := K)
    simpa using eliminate (a:K) (b:K) r h g
  rcases integerSquares a b s with ⟨x,y⟩ | ⟨x,y⟩
  · left
    refine ⟨x,y,?_⟩
    have u : (a:K)^2 = 1 := by simpa using congrArg (Int.cast (R := K)) x
    have v : (b:K)^2 = 0 := by simpa using congrArg (Int.cast (R := K)) y
    simpa [u,v] using h
  · right
    refine ⟨x,y,?_⟩
    have u : (a:K)^2 = 0 := by simpa using congrArg (Int.cast (R := K)) x
    have v : (b:K)^2 = 1 := by simpa using congrArg (Int.cast (R := K)) y
    have s' : 3*((1:K)-r) = 2 := by simpa [u,v] using h
    apply sub_eq_zero.mp
    calc
      _ = 2 - 3*(1-r) := by ring
      _ = 0 := by rw [s']; ring

theorem noSeven (x y : ℤ) (h : 3*(x^2+y^2) + 2*x*y = 7) : False := by
  have b : x^2 + y^2 ≤ 3 := by
    have w : 2*(x^2+y^2) ≤ 7 := by linarith [sq_nonneg (x+y)]
    omega
  have low (a d : ℤ) (k : a^2 + d^2 ≤ 3) : -1 ≤ a ∧ a ≤ 1 := by
    have e : a^2 ≤ 3 := by linarith [sq_nonneg d]
    constructor
    · by_contra! neg
      have e' : a ≤ -2 := by omega
      nlinarith
    · by_contra! neg
      have e' : 2 ≤ a := by omega
      nlinarith
  have p := low x y b
  have q := low y x (by linarith)
  have e : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have f : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases e with rfl|rfl|rfl <;> rcases f with rfl|rfl|rfl <;> norm_num at h

/-- One group with multiplicities (1,1) in the same pair of tables. -/
structure One (a b : ℤ) (r : K) : Prop where
  one : 3*(r*(a:K)^2 + (1-r)*(b:K)^2) = 2
  two : 3*(r*fourth (a:K) + (1-r)*fourth (b:K)) = 4

/-- A group with (1,2) or (2,1), possibly from a different partition. -/
def Unequal (x y : ℤ) (r : K) : Prop :=
  3*((x:K)^2+(y:K)^2) + 2*(2*(3*r)-3)*(x:K)*(y:K) = 7

theorem noOtherPartition {a b x y : ℤ} {r : K}
    (s : One a b r) (u : Unequal x y r) : False := by
  unfold Unequal at u
  rcases lock a b r s.one s.two with ⟨_,_,j⟩|⟨_,_,j⟩
  · apply noSeven x y
    apply Int.cast_injective (α := K)
    rw [j] at u
    push_cast
    convert u using 1
    ring
  · apply noSeven x (-y)
    apply Int.cast_injective (α := K)
    rw [j] at u
    push_cast
    convert u using 1
    ring

omit [CharZero K] in
theorem gram (a b x y r : K) :
    (3*(r*a^2 + (1-r)*b^2))*(3*(r*x^2 + (1-r)*y^2)) -
    (3*(r*a*x + (1-r)*b*y))^2 = 9*r*(1-r)*(a*y-b*x)^2 := by
  ring

theorem noTwoOnes {a b x y : ℤ} {r : K} (s : One a b r) (t : One x y r)
    (m : 3*(r*(a:K)*(x:K) + (1-r)*(b:K)*(y:K)) = -1) : False := by
  have z : (3:K) ≠ 0 := by exact_mod_cast (show (3:ℕ) ≠ 0 by decide)
  have det := gram (a:K) (b:K) (x:K) (y:K) r
  rw [s.one,t.one,m] at det
  have same : a*y-b*x = 0 := by
    have diff (j : 3*r = 2) (k : 3*r = 1) : False := by
      have h : (2:K) = 1 := j.symm.trans k
      simp at h
    rcases lock a b r s.one s.two with ⟨_,u,i⟩|⟨u,_,i⟩ <;>
       rcases lock x y r t.one t.two with ⟨_,v,j⟩|⟨v,_,j⟩
    · rw [show b = 0 by nlinarith, show y = 0 by nlinarith]; ring
    · exact (diff i j).elim
    · exact (diff j i).elim
    · rw [show a = 0 by nlinarith, show x = 0 by nlinarith]; ring
  have w : (a:K)*y-(b:K)*x = 0 := by simpa using congrArg (Int.cast (R := K)) same
  rw [w] at det
  apply z
  calc
    _ = 2*2-(-1:K)^2 := by ring
    _ = 0 := by rw [det]; ring

#print axioms eliminate
#print axioms integerSquares
#print axioms lock
#print axioms noSeven
#print axioms noOtherPartition
#print axioms gram
#print axioms noTwoOnes
end LECC.SignedGroups
