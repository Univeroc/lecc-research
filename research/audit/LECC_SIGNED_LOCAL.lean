import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# A sum of signed local choices and a simultaneous assignment

For each local factor the top part is given by a finite list of monomials.
Only selections whose exponents add to the requested target contribute. All
local corrections with strictly lower total degree disappear. This file uses
Mathlib's combinatorial Nullstellensatz over a domain.
-/

open Finset MvPolynomial
open scoped Classical

namespace LECC.Signed
noncomputable section

variable {E I T K : Type} [CommRing K]

def score [Fintype I] [Fintype T] (d : I → T → E →₀ ℕ)
    (w : I → T → K) (t : E →₀ ℕ) : K :=
  ∑ z : I → T, if ∑ i, d i (z i) = t then ∏ i, w i (z i) else 0

def part [Fintype T] (d : T → E →₀ ℕ) (w : T → K) : MvPolynomial E K :=
  ∑ j, monomial (d j) (w j)

private theorem prodMonomial (s : Finset I) (d : I → E →₀ ℕ) (w : I → K) :
    (∏ i ∈ s, monomial (d i) (w i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty, prod_empty, monomial_zero', C_1]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, monomial_mul_monomial]

theorem score_eq [Fintype I] [Fintype T] (d : I → T → E →₀ ℕ)
    (w : I → T → K) (t : E →₀ ℕ) :
    (∏ i, part (d i) (w i)).coeff t = score d w t := by
  unfold part score
  rw [Fintype.prod_sum, coeff_sum]
  refine sum_congr rfl ?_
  intro z _
  rw [prodMonomial univ (fun i => d i (z i)) (fun i => w i (z i)), coeff_monomial]

theorem degreePart [Fintype T] {d : T → E →₀ ℕ} (w : T → K)
    {n : ℕ} (deg : ∀ j, (d j).degree ≤ n) : (part d w).totalDegree ≤ n := by
  exact totalDegree_finsetSum_le (fun j _ => (totalDegree_monomial_le _ _).trans (deg j))

private theorem lowerProduct (s : Finset I) (p q : I → MvPolynomial E K)
    (n : I → ℕ) (hp : ∀ i, (p i).totalDegree ≤ n i)
    (hq : ∀ i, (q i - p i).totalDegree < n i) (hs : s.Nonempty) :
    ((∏ i ∈ s, q i) - ∏ i ∈ s, p i).totalDegree < ∑ i ∈ s, n i := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simpa using hq i
    rw [show q i * (∏ j ∈ s, q j) - p i * (∏ j ∈ s, p j) =
      (q i - p i) * (∏ j ∈ s, q j) + p i * ((∏ j ∈ s, q j) - ∏ j ∈ s, p j) by ring]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    apply max_lt
    · apply lt_of_le_of_lt (totalDegree_mul _ _)
      refine Nat.add_lt_add_of_lt_of_le (hq i) ?_
      refine (totalDegree_finsetProd _ _).trans (sum_le_sum ?_)
      intro j _
      calc
        (q j).totalDegree = (q j - p j + p j).totalDegree := by rw [sub_add_cancel]
        _ ≤ _ := totalDegree_add _ _
        _ ≤ n j := max_le (hq j).le (hp j)
    · exact lt_of_le_of_lt (totalDegree_mul _ _) (Nat.add_lt_add_of_le_of_lt (hp i) (ih h))

variable [Fintype I] [Fintype T]

/-- Lower-order terms of the local factors do not change the top coefficient. -/
theorem coeffProduct (d : I → T → E →₀ ℕ) (w : I → T → K) (t : E →₀ ℕ)
    (n : I → ℕ) (q : I → MvPolynomial E K)
    (tot : ∑ i, n i = t.degree)
    (deg : ∀ i j, (d i j).degree ≤ n i)
    (low : ∀ i, (q i - part (d i) (w i)).totalDegree < n i) :
    (∏ i, q i).coeff t = score d w t := by
  rw [← score_eq]
  let p (i : I) := part (d i) (w i)
  rcases isEmpty_or_nonempty I with h|h
  · simp
  have hp (i : I) : (p i).totalDegree ≤ n i := degreePart (w i) (deg i)
  have hlt := lowerProduct univ p q n hp low univ_nonempty
  rw [tot] at hlt
  rw [← sub_eq_zero, ← coeff_sub]
  exact coeff_eq_zero_of_totalDegree_lt hlt

theorem nonzeroProduct [Finite E] [IsDomain K] (d : I → T → E →₀ ℕ)
    (w : I → T → K) (t : E →₀ ℕ) (n : I → ℕ) (q : I → MvPolynomial E K)
    (tot : ∑ i, n i = t.degree) (deg : ∀ i j, (d i j).degree ≤ n i)
    (low : ∀ i, (q i - part (d i) (w i)).totalDegree < n i)
    (ok : score d w t ≠ 0) (L : E → Finset K) (big : ∀ e, t e < (L e).card) :
    ∃ x : E → K, (∀ e, x e ∈ L e) ∧ ∀ i, eval x (q i) ≠ 0 := by
  have nz : (∏ i, q i).coeff t ≠ 0 := by rw [coeffProduct d w t n q tot deg low]; exact ok
  have exactDegree : (∏ i, q i).totalDegree = t.degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr nz))
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← tot]
    refine sum_le_sum ?_
    intro i _
    let p := part (d i) (w i)
    calc
      (q i).totalDegree = (q i - p + p).totalDegree := by rw [sub_add_cancel]
      _ ≤ _ := totalDegree_add _ _
      _ ≤ n i := max_le (low i).le (degreePart (w i) (deg i))
  obtain ⟨x,hx,hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    _ _ nz exactDegree L big
  rw [eval_prod] at hval
  refine ⟨x,hx,?_⟩
  intro i eq
  exact hval (prod_eq_zero (mem_univ i) eq)

#print axioms score_eq
#print axioms coeffProduct
#print axioms nonzeroProduct

end
end LECC.Signed
