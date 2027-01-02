import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
/-!
# A coefficient criterion for a simultaneous colouring at a boundary star

The key identity is a sum of squares in the top degree. The hypotheses
can be checked without any evaluation on the requested product of lists.
-/
open MvPolynomial Finsupp Finset
noncomputable section
namespace LECC.Boundary
variable {I : Type}
abbrev Exps (I : Type) := I →₀ ℕ
abbrev Poly (I : Type) := MvPolynomial I ℚ

open scoped Classical

/-- One coefficient of P as a function of the complementary power. -/
def reflected (P : Poly I) (t a : Exps I) : ℚ :=
  if a ≤ t then P.coeff (t - a) else 0

/-- A finite linear combination of translates of the reversed top row of P.
The equality is required only on the nonzero leading monomials of Q. -/
def TopSpan (P Q : Poly I) (k : ℕ) : Prop :=
  ∃ (T : Finset (Exps I)) (w : Exps I → ℚ),
    (∀ t ∈ T, t.degree = Q.totalDegree + P.totalDegree ∧ ∀ i, t i < k) ∧
    ∀ a ∈ Q.support, a.degree = Q.totalDegree →
      Q.coeff a = ∑ t ∈ T, w t * reflected P t a

theorem shiftedCoeff (P Q : Poly I) (t : Exps I) :
    (Q * P).coeff t = ∑ a ∈ Q.support, Q.coeff a * reflected P t a := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_monomial_mul']
  unfold reflected
  split <;> simp

theorem expBound {P : Poly I} {a : Exps I} (h : a ∈ P.support) :
    a.degree ≤ P.totalDegree := by
  simpa only [Finsupp.degree_apply, Finsupp.sum] using MvPolynomial.le_totalDegree h

theorem topExists (Q : Poly I) (nq : Q ≠ 0) :
    ∃ a ∈ Q.support, a.degree = Q.totalDegree := by
  have ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr nq
  obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup Q.support ne
    (fun s : Exps I => s.sum fun _ x => x)
  exact ⟨m,hm,by simpa only [Finsupp.degree_apply, Finsupp.sum, totalDegree] using e.symm⟩

theorem belowZero {P Q : Poly I} {a t : Exps I} (ha : a ∈ Q.support)
    (ht : t.degree = Q.totalDegree + P.totalDegree) (low : a.degree ≠ Q.totalDegree) :
    reflected P t a = 0 := by
  unfold reflected
  split
  next at' =>
    by_contra h
    have e := expBound (MvPolynomial.mem_support_iff.mpr h : t - a ∈ P.support)
    have add : (t-a).degree + a.degree = t.degree := by
      rw [← map_add, tsub_add_cancel_of_le at']
    have hq := expBound ha
    omega
  next => rfl

theorem boundedCoeff (P Q : Poly I) {k : ℕ} (h : TopSpan P Q k) (nq : Q ≠ 0) :
    ∃ t : Exps I, (Q * P).coeff t ≠ 0 ∧ (Q * P).totalDegree = t.degree ∧
      ∀ i, t i < k := by
  obtain ⟨T,w,ht,span⟩ := h
  let D := Q.support.filter (fun a => a.degree = Q.totalDegree)
  have pos : 0 < ∑ a ∈ D, Q.coeff a * Q.coeff a := by
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    obtain ⟨a,ha,eq⟩ := topExists Q nq
    exact ⟨a,mem_filter.mpr ⟨ha,eq⟩, mul_self_pos.mpr (MvPolynomial.mem_support_iff.mp ha)⟩
  have pr (t) (ht' : t ∈ T) :
      (Q * P).coeff t = ∑ a ∈ D, Q.coeff a * reflected P t a := by
    rw [shiftedCoeff]
    symm
    apply sum_subset (filter_subset _ _)
    intro a ha out
    rw [belowZero (P := P) ha (ht t ht').1 (fun e => out (mem_filter.mpr ⟨ha,e⟩)), mul_zero]
  have eq : (∑ a ∈ D, Q.coeff a * Q.coeff a) =
      ∑ t ∈ T, w t * (Q * P).coeff t := by
    calc
      _ = ∑ a ∈ D, ∑ t ∈ T, w t * (Q.coeff a * reflected P t a) := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
        conv_lhs => rhs; rw [span a ha1 ha2]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t h
        rw [pr t h, Finset.mul_sum]
  have found : ∃ t ∈ T, (Q * P).coeff t ≠ 0 := by
    by_contra! bad
    rw [eq, sum_eq_zero (fun t ht' => by rw [bad t ht', mul_zero])] at pos
    exact (lt_irrefl _ pos)
  obtain ⟨t,ht',ok⟩ := found
  refine ⟨t,ok,le_antisymm ?_ (expBound (MvPolynomial.mem_support_iff.mpr ok)),(ht t ht').2⟩
  rw [(ht t ht').1]
  exact totalDegree_mul Q P

theorem extendGrid [Fintype I] (P Q : Poly I) {k : ℕ} (h : TopSpan P Q k) (nq : Q ≠ 0)
    (S : I → Finset ℚ) (sz : ∀ i, k ≤ (S i).card) :
    ∃ x : I → ℚ, (∀ i, x i ∈ S i) ∧ eval x Q ≠ 0 ∧ eval x P ≠ 0 := by
  obtain ⟨t,ok,deg,bd⟩ := boundedCoeff P Q h nq
  obtain ⟨x,hx,nz⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (Q * P) t ok deg S (fun i => lt_of_lt_of_le (bd i) (sz i))
  rw [map_mul] at nz
  exact ⟨x,hx, left_ne_zero_of_mul nz, right_ne_zero_of_mul nz⟩

#print axioms shiftedCoeff
#print axioms expBound
#print axioms topExists
#print axioms belowZero
#print axioms boundedCoeff
#print axioms extendGrid

end LECC.Boundary
end
