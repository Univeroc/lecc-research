import LECC_SIGNED_LOCAL

/-!
# Avoiding three noncollinear pairs on a product of finite sets

A quadratic correction uses two units of degree on just one variable.
The other variable costs no degree in the leading term. This argument is
over a domain, with no division, and needs no graph assumptions.
-/

open MvPolynomial Finset
open scoped Classical

namespace LECC.ThreePoints
noncomputable section
variable {E A : Type} [CommRing A]

def det (x y u v w z : A) : A :=
  (z - y) * (u - x) - (w - x) * (v - y)

def curve (a b : E) (x y u v w z : A) : MvPolynomial E A :=
  C (det x y u v w z) * ((X a - C x) * (X a - C u)) -
    C ((w - x) * (w - u)) *
      ((X b - C y) * C (u - x) - (X a - C x) * C (v - y))

theorem vanishes (a b : E) (x y u v w z : A) (h : E → A)
    (hit : (h a = x ∧ h b = y) ∨ (h a = u ∧ h b = v) ∨ (h a = w ∧ h b = z)) :
    eval h (curve a b x y u v w z) = 0 := by
  rcases hit with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp only [curve,eval_sub,eval_mul,eval_X,eval_C,ha,hb,det] <;> ring

theorem curveTop [Nontrivial A] (a b : E) (x y u v w z : A) :
    (curve a b x y u v w z -
      monomial (Finsupp.single a 2) (det x y u v w z)).totalDegree ≤ 1 := by
  let d := det x y u v w z
  let s := (w - x) * (w - u)
  have id : curve a b x y u v w z - monomial (Finsupp.single a 2) d =
      C (s * (v - y) - d * (u + x)) * X a - C (s * (u - x)) * X b +
        C (d * x * u + s * (y * (u - x) - x * (v - y))) := by
    rw [show monomial (Finsupp.single a 2) d = C d * X a ^ 2 by
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one]]
    unfold curve
    change C d * ((X a - C x) * (X a - C u)) - C s * _ - _ = _
    simp only [map_mul,map_add,map_sub]
    ring
  rw [id]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    apply max_le <;> apply (totalDegree_mul _ _).trans <;>
      simp only [totalDegree_C,totalDegree_X,zero_add,le_refl]
  simp only [totalDegree_C, Nat.zero_le]

variable [IsDomain A]

/-- This lets an extra condition be imposed on the same grid. -/
theorem extend {P Q : MvPolynomial E A} {t s : E →₀ ℕ} {d : A}
    (nz : P.coeff t ≠ 0) (deg : P.totalDegree ≤ t.degree)
    (hd : d ≠ 0) (low : (Q - monomial s d).totalDegree < s.degree) :
    (P * Q).coeff (t+s) ≠ 0 ∧ (P * Q).totalDegree = (t+s).degree := by
  have hlt : (P * (Q - monomial s d)).totalDegree < (t+s).degree := by
    rw [map_add]
    exact lt_of_le_of_lt (totalDegree_mul _ _) (Nat.add_lt_add_of_le_of_lt deg low)
  have eq : (P * (Q - monomial s d)).coeff (t+s) = 0 :=
    coeff_eq_zero_of_totalDegree_lt hlt
  rw [mul_sub,coeff_sub,sub_eq_zero,coeff_mul_monomial] at eq
  have h : (P * Q).coeff (t+s) ≠ 0 := eq.symm ▸ mul_ne_zero nz hd
  refine ⟨h,le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr h))⟩
  have bd : Q.totalDegree ≤ s.degree := by
    calc
      _ = (Q - monomial s d + monomial s d).totalDegree := by rw [sub_add_cancel]
      _ ≤ _ := totalDegree_add _ _
      _ ≤ _ := max_le low.le (totalDegree_monomial_le _ _)
  rw [map_add]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add deg bd)

theorem avoid [Finite E] (P : MvPolynomial E A) (t : E →₀ ℕ)
    (nz : P.coeff t ≠ 0) (deg : P.totalDegree ≤ t.degree)
    (a b : E) (x y u v w z : A) (nd : det x y u v w z ≠ 0)
    (S : E → Finset A) (big : ∀ e, (t + Finsupp.single a 2 : E →₀ ℕ) e < (S e).card) :
    ∃ h : E → A, (∀ e, h e ∈ S e) ∧ eval h P ≠ 0 ∧
      ¬ ((h a = x ∧ h b = y) ∨ (h a = u ∧ h b = v) ∨ (h a = w ∧ h b = z)) := by
  have low := curveTop a b x y u v w z
  have less : (curve a b x y u v w z -
      monomial (Finsupp.single a 2) (det x y u v w z)).totalDegree <
      (Finsupp.single a 2 : E →₀ ℕ).degree := by
    rw [Finsupp.degree_single]
    exact Nat.lt_succ_of_le low
  obtain ⟨nonzero,exactD⟩ := extend nz deg nd less
  obtain ⟨h,hS,hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _
    nonzero exactD S big
  rw [eval_mul,mul_ne_zero_iff] at hp
  exact ⟨h,hS,hp.1,fun hit => hp.2 (vanishes a b x y u v w z h hit)⟩

#print axioms extend
#print axioms avoid

end
end LECC.ThreePoints
