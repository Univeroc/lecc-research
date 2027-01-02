import LECC_BOUNDARY_THREE

/-!
# Three-port rules as explicit certificates for gluing

The predicates below concern actual simultaneous extensions at the
three old vertices. No list for the three eventual cut edges occurs in
the construction of the polynomial on this side.
-/

noncomputable section
namespace LECC.Boundary.Three
open Finsupp MvPolynomial Finset LECC.General
open scoped Classical

/-- The determinant with i-th column (1, xᵢ − aᵢ, xᵢ² − aᵢ xᵢ + bᵢ). -/
def translated (a b : Ix → ℚ) : P :=
  det 1 + (quad (a 1 - a 2) (a 2 - a 0) +
    lin (a 0 * (a 2 - a 1) + b 1 - b 2) (a 1 * (a 0 - a 2) + b 2 - b 0) +
    scalar (a 0 * (b 2 - b 1) + a 1 * (b 0 - b 2) + a 2 * (b 1 - b 0)))

theorem translated_leading (a b : Ix → ℚ) : Leading (translated a b) := by
  unfold translated
  refine ⟨.cube 1 one_ne_zero, _, rfl, .inr ?_⟩
  apply Nat.lt_succ_of_le
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    exact max_le (quad_bound _ _) ((lin_bound _ _).trans (by decide))
  · exact (scalar_bound _).trans (by decide)

theorem evalTerm (x : Ix → ℚ) (i j k : ℕ) (s : ℚ) :
    eval x (term i j k s) = s * x 0 ^ i * x 1 ^ j * x 2 ^ k := by
  unfold term idx
  rw [monomial_add_single, monomial_add_single, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, eval_X, eval_C]

theorem evalTranslated (a b x : Ix → ℚ) :
    eval x (translated a b) =
      (x 0 ^ 2 - a 0 * x 0 + b 0) * ((x 2 - a 2) - (x 1 - a 1)) +
      (x 1 ^ 2 - a 1 * x 1 + b 1) * ((x 0 - a 0) - (x 2 - a 2)) +
      (x 2 ^ 2 - a 2 * x 2 + b 2) * ((x 1 - a 1) - (x 0 - a 0)) := by
  simp only [translated, det, quad, lin, scalar, map_add, evalTerm]
  ring

theorem evalPairs (d x : Ix → ℚ) :
    eval x (translated d 0) =
      (x 1 - d 1) * (x 2 - d 2) * (x 2 - x 1) +
      (x 2 - d 2) * (x 0 - d 0) * (x 0 - x 2) +
      (x 0 - d 0) * (x 1 - d 1) * (x 1 - x 0) := by
  simp only [evalTranslated, Pi.zero_apply]
  ring

theorem evalDistinct (x : Ix → ℚ) :
    eval x (translated 0 0) =
      (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
  simp only [evalPairs, Pi.zero_apply]
  ring

/-- Three alternatives for a relation of actual admissible triples.
In the second alternative either ignored name can be repeated when needed. -/
inductive PortRule (H : (Ix → ℕ) → Prop) : Prop where
  | distinct (ok : ∀ y, y 0 ≠ y 1 → y 0 ≠ y 2 → y 1 ≠ y 2 → H y)
  | one (u v : Ix → ℕ) (ok : ∀ y, (∃ i, y i ≠ u i ∧ y i ≠ v i) → H y)
  | two (d : Ix → ℕ) (ok : ∀ y, (∃ i j, y i ≠ d i ∧ y j ≠ d j ∧ y i ≠ y j) → H y)

theorem boxHit (u v y : Ix → ℕ) (z : ℕ → ℚ)
    (nz : eval (z ∘ y) (translated (fun i => z (u i) + z (v i))
      (fun i => z (u i) * z (v i))) ≠ 0) :
    ∃ i, y i ≠ u i ∧ y i ≠ v i := by
  by_contra bad
  have root (i : Ix) : z (y i) ^ 2 - (z (u i) + z (v i)) * z (y i) +
      z (u i) * z (v i) = 0 := by
    by_cases hu : y i = u i
    · rw [hu]
      ring
    have hv : y i = v i := by
      by_contra hv
      exact bad ⟨i, hu, hv⟩
    rw [hv]
    ring
  apply nz
  simp only [evalTranslated, Function.comp_apply, root, zero_mul, zero_add]

theorem twoHit (d y : Ix → ℕ) (z : ℕ → ℚ)
    (nz : eval (z ∘ y) (translated (z ∘ d) 0) ≠ 0) :
    ∃ i j, y i ≠ d i ∧ y j ≠ d j ∧ y i ≠ y j := by
  by_contra bad
  have van (i j : Ix) :
      (z (y i) - z (d i)) * (z (y j) - z (d j)) * (z (y j) - z (y i)) = 0 := by
    by_cases hi : y i = d i
    · simp [hi]
    by_cases hj : y j = d j
    · simp [hj]
    have eq : y i = y j := by
      by_contra eq
      exact bad ⟨i, j, hi, hj, eq⟩
    simp [eq]
  apply nz
  simp only [evalPairs, Function.comp_apply, van, zero_add]

theorem PortRule.translate {H : (Ix → ℕ) → Prop} (r : PortRule H) (z : ℕ → ℚ) :
    ∃ a b : Ix → ℚ, ∀ y, eval (z ∘ y) (translated a b) ≠ 0 → H y := by
  cases r with
  | distinct ok =>
    refine ⟨0, 0, ?_⟩
    intro y nz
    rw [evalDistinct] at nz
    apply ok
    · intro he
      exact nz (by simp [he])
    · intro he
      exact nz (by simp [he])
    · intro he
      exact nz (by simp [he])
  | one u v ok =>
    exact ⟨(fun i => z (u i) + z (v i)), (fun i => z (u i) * z (v i)),
      fun y nz => ok y (boxHit u v y z nz)⟩
  | two d ok =>
    exact ⟨z ∘ d, 0, fun y nz => ok y (twoHit d y z nz)⟩

variable {V W E F : Type} (g : E → Sym2 V) (b : Ix → V) (L : E → Finset ℕ)
  (h : F → Sym2 W) (d : Ix → W) (M : F → Finset ℕ)

theorem portCertificate (z : ℕ → ℚ)
    (rule : PortRule (fun y => ∃ f, Side g b L y f)) :
    ∃ R, Reads g b L z R ∧ Leading R := by
  obtain ⟨a, c, side⟩ := rule.translate z
  exact ⟨translated a c, side, translated_leading a c⟩

theorem glueFromPortRule {z : ℕ → ℚ} (hz : Function.Injective z)
    (rule : PortRule (fun y => ∃ f, Side g b L y f))
    {S : P} (c : Reads h d M z S) (s : Leading S)
    (T : Ix → Finset ℕ) (sz : ∀ i, 3 ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e := by
  obtain ⟨R, a, r⟩ := portCertificate g b L z rule
  exact glueThree g b L h d M hz a c r s T sz

theorem glueFromBothRules
    (rule : PortRule (fun y => ∃ f, Side g b L y f))
    (other : PortRule (fun y => ∃ f, Side h d M y f))
    (T : Ix → Finset ℕ) (sz : ∀ i, 3 ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e := by
  have hz : Function.Injective (fun n : ℕ => (n : ℚ)) := Nat.cast_injective
  obtain ⟨S, c, s⟩ := portCertificate h d M (fun n : ℕ => (n : ℚ)) other
  exact glueFromPortRule g b L h d M hz rule c s T sz

#print axioms translated_leading
#print axioms evalTerm
#print axioms evalTranslated
#print axioms evalPairs
#print axioms evalDistinct
#print axioms boxHit
#print axioms twoHit
#print axioms PortRule.translate
#print axioms portCertificate
#print axioms glueFromPortRule
#print axioms glueFromBothRules
end LECC.Boundary.Three
end
