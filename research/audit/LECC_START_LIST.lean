import LECC_START_INDEPENDENT
import Mathlib.Data.Fintype.EquivFin

namespace LECC.StartWeight
open Finset Submodule
open scoped Classical
variable {E N : Type} [Fintype E]

def palette (L : E → Finset ℕ) := univ.biUnion L

noncomputable def countCol (L : E → Finset ℕ) (rows : N → Finset E) (k : ℕ)
    (c : ℕ) (n : N) : ℚ :=
  (k : ℚ) * ((rows n).filter (fun e => c ∈ L e)).card -
    (univ.filter (fun e => c ∈ L e)).card

set_option maxHeartbeats 300000 in
theorem listStart (L : E → Finset ℕ) (rows : N → Finset E) (k : ℕ)
    (size : ∀ e, (L e).card = k) (w y : E → ℚ)
    (B : E → Finset (Option N → ℚ)) (t : ℚ) (hw : ∀ e, 0 ≤ w e)
    (dual : ∀ c ∈ palette L, (∑ e, w e * (if c ∈ L e ∧
      aug (countCol L rows k) c ∉ span ℚ (B e : Set (Option N → ℚ))
      then (1 : ℚ) else 0)) ≤ ∑ e, y e * (if c ∈ L e then 1 else 0))
    (gap : (∑ e, w e * (B e).card) + (k : ℚ) * ∑ e, y e < t * ∑ e, w e) :
    ∃ e, 0 < w e ∧ ∃ p : Fin k ≃ ↥(L e), ∃ J : Finset (Fin k), (k : ℚ) - t < J.card ∧
      ∃ u : J → Fin k → ℚ, LinearIndependent ℚ u ∧
        ∀ j, ∑ i, u j i = 0 ∧ ∀ n, ∑ i, u j i * countCol L rows k (p i).val n = 0 := by
  let p : ∀ e, Fin k ≃ ↥(L e) := fun e => (Fintype.equivFinOfCardEq (α := ↥(L e)) (by simp [size])).symm
  have sub (e : E) : L e ⊆ palette L :=
    fun _ h => mem_biUnion.mpr ⟨e,mem_univ _,h⟩
  let pick : E → Fin k → ↥(palette L) := fun e i => ⟨(p e i).val,sub e (p e i).property⟩
  let inc : E → ↥(palette L) → ℚ := fun e c => if c.val ∈ L e then 1 else 0
  have cover (e : E) : ∑ c, ((1 : ℕ) : ℚ) * inc e c = Fintype.card (Fin k) := by
    have eq : (palette L).filter (fun c => c ∈ L e) = L e := by
      ext c
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub e h,h⟩⟩
    have h := Finset.sum_attach (palette L) (fun c => if c ∈ L e then (1 : ℚ) else 0)
    conv_rhs at h => rw [← Finset.sum_filter,eq]
    simpa [inc,size] using h
  obtain ⟨e,he,J,hJ,u,hu,h⟩ := independentStart (I := Fin k) (D := ↥(palette L)) (N := N) w (fun _ => 1) y
    (fun c : ↥(palette L) => countCol L rows k c.val) B (fun e c => c.val ∈ L e)
    inc t pick (fun e i => ⟨by decide,(p e i).property⟩) hw cover
    (fun c => by
      have hd := dual c.val c.property
      unfold aug at hd ⊢
      simpa only [inc, ite_mul, mul_ite, mul_one, mul_zero] using hd) (by simpa using gap)
  exact ⟨e,he,p e,J,by simpa using hJ,u,hu,h⟩

#print axioms listStart
end LECC.StartWeight



