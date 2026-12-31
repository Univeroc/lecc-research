import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat

/-!
# Acceptance statement for offline list edge colouring

Each element of the finite edge type is a separate edge. Its unordered
endpoints do not identify parallel edges. Colours are natural numbers, which
can encode the finite union of all lists. This file specifies the conjecture
and checks two equivalent formulations. It does not prove the conjecture.

The chromatic-index formulation follows the public statement
OMA.S_wpc_list_edge_colouring_conjecture.main.
-/

namespace LECC.General

def Adj {V E : Type} (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Proper {V E : Type} (ends : E → Sym2 V) (c : E → ℕ) : Prop :=
  ∀ e f, Adj ends e f → c e ≠ c f

noncomputable def chromaticIndex {V E : Type} (ends : E → Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}

/-- The full target with optimal ordinary edge chromatic index. -/
def Target : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

/-- The same target with a supplied ordinary \(k\)-edge colouring. -/
def TargetWithWitness : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ k : ℕ, (∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, k ≤ (L e).card) →
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e ∈ L e

private theorem optimalWitness {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  classical
  have h : {k : ℕ | ∃ c : E → ℕ, Proper ends c ∧ ∀ e, c e < k}.Nonempty := by
    let ix := Fintype.equivFin E
    refine ⟨Fintype.card E, fun e => (ix e).val, ?_, fun e => (ix e).isLt⟩
    intro e f hef hEq
    exact hef.1 (ix.injective (Fin.ext hEq))
  exact Nat.sInf_mem h

theorem target_iff_targetWithWitness : Target ↔ TargetWithWitness := by
  classical
  constructor
  · intro proveOptimal V E _ ends noLoops k ordinary L large
    have hχ : chromaticIndex ends ≤ k := Nat.sInf_le ordinary
    have subsets : ∀ e, ∃ a : Finset ℕ, a ⊆ L e ∧ a.card = chromaticIndex ends :=
      fun e => Finset.exists_subset_card_eq (hχ.trans (large e))
    choose S hsub hcard using subsets
    obtain ⟨c, proper, inS⟩ := proveOptimal V E ends noLoops S hcard
    exact ⟨c, proper, fun e => hsub e (inS e)⟩
  · intro proveFromWitness V E _ ends noLoops L sizes
    exact proveFromWitness V E ends noLoops (chromaticIndex ends) (optimalWitness ends) L
      (fun e => (sizes e).ge)

#print axioms target_iff_targetWithWitness

end LECC.General
