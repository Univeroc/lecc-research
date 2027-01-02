import LECC_HOLE_SHOREENDS

/-! # A smaller graph keeping every original exterior incidence -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {l r : E → V} {Z : Finset V}
namespace Stripe

open Splice.Tree (Edge net spoke)

abbrev Ex (T : Finset E) := {i : E // i ∉ T}

def liftTip (Z : Finset V) : Option (↥Z) ⊕ (↥Z) → V ⊕ Option (↥Z)
  | .inl none => .inr none
  | .inl (some i) => .inl i.val
  | .inr i => .inr (some i)

theorem liftInject (Z : Finset V) : Function.Injective (liftTip Z) := by
  rintro ((_ | i)|i) ((_ | j)|j) <;> simp [liftTip]

theorem liftOld (Z : Finset V) (v : V) (p : Edge (↥Z)) :
    Sum.inl v ∈ (net (↥Z) p).map (liftTip Z) ↔ ∃ x : Z, x.val = v ∧ spoke (↥Z) x ∈ net (↥Z) p := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨(_|_)|i,m,eq⟩
    · contradiction
    · exact ⟨_,Sum.inl.inj eq,m⟩
    contradiction
  rintro ⟨x,rfl,m⟩
  exact ⟨spoke _ x,m,rfl⟩

def replace (g : E → Sym2 V) (T : Finset E) (Z : Finset V) :
    Ex T ⊕ Edge (↥Z) → Sym2 (V ⊕ Option (↥Z))
  | .inl h => (g h.val).map Sum.inl
  | .inr p => (net (↥Z) p).map (liftTip Z)

omit [Fintype E] in
theorem noLoop (nl : ∀ i, ¬ (g i).IsDiag) (T : Finset E) (Z : Finset V) :
    ∀ i, ¬ (replace g T Z i).IsDiag := by
  rintro (h|p) eq
  · exact nl _ ((Sym2.isDiag_map Sum.inl_injective).mp eq)
  exact Splice.bipFree _ _ _ ((Sym2.isDiag_map (liftInject Z)).mp eq)

theorem short (size : Z.card = 3) (hi : 9 < T.card) :
    Fintype.card (Ex T ⊕ Edge (↥Z)) < Fintype.card E := by
  have three : Fintype.card (↥Z) = 3 := (Fintype.card_coe _).trans size
  have sub : T.card ≤ Fintype.card E := card_le_univ _
  rw [Fintype.card_sum,Splice.Tree.size three]
  have sz : Fintype.card (Ex T) = Fintype.card E - T.card := by
    rw [← Fintype.card_coe T]
    exact Fintype.card_subtype_compl (fun i => i ∈ T)
  omega

#print axioms liftOld
#print axioms noLoop
#print axioms short

end Stripe

end
end LECC.Hole
