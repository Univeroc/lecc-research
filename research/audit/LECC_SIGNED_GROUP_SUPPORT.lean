import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Necessary pairs of supports relative to one edge
The hypothesis of vanishing weighted moments is about outgoing choices,
not the existence of a simultaneous list coloring.
-/
namespace LECC.SupportPair
open Finset
variable {E C V W : Type}

def support (L : E → Finset C) (c : C) : Set E := {e | c ∈ L e}

theorem mustReplace {L : E → Finset C} {a : C} {e f : E}
    (h : (L e).card ≤ (L f).card)
    (u : e ∈ support L a) (v : f ∉ support L a) :
    ∃ b, f ∈ support L b ∧ e ∉ support L b := by
  by_contra! bad
  have sub : L f ⊆ L e := by
    intro b p
    exact bad b p
  have eq := eq_of_subset_of_card_le sub h
  exact v (show a ∈ L f from eq.symm ▸ (show a ∈ L e from u))

def needed (pool : Set (Set E)) (R : Set E → Set E → Prop)
    (X : Set E) (e f : E) (A : Set E) : Prop :=
  A ∈ pool ∧ R X A ∧ f ∈ A ∧ e ∉ A

/-- A pruning step with any pairwise necessary relation, allowing b = c. -/
theorem twoWitnesses {L : E → Finset C} {a : C} {e f g : E}
    {pool : Set (Set E)} {R : Set E → Set E → Prop}
    (admit : ∀ b, (support L b).Nonempty → support L b ∈ pool)
    (pair : ∀ b c, (support L b).Nonempty → (support L c).Nonempty →
              R (support L b) (support L c))
    (hf : (L e).card ≤ (L f).card) (hg : (L e).card ≤ (L g).card)
    (u : e ∈ support L a) (v : f ∉ support L a) (w : g ∉ support L a) :
    ∃ A B, needed pool R (support L a) e f A ∧
           needed pool R (support L a) e g B ∧ R A B := by
  obtain ⟨b,ub,vb⟩ := mustReplace hf u v
  obtain ⟨c,uc,vc⟩ := mustReplace hg u w
  have ha : (support L a).Nonempty := ⟨_,u⟩
  have hb : (support L b).Nonempty := ⟨_,ub⟩
  have hc : (support L c).Nonempty := ⟨_,uc⟩
  exact ⟨_,_,⟨admit b hb,pair a b ha hb,ub,vb⟩,
             ⟨admit c hc,pair a c ha hc,uc,vc⟩,pair b c hb hc⟩

variable [Fintype W]

def moment (weight : W → ℤ) (x y : W → ℤ) := ∑ s, weight s * (x s * y s)

theorem mixed (weight a b c d : W → ℤ)
    (h : moment weight (fun s => a s + c s) (fun s => b s + d s) = 0)
    (i : moment weight a b = 0) (j : moment weight c d = 0) :
    ∑ s, weight s * (a s * d s + c s * b s) = 0 := by
  calc
    _ = moment weight (fun s => a s + c s) (fun s => b s + d s) -
          moment weight a b - moment weight c d := by
      unfold moment
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      ring
    _ = 0 := by rw [h,i,j]; ring

#print axioms mustReplace
#print axioms twoWitnesses
#print axioms mixed
end LECC.SupportPair
