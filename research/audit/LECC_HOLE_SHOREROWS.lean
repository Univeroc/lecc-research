import LECC_HOLE_SHORETWO

/-! # At least two different ordinary rows offer an outward slide after an interior repainting -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

variable {P : V → Prop}

theorem Shore.outAtTip (A : Shore g L e c a P B) (hu : u ∈ bank g (region g L e c) B)
    (oj : j ∉ region g L e c) (uj : u ∈ g j) : u ∈ tips g (region g L e c) B :=
  tipMem.mpr ⟨hu,le_antisymm
    (decArm (k := 2) (A.bound u) (mem_univ _) uj (subset_univ _) oj) (A.lower hu)⟩

theorem Shore.justOne (A : Shore g L e c a P B) (hu : u ∈ bank g (region g L e c) B)
    (oj : j ∉ region g L e c) (uj : u ∈ g j)
    (of₁ : f ∉ region g L e c) (uf : u ∈ g f) : j = f := by
  have eq : arms g univ u = insert j (arms g (region g L e c) u) := by
    symm
    have sub : insert j (arms g (region g L e c) u) ⊆ arms g univ u :=
      insert_subset (arm.mpr ⟨mem_univ _,uj⟩) (armsSub _ (subset_univ _))
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem (show j ∉ arms g (region g L e c) u from
      fun h => oj (arm.mp h).1)]
    have := A.lower hu
    exact (A.bound u).trans (by omega)
  have hf : f ∈ arms g univ u := arm.mpr ⟨mem_univ _,uf⟩
  rw [eq] at hf
  exact ((mem_insert.mp hf).resolve_right fun h => of₁ (arm.mp h).1).symm

theorem Shore.rowPair (A : Shore g L e c a P B) (pr : Proper g s) (bd : ∀ h, s h < 3)
    {l m : ℕ} (hl : l < 3) (hm : m < 3) (lm : l ≠ m) :
    ∃ j, (s j = l ∨ s j = m) ∧ Outward g L e c a j := by
  obtain ⟨u,hu,j,oj,uj,sj⟩ := A.loses.rowOutside A.cut A.big pr bd hl
  obtain ⟨v,hv,f,of₁,vf,sf⟩ := A.loses.rowOutside A.cut A.big pr bd hm
  have uv : u ≠ v := by
    rintro rfl
    exact lm (sj.symm.trans ((congrArg s (A.justOne hu oj uj of₁ vf)).trans sf))
  have ut := A.outAtTip hu oj uj
  have vt := A.outAtTip hv of₁ vf
  rcases A.separate ut vt uv oj uj of₁ vf with h|h
  · obtain ⟨_,_,_,_,_,st⟩ := A.start ut oj uj
    exact ⟨j,.inl sj,h.outward oj st.extInfo.2⟩
  obtain ⟨_,_,_,_,_,st⟩ := A.start vt of₁ vf
  exact ⟨f,.inr sf,h.outward of₁ st.extInfo.2⟩

theorem Shore.twoRows (A : Shore g L e c a P B) (pr : Proper g s) (bd : ∀ h, s h < 3) :
    ∃ i j, s i ≠ s j ∧ Outward g L e c a i ∧ Outward g L e c a j := by
  obtain ⟨i,hi,out⟩ := A.rowPair pr bd (l := 0) (m := 1) (by decide) (by decide) (by decide)
  rcases hi with eq|eq
  · obtain ⟨j,hj,yes⟩ :=
      A.rowPair pr bd (l := 1) (m := 2) (by decide) (by decide) (by decide)
    exact ⟨i,j,by omega,out,yes⟩
  obtain ⟨j,hj,yes⟩ :=
    A.rowPair pr bd (l := 0) (m := 2) (by decide) (by decide) (by decide)
  exact ⟨i,j,by omega,out,yes⟩

theorem outwardPair (A : Shortage g L 3 e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (full : ∀ v ∈ bank g (region g L e c) (fun x => ¬ B x),
      (arms g (region g L e c) v).card = 3)
    (pr : Proper g s) (bd : ∀ h, s h < 3) :
    ∃ i j, s i ≠ s j ∧ Outward g L e c a i ∧ Outward g L e c a j :=
  Shore.twoRows ⟨A,cut,big,full⟩ pr bd

#print axioms Shore.rowPair
#print axioms Shore.twoRows
#print axioms outwardPair

end Stripe

end
end LECC.Hole
