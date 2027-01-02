import LECC_HOLE_CHAINSTRIP

/-! # An endpoint has its matching edge frozen outside the strip -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

namespace Strip

theorem whole (F : Strip g L k e c a P B Z m o u)
    (p : Walk g L (chosen g (region g L e c) Z) m o i d)
    (hv : v ∈ bank g (spanOf g L e c Z m o) (fun x => ¬ B x)) :
    Hit g (region g L e c) i d a v := by
  have tr := F.base.append p.travel
  obtain ⟨⟨h,hh,vh⟩,bv⟩ := bankMem.mp hv
  by_cases vi : v ∈ g i
  · obtain ⟨y,_,eq,byy,_⟩ := F.banked.cut tr.here
    have yi : y ∈ g i := by simp [eq]
    exact F.banked.loses.oneEnd tr yi vi (fun h => bv (h ▸ byy))
      (F.banked.loses.which F.banked.cut F.banked.big tr yi byy).2
  exact F.banked.loses.off tr ⟨h,sub hh,vh⟩ vi

theorem status (F : Strip g L k e c a P B Z m o u)
    (hv : v ∈ bank g (spanOf g L e c Z m o) (fun x => ¬ B x)) :
    (arms g (spanOf g L e c Z m o) v).card =
       if Hit g (spanOf g L e c Z m o) m o a v then 2 else 1 := by
  obtain ⟨⟨i,hi,vi⟩,bv⟩ := bankMem.mp hv
  obtain ⟨d,p⟩ := chainMem.mp hi
  have tr := F.base.append p.travel
  obtain ⟨h,hr,he,vh,ha⟩ := F.whole p hv
  have ai : i ∈ arms g (spanOf g L e c Z m o) v := arm.mpr ⟨hi,vi⟩
  split
  · rename_i h₀
    obtain ⟨j,hj,jm,vj,ja⟩ := h₀
    have hc : h ∈ spanOf g L e c Z m o := by
      by_contra no
      have hm : h ≠ m := fun e => no (e.symm ▸ F.first)
      have hj' : h ≠ j := fun e => no (e.symm ▸ hj)
      exact F.base.ne F.banked.loses.base hm jm ⟨hj',v,vh,vj⟩
        (((p.frozen no).symm.trans ha).trans ja.symm)
    have ss : ({h,i} : Finset E) ⊆ arms g (spanOf g L e c Z m o) v :=
      insert_subset (arm.mpr ⟨hc,vh⟩) (singleton_subset_iff.mpr ai)
    have low := card_le_card ss
    rw [card_pair he] at low
    exact le_antisymm (F.right hv) low
  rename_i no
  apply le_antisymm _ (card_pos.mpr ⟨i,ai⟩)
  have base : Walk g L (chosen g (region g L e c) Z) m o m o :=
    .start (chosenMem.mpr ⟨F.base.here,u,F.uz,F.um⟩)
  obtain ⟨j,hj,jm,vj,ja⟩ := F.whole base hv
  have nj : j ∉ spanOf g L e c Z m o := fun y => no ⟨j,y,jm,vj,ja⟩
  apply card_le_one.mpr
  have single ⦃f⦄ (hf : f ∈ arms g (spanOf g L e c Z m o) v) : f = i := by
    obtain ⟨fc,vf⟩ := arm.mp hf
    by_contra fi
    have ji : j ≠ i := fun h => nj (h.symm ▸ hi)
    have fj : f ≠ j := fun h => nj (h ▸ fc)
    exact tr.ne F.banked.loses.base fi ji ⟨fj,v,vf,vj⟩
      ((F.only p vi bv fc vf fi).trans ((p.frozen nj).trans ja).symm)
  exact fun _ y _ z => (single y).trans (single z).symm

end Strip

#print axioms Strip.status

end Stripe

end
end LECC.Hole
