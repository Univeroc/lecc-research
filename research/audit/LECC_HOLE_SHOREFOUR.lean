import LECC_HOLE_SHOREPAIR

/-! # Every such orbit requires more than nine interior edges -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop}
namespace Stripe

theorem Shore.four (A : Shore g L e c a P B) :
    3 < (bank g (region g L e c) (fun r => ¬ B r)).card := by
  by_contra! le
  obtain ⟨u,ut⟩ := card_pos.mp (A.three.symm ▸ (by decide : 0 < 3) :
    0 < (tips g (region g L e c) B).card)
  obtain ⟨j,oj,uj⟩ := A.outside ut
  obtain ⟨_,_,_,_,_,st⟩ := A.start ut oj uj
  obtain ⟨⟨x,xt,xu,same⟩,y,yt,yu,diff⟩ := st.bothTypes le
  obtain ⟨q,oq,yq⟩ := A.outside yt
  have ne := diff q oq yq
  have yx : y ≠ x := fun h => ne (same q oq (h ▸ yq))
  obtain ⟨_,_,_,_,_,sy⟩ := A.start yt oq yq
  obtain ⟨z,zt,zy,sz⟩ := (sy.bothTypes le).1
  have zu : z ≠ u := fun h => ne (sz j oj (h.symm ▸ uj)).symm
  have zx : z ≠ x := by
    intro h
    obtain ⟨f,of₁,zf⟩ := A.outside zt
    exact ne ((sz f of₁ zf).symm.trans (same f of₁ (h ▸ zf)))
  have sub : ({z,y,x,u} : Finset V) ⊆ tips g (region g L e c) B := by
    simp [insert_subset_iff,zt,yt,xt,ut]
  have bd := card_le_card sub
  rw [card_insert_of_notMem (by simp [zy,zx,zu]),
    card_insert_of_notMem (by simp [yx,yu]),card_pair xu,A.three] at bd
  omega

theorem Shore.many (A : Shore g L e c a P B) :
    9 < (region g L e c).card := by
  have col := edgeCount A.cut.swap
  rw [sum_congr (s₂ := bank g (region g L e c) (fun v => ¬ B v)) rfl A.full,
    sum_const,smul_eq_mul] at col
  have h := A.four
  omega

#print axioms Shore.four
#print axioms Shore.many

end Stripe

end
end LECC.Hole
