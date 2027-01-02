import LECC_HOLE_SHOREPASS

/-! # Two distinct partners supplying the same colour on the smaller shore -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop}
namespace Stripe

theorem Start.partner (A : Start g L e c a P B u v w i f j d)
    (le : (bank g (region g L e c) (fun r => ¬ B r)).card ≤ 3)
    (left : Hit g (region g L e c) i d t v)
    (right : Hit g (region g L e c) i d t w) (skip : d f ≠ t) :
    ∃ x ∈ tips g (region g L e c) B, x ≠ u ∧
      ∃ h ∈ region g L e c, x ∈ g h ∧ (v ∈ g h ∨ w ∈ g h) ∧ h ≠ i ∧ d h = t := by
  obtain ⟨p,hp,pi,vp,cp⟩ := left
  obtain ⟨q,hq,qi,wq,cq⟩ := right
  have pq : p ≠ q := fun he => A.vw (A.shore.cut.swap.unique hp vp
    (he.symm ▸ wq) A.bv A.bw)
  obtain ⟨x,_,ep,bx,_⟩ := A.shore.cut hp
  obtain ⟨y,_,eq,byy,_⟩ := A.shore.cut hq
  have xp : x ∈ g p := by simp [ep]
  have yq : y ∈ g q := by simp [eq]
  have xy : x ≠ y := fun he => A.tr.ne A.shore.loses.base pi qi
    ⟨pq,x,xp,he.symm ▸ yq⟩ (cp.trans cq.symm)
  have xu : x ≠ u := fun he => skip (A.tipOnly hp (he ▸ xp) pi ▸ cp)
  have yu : y ≠ u := fun he => skip (A.tipOnly hq (he ▸ yq) qi ▸ cq)
  by_cases xt : x ∈ tips g (region g L e c) B
  · exact ⟨x,xt,xu,p,hp,xp,.inl vp,pi,cp⟩
  by_cases yt : y ∈ tips g (region g L e c) B
  · exact ⟨y,yt,yu,q,hq,yq,.inr wq,qi,cq⟩
  have sub : insert x (insert y (tips g (region g L e c) B)) ⊆ bank g (region g L e c) B :=
    insert_subset (bankMem.mpr ⟨⟨p,hp,xp⟩,bx⟩) (insert_subset
      (bankMem.mpr ⟨⟨q,hq,yq⟩,byy⟩) (filter_subset ..))
  have bound := card_le_card sub
  rw [card_insert_of_notMem (by simp [xy,xt]),card_insert_of_notMem yt,A.shore.three] at bound
  have big := A.shore.big
  unfold Larger at big
  omega

theorem Start.bothTypes (A : Start g L e c a P B u v w i f j d)
    (le : (bank g (region g L e c) (fun r => ¬ B r)).card ≤ 3) :
    (∃ x ∈ tips g (region g L e c) B, x ≠ u ∧
        ∀ q, q ∉ region g L e c → x ∈ g q → c q = c j) ∧
    (∃ x ∈ tips g (region g L e c) B, x ≠ u ∧
        ∀ q, q ∉ region g L e c → x ∈ g q → c q ≠ c j) := by
  constructor
  · have va := A.hit ⟨i,A.tr.here,A.vi⟩ (fun h => A.bv (h.symm ▸ A.bu))
    have wa := A.hit ⟨f,A.hf,A.wf⟩ (fun h => A.bw (h.symm ▸ A.bu))
    obtain ⟨x,hx,xu,h,hh,xh,loc,hi,eq⟩ := A.partner le va wa A.notA
    exact ⟨x,hx,xu,fun _ => A.atEither hh loc hi eq (bankMem.mp (tipMem.mp hx).1).2 xh⟩
  obtain ⟨p,hp,vp,cp⟩ := A.block
  obtain ⟨q,hq,wq,cq⟩ := A.otherBlock
  have pi : p ≠ i := fun h => (bandMem.mp hp).2.1 (h.symm ▸ A.ui)
  have qi : q ≠ i := fun h => (bandMem.mp hq).2.1 (h.symm ▸ A.ui)
  obtain ⟨x,hx,xu,h,hh,xh,_,hi,eq⟩ := A.partner le
    ⟨p,bandSub hp,pi,vp,cp⟩ ⟨q,bandSub hq,qi,wq,cq⟩ A.notOut
  have coin : Coin g L e c a x (c j) := ⟨A.extInfo.2,i,d,A.tr,h,hh,hi,xh,eq⟩
  exact ⟨x,hx,xu,fun _ o xq => (coin.other A.shore.loses.base o xq).symm⟩

#print axioms Start.bothTypes

end Stripe

end
end LECC.Hole
