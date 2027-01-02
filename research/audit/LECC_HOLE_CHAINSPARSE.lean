import LECC_HOLE_CHAINJUMP
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A sparse right vertex and uniqueness of the second port under the two-star hypothesis -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m n : E} {o o' : E → ℕ}
namespace Stripe

theorem Bank.surplus (H : Bank g L k e c a P B) (sel : Z ⊆ tips g (region g L e c) B) :
    Z.card < (bank g (region g L e c) (fun x => ¬ B x)).card := by
  rcases eq_empty_or_nonempty Z with eq|ne
  · obtain ⟨_,v,ee,_,bv⟩ := H.cut (i := e) startMem
    rw [eq,card_empty]
    exact card_pos.mpr ⟨v,bankMem.mpr ⟨⟨e,startMem,by simp [ee]⟩,bv⟩⟩
  exact (H.forest sel ne).trans_le (card_le_card (bankSubset chosenSub))

theorem Bank.sparse (H : Bank g L k e c a P B) (sel : Z ⊆ tips g (region g L e c) B) :
    ∃ v ∈ bank g (region g L e c) (fun x => ¬ B x),
      (arms g (chosen g (region g L e c) Z) v).card ≤ 1 := by
  let R := bank g (region g L e c) (fun x => ¬ B x)
  let D := chosen g (region g L e c) Z
  have sub : Z ⊆ bank g (region g L e c) B := fun _ h => (tipMem.mp (sel h)).1
  have sum := edgeCount (H.cut.restrict (T := region g L e c) (X := D) chosenSub)
  rw [groupLeft H.cut sub] at sum
  have pairs (x) (hx : x ∈ Z) : (arms g D x).card = 2 := by
    rw [groupAll H.cut sub x (by rw [groupLeft H.cut sub]; exact hx)]
    exact (tipMem.mp (sel hx)).2
  rw [sum_congr rfl pairs,sum_const,smul_eq_mul] at sum
  by_contra! no
  have all (v) (hv : v ∈ R) : 2 ≤ (arms g D v).card := no v hv
  have eq : bank g D (fun x => ¬ B x) = R := by
    apply Subset.antisymm (bankSubset chosenSub)
    intro v hv
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (arms g D v).card by have := all v hv; omega)
    exact bankMem.mpr ⟨⟨i,(arm.mp hi).1,(arm.mp hi).2⟩,(bankMem.mp hv).2⟩
  have ct := edgeCount (H.cut.restrict (X := D) chosenSub).swap
  rw [eq] at ct
  have lo : (∑ _v ∈ R, 2 : ℕ) ≤ ∑ v ∈ R, (arms g D v).card := sum_le_sum all
  rw [ct,sum_const,smul_eq_mul] at lo
  have h : Z.card < R.card := H.surplus sel
  omega

structure Duo (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P B : V → Prop) (Z : Finset V) : Prop where
  good : Bank g L k e c a P B
  sel : Z ⊆ tips g (region g L e c) B
  few : (bank g (region g L e c) B \ Z).card ≤ 2

theorem Duo.side (A : Duo g L k e c a P B Z)
    (hi : i ∈ region g L e c) (ni : i ∉ chosen g (region g L e c) Z) :
    ∃ x ∈ bank g (region g L e c) B \ Z, x ∈ g i := by
  obtain ⟨x,_,eq,bx,_⟩ := A.good.cut hi
  have xi : x ∈ g i := by simp [eq]
  exact ⟨x,mem_sdiff.mpr ⟨bankMem.mpr ⟨⟨i,hi,xi⟩,bx⟩,
    fun h => ni (chosenMem.mpr ⟨hi,x,h,xi⟩)⟩,xi⟩

theorem Duo.single (A : Duo g L k e c a P B Z)
    (tr : Travel g L e c i d) (ni : i ∉ chosen g (region g L e c) Z)
    (hj : j ∈ region g L e c) (nj : j ∉ chosen g (region g L e c) Z)
    (ji : j ≠ i) (ja : d j = a)
    (hf : f ∈ region g L e c) (nf : f ∉ chosen g (region g L e c) Z)
    (fi : f ≠ i) (fa : d f = a) : j = f := by
  obtain ⟨u,hu,ui⟩ := A.side tr.here ni
  obtain ⟨v,hv,vj⟩ := A.side hj nj
  obtain ⟨w,hw,wf⟩ := A.side hf nf
  have miss := (A.good.loses.which A.good.cut A.good.big tr ui
    (bankMem.mp (mem_sdiff.mp hu).1).2).2
  have uv : u ≠ v := fun he => miss ⟨j,hj,ji,he.symm ▸ vj,ja⟩
  have uw : u ≠ w := fun he => miss ⟨f,hf,fi,he.symm ▸ wf,fa⟩
  by_contra ne
  have vw : v ≠ w := fun he => tr.ne A.good.loses.base ji fi
    ⟨ne,v,vj,he.symm ▸ wf⟩ (ja.trans fa.symm)
  have sub : ({u,v,w} : Finset V) ⊆ bank g (region g L e c) B \ Z :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have bd := (card_le_card sub).trans A.few
  rw [card_insert_of_notMem (by simp [uv,uw]),card_pair vw] at bd
  omega

#print axioms Bank.sparse
#print axioms Duo.single

end Stripe

end
end LECC.Hole
