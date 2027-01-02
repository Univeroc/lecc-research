import LECC_HOLE_SHOREJOIN

/-! # If an outside edge cannot be exposed, the other two tips have the same colour -/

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

theorem Start.forced (A : Start g L e c a P B u v w i f j d) (no : ¬ Reopen g L e c a j) :
    Forced g (below g L e c a) B (band g (region g L e c) u d a) (c j) v := by
  refine ⟨A.bv,A.one,?_⟩
  intro b good
  by_contra n
  have free : Avoid g (band g (region g L e c) u d a) b (c j) v :=
    fun z hz vz eq => n ⟨z,hz,vz,eq⟩
  obtain ⟨h,hh,wh,eq⟩ := A.otherBlock
  obtain ⟨s,ok,sh,avoid⟩ :=
    A.bandGood.guard hh wh eq A.bw A.otherOne A.bv A.one A.vw good free
  apply no (A.reopen ok avoid ?_)
  intro f hf wf
  rw [thin A.otherOne hf wf hh wh,sh]

theorem Start.both (A : Start g L e c a P B u v w i f j d) (no : ¬ Reopen g L e c a j) :
    2 ≤ (leaves g B (band g (region g L e c) u d a) d (c j)).card := by
  have second := A.swap.forced no
  rw [bandMoved A.ui] at second
  rw [← card_pair A.vw]
  apply A.bandGood.count
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact A.forced no
  exact (mem_singleton.mp h).symm ▸ second

theorem Start.endTip (A : Start g L e c a P B u v w i f j d) (hx : x ∈ leaves g B (band g (region g L e c) u d a) d t) :
    x ∈ (tips g (region g L e c) B).erase u ∧ Coin g L e c a x t := by
  obtain ⟨bx,one,h,hh,xh,ht⟩ := leafMem.mp hx
  obtain ⟨hr,nu,na⟩ := bandMem.mp hh
  have xu : x ≠ u := fun h => nu (h ▸ xh)
  have ub : x ∈ bank g (region g L e c) B := bankMem.mpr ⟨⟨h,hr,xh⟩,bx⟩
  have xi : x ∉ g i := fun hi => xu (A.shore.cut.unique A.tr.here hi A.ui bx A.bu)
  have hi : h ≠ i := fun eq => xi (eq ▸ xh)
  have col : Coin g L e c a x t := ⟨fun e => na (ht.trans e),i,d,A.tr,h,hr,hi,xh,ht⟩
  refine ⟨mem_erase.mpr ⟨xu,tipMem.mpr ⟨ub,le_antisymm ?_ (A.shore.lower ub)⟩⟩,col⟩
  obtain ⟨p,hp,pi,xp,eq⟩ := A.hit ⟨h,hr,xh⟩ xu
  have sub : arms g (region g L e c) x ⊆ insert p (arms g (band g (region g L e c) u d a) x) := by
    intro q hq
    obtain ⟨qr,xq⟩ := arm.mp hq
    have qi : q ≠ i := fun h => xi (h ▸ xq)
    by_cases qp : q = p
    · exact mem_insert.mpr (.inl qp)
    have nuq : u ∉ g q := fun uq => xu (A.shore.cut.unique qr xq uq bx A.bu)
    have diff : d q ≠ a := fun h =>
      A.tr.ne A.shore.loses.base qi pi ⟨qp,x,xq,xp⟩ (h.trans eq.symm)
    exact mem_insert_of_mem (arm.mpr ⟨bandMem.mpr ⟨qr,nuq,diff⟩,xq⟩)
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))

theorem Shore.sameOthers (A : Shore g L e c a P B) (hu : u ∈ tips g (region g L e c) B)
    (out : j ∉ region g L e c) (uj : u ∈ g j) (no : ¬ Reopen g L e c a j)
    (hx : x ∈ tips g (region g L e c) B) (xu : x ≠ u) :
    Coin g L e c a x (c j) := by
  obtain ⟨v,w,i,f,d,go⟩ := A.start hu out uj
  have eq : leaves g B (band g (region g L e c) u d a) d (c j) = (tips g (region g L e c) B).erase u := by
    apply eq_of_subset_of_card_le (fun _ h => (go.endTip h).1)
    rw [card_erase_of_mem hu,A.three]
    exact go.both no
  have hz : x ∈ leaves g B (band g (region g L e c) u d a) d (c j) :=
    eq.symm ▸ mem_erase.mpr ⟨xu,hx⟩
  exact (go.endTip hz).2

#print axioms Start.forced
#print axioms Start.both
#print axioms Start.endTip
#print axioms Shore.sameOthers

end Stripe

end
end LECC.Hole
