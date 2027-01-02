import LECC_HOLE_CHAINCRASH

/-! # At least three larger-shore vertices must have internal degree at least three -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m n : E} {o o' : E → ℕ}
namespace Stripe

theorem Duo.target (A : Duo g L k e c a P B Z)
    (vb : v ∈ bank g (region g L e c) (fun x => ¬ B x))
    (sparse : (arms g (chosen g (region g L e c) Z) v).card ≤ 1) :
    ∃ i ∈ region g L e c, i ∉ chosen g (region g L e c) Z ∧ v ∈ g i := by
  obtain ⟨⟨i,hi,vi⟩,_⟩ := bankMem.mp vb
  by_cases ic : i ∈ chosen g (region g L e c) Z
  · obtain ⟨d,tr⟩ := regionMem.mp hi
    obtain ⟨f,fi,vf,mv⟩ := A.good.loses.ins.donor (tr.near A.good.loses.base) vi
    exact ⟨f,tr.there ⟨fi.symm,v,vi,vf⟩ mv,fun h => fi (thin sparse h vf ic vi),vf⟩
  exact ⟨i,hi,ic,vi⟩

theorem Duo.false (A : Duo g L k e c a P B Z) : False := by
  obtain ⟨v,vb,sparse⟩ := A.good.sparse A.sel
  obtain ⟨i,hi,ni,vi⟩ := A.target vb sparse
  obtain ⟨d,tr⟩ := regionMem.mp hi
  obtain ⟨j,hj,ji,nj,ja,_⟩ := A.good.jump A.sel tr ni
  obtain ⟨_,w,eq,_,bw⟩ := A.good.cut hj
  have R : Places g L k e c a P B Z i j d v w :=
    ⟨A,tr,ni,hj,nj,ji,ja,vi,(bankMem.mp vb).2,by simp [eq],bw⟩
  obtain ⟨p,q,s,T⟩ := R.adjacent sparse
  exact T.impossible sparse

/-- The count is on the actual reachable edges of the orbit. -/
theorem threeStars (H : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B)
    (big : Larger g (region g L e c) B) :
    3 ≤ ((bank g (region g L e c) B).filter
      fun u => 3 ≤ (arms g (region g L e c) u).card).card := by
  have sub : bank g (region g L e c) B \ tips g (region g L e c) B ⊆
      (bank g (region g L e c) B).filter fun u => 3 ≤ (arms g (region g L e c) u).card := by
    intro u hu
    obtain ⟨ub,no⟩ := mem_sdiff.mp hu
    refine mem_filter.mpr ⟨ub,?_⟩
    obtain ⟨⟨i,hi,ui⟩,_⟩ := bankMem.mp ub
    obtain ⟨d,tr⟩ := regionMem.mp hi
    obtain ⟨j,ji,uj,mv⟩ := H.ins.donor (tr.near H.base) ui
    have hj := tr.there ⟨ji.symm,u,ui,uj⟩ mv
    have low : 2 ≤ (arms g (region g L e c) u).card := by
      by_contra! lt
      exact ji (thin (by omega : (arms g (region g L e c) u).card ≤ 1) hj uj tr.here ui)
    have ne : (arms g (region g L e c) u).card ≠ 2 := fun he => no (tipMem.mpr ⟨ub,he⟩)
    omega
  apply le_trans _ (card_le_card sub)
  by_contra! lt
  exact Duo.false (show Duo g L k e c a P B (tips g (region g L e c) B)
    from ⟨⟨H,cut,big⟩,Subset.refl _,by omega⟩)

#print axioms Duo.false
#print axioms threeStars

end Stripe

end
end LECC.Hole
