import LECC_HOLE_CHAINPLACES

/-! # The same sparse entrance forces the same other endpoint and the same rim -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m n : E} {o o' : E → ℕ}
namespace Stripe

namespace Places

theorem trace (R : Places g L k e c a P B Z i j d v w) (vw : v ≠ w) :
    ∃ m ∈ chosen g (region g L e c) Z, v ∈ g m ∧ d m = a ∧ ∃ x o,
      Strip g L k e c a P B Z m o x ∧
      openRight g (spanOf g L e c Z m o) B m o a = {v,w} ∧
      rim g i d v = insert a (wall g L e c x) := by
  have H := R.duo.good
  obtain ⟨y,hy,yi⟩ := R.duo.side R.tr.here R.ni
  have byy := (bankMem.mp (mem_sdiff.mp hy).1).2
  have miss := (H.loses.which H.cut H.big R.tr yi byy).2
  obtain ⟨m,mr,mi,vm,ma⟩ := H.loses.oneEnd R.tr yi R.vi (fun h => R.bv (h ▸ byy)) miss
  have mc : m ∈ chosen g (region g L e c) Z := by
    by_contra no
    have mj := R.duo.single R.tr R.ni mr no mi ma R.hj R.nj R.ji R.ja
    exact vw (H.cut.swap.unique R.hj (mj ▸ vm) R.wj R.bv R.bw)
  obtain ⟨_,x,xz,xm⟩ := chosenMem.mp mc
  let o := Function.update d i (d m)
  have tr : Travel g L e c m o := R.tr.step ⟨mi.symm,v,R.vi,vm⟩ (ma.symm ▸ H.loses.free R.tr)
  have F : Strip g L k e c a P B Z m o x := ⟨H,R.duo.sel,tr,xz,xm⟩
  refine ⟨m,mc,vm,ma,x,o,F,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro y ey
      obtain ⟨f,hf,yf,nf,of₁,_⟩ := F.exitEdge ey
      have ny := (bankMem.mp (openMem.mp ey).1).2
      by_cases fi : f = i
      · exact mem_insert.mpr (.inl (H.cut.swap.unique R.tr.here (fi ▸ yf) R.vi ny R.bv))
      have df : d f = a := (Function.update_of_ne fi ..).symm.trans of₁
      have fj := R.duo.single R.tr R.ni hf nf fi df R.hj R.nj R.ji R.ja
      exact mem_insert.mpr (.inr (mem_singleton.mpr
        (H.cut.swap.unique R.hj (fj ▸ yf) R.wj ny R.bw)))
    rw [card_pair vw,F.terminals.1]
  have op := H.opposite (R.duo.sel xz) tr xm vm R.bv
  unfold o at op
  rwa [rimSlide R.vi vm mi.symm] at op

theorem compare {v' : V}
    (R : Places g L k e c a P B Z i j d v w) (vw : v ≠ w)
    (R' : Places g L k e c a P B Z h f b v v') (vw' : v ≠ v')
    (sparse : (arms g (chosen g (region g L e c) Z) v).card ≤ 1) :
    w = v' ∧ rim g i d v = rim g h b v := by
  obtain ⟨m,mc,vm,_,x,o,F,eq,r⟩ := R.trace vw
  obtain ⟨n,nc,vn,_,y,s,G,eq',r'⟩ := R'.trace vw'
  have nm := thin sparse nc vn mc vm
  subst n
  have xy := R.duo.good.cut.unique F.base.here F.um G.um
    (bankMem.mp (tipMem.mp (F.sel F.uz)).1).2 (bankMem.mp (tipMem.mp (G.sel G.uz)).1).2
  subst y
  have pair : ({v,w} : Finset V) = {v,v'} := eq.symm.trans ((F.sameEnds G).trans eq')
  have mem : w ∈ ({v,v'} : Finset V) := by rw [← pair]; simp
  exact ⟨mem_singleton.mp ((mem_insert.mp mem).resolve_left vw.symm),r.trans r'.symm⟩

end Places

#print axioms Places.trace
#print axioms Places.compare

end Stripe

end
end LECC.Hole
