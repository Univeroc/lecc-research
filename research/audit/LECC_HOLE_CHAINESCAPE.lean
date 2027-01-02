import LECC_HOLE_CHAINFOREST

/-! # Both outside matching edges can receive the hole and one can be protected -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

theorem Strip.exitEdge (F : Strip g L k e c a P B Z m o u)
    (hv : v ∈ openRight g (spanOf g L e c Z m o) B m o a) :
    ∃ j ∈ region g L e c, v ∈ g j ∧ j ∉ chosen g (region g L e c) Z ∧ o j = a ∧
      ∃ d, Travel g L m o j d ∧ ∀ f ∉ chosen g (region g L e c) Z, d f = o f := by
  obtain ⟨vb,_⟩ := openMem.mp hv
  have start : Walk g L (chosen g (region g L e c) Z) m o m o :=
    .start (chosenMem.mpr ⟨F.base.here,u,F.uz,F.um⟩)
  obtain ⟨j,jr,jm,vj,ja⟩ := F.whole start vb
  have nj : j ∉ chosen g (region g L e c) Z := fun jc =>
    (openMem.mp (F.frozenEnds hv)).2 ⟨j,jc,jm,vj,ja⟩
  obtain ⟨⟨i,hi,vi⟩,_⟩ := bankMem.mp vb
  obtain ⟨d,p⟩ := chainMem.mp hi
  have ij : i ≠ j := fun e => nj (e ▸ p.mem)
  have mv : d j ∈ moves g L i d := by
    rw [p.frozen (fun h => nj (mem_filter.mp h).1),ja]
    exact F.banked.loses.free (F.base.append p.travel)
  refine ⟨j,jr,vj,nj,ja,_,p.travel.step ⟨ij,v,vi,vj⟩ mv,?_⟩
  intro f nf
  have fi : f ≠ i := fun q => nf (q.symm ▸ p.mem)
  exact (Function.update_of_ne fi ..).trans (p.frozen (fun h => nf (mem_filter.mp h).1))

/-- From a tip, choose an outside matching edge distinct from any specified one. -/
theorem Strip.escape (F : Strip g L k e c a P B Z m o u) (f : E) :
    ∃ j ∈ region g L e c, j ≠ f ∧ j ∉ chosen g (region g L e c) Z ∧ o j = a ∧
      ∃ d, Travel g L m o j d ∧ ∀ h ∉ chosen g (region g L e c) Z, d h = o h := by
  let W := openRight g (spanOf g L e c Z m o) B m o a
  obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp (show 1 < W.card by
    exact F.terminals.1.symm ▸ (by decide : 1 < 2))
  obtain ⟨p,hp,vp,np,ap,ep⟩ := F.exitEdge hv
  by_cases pf : p = f
  · obtain ⟨q,hq,wq,nq,aq,eq⟩ := F.exitEdge hw
    have qf : q ≠ f := by
      intro he
      exact vw (F.banked.cut.swap.unique hp vp ((he.trans pf.symm) ▸ wq)
        (bankMem.mp (openMem.mp hv).1).2 (bankMem.mp (openMem.mp hw).1).2)
    exact ⟨q,hq,qf,nq,aq,eq⟩
  exact ⟨p,hp,pf,np,ap,ep⟩

#print axioms Strip.exitEdge
#print axioms Strip.escape

end Stripe

end
end LECC.Hole
