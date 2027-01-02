import LECC_HOLE_CHAINMEET

/-! # Incompatible equal-colour supplies in one original near-colouring -/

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

theorem incoming (R : Places g L k e c a P B Z i j d v v)
    (sparse : (arms g (chosen g (region g L e c) Z) v).card ≤ 1) :
    ∃ f x b, f ≠ i ∧ f ≠ j ∧ x ≠ v ∧ Places g L k e c a P B Z j f b v x ∧
    d f ∈ rim g j b v ∧ d f ∉ rim g i d v ∧
    ∀ t ∈ rim g j b v, t ∉ rim g i d v → t = d f := by
  obtain ⟨f,x,xv,fi,fj,nvf,nt,A⟩ := R.turn
  obtain ⟨b,F,fixed⟩ := A.swap
  have bi : b i = d f := (fixed i R.ni fi.symm).trans (Function.update_self ..)
  refine ⟨f,x,b,fi,fj,xv,F,rimMem.mpr ⟨i,R.ji.symm,R.vi,bi⟩,nt,?_⟩
  intro t ht no
  obtain ⟨h,hj,vh,eq⟩ := rimMem.mp ht
  by_cases hi : h = i
  · exact eq.symm.trans ((congrArg b hi).trans bi)
  by_cases hc : h ∈ chosen g (region g L e c) Z
  · obtain ⟨m,mc,vm,ma,_⟩ := F.trace xv.symm
    have hm := thin sparse hc vh mc vm
    have ta := eq.symm.trans ((congrArg b hm).trans ma)
    exact (no (rimMem.mpr ⟨j,R.ji,R.wj,R.ja.trans ta.symm⟩)).elim
  have hf : h ≠ f := fun e => nvf (e ▸ vh)
  rw [fixed h hc hf,Function.update_of_ne hi] at eq
  exact (no (rimMem.mpr ⟨h,hi,vh,eq⟩)).elim

theorem impossible (R : Places g L k e c a P B Z i j d v v)
    (sparse : (arms g (chosen g (region g L e c) Z) v).card ≤ 1) : False := by
  let d' := Function.update d i (d j)
  have tr : Travel g L e c j d' := R.tr.step ⟨R.ji.symm,v,R.vi,R.wj⟩
    (R.ja.symm ▸ R.duo.good.loses.free R.tr)
  have S : Places g L k e c a P B Z j i d' v v :=
    ⟨R.duo,tr,R.nj,R.tr.here,R.ni,R.ji.symm,(Function.update_self ..).trans R.ja,
      R.wj,R.bv,R.vi,R.bv⟩
  obtain ⟨f,x,b,fi,_,xv,F,hit,no,_⟩ := R.incoming sparse
  obtain ⟨h,y,s,_,hi,yv,G,_,_,sole⟩ := S.incoming sparse
  obtain ⟨xy,rimEq⟩ := F.compare xv.symm G yv.symm sparse
  have base : rim g j d' v = rim g i d v := rimSlide R.vi R.wj R.ji.symm
  have eq : d f = d' h := sole _ (rimEq ▸ hit) (by rw [base]; exact no)
  have fh : f ≠ h := by
    intro e
    subst h
    exact R.noTriangle F G
  exact R.tr.ne R.duo.good.loses.base fi hi
    ⟨fh,x,F.wj,xy.symm ▸ G.wj⟩ (eq.trans (Function.update_of_ne hi ..))

end Places

#print axioms Places.incoming
#print axioms Places.impossible

end Stripe

end
end LECC.Hole
