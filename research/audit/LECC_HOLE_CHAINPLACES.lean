import LECC_HOLE_CHAINCLOSE
import LECC_HOLE_CHAINSPARSE

/-! # Exchange the two roles or turn to a different small-side endpoint -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m n : E} {o o' : E → ℕ}
namespace Stripe

/-- Exactly one of the two outer positions is the current hole. -/
structure Places (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P B : V → Prop) (Z : Finset V) (i j : E) (d : E → ℕ) (v w : V) : Prop where
  duo : Duo g L k e c a P B Z
  tr : Travel g L e c i d
  ni : i ∉ chosen g (region g L e c) Z
  hj : j ∈ region g L e c
  nj : j ∉ chosen g (region g L e c) Z
  ji : j ≠ i
  ja : d j = a
  vi : v ∈ g i
  bv : ¬ B v
  wj : w ∈ g j
  bw : ¬ B w

namespace Places

theorem swap (R : Places g L k e c a P B Z i j d v w) :
    ∃ b, Places g L k e c a P B Z j i b w v ∧
      ∀ f ∉ chosen g (region g L e c) Z, f ≠ i → b f = d f := by
  obtain ⟨h,hr,hi,nh,ha,b,path,eq,fix⟩ := R.duo.good.jump R.duo.sel R.tr R.ni
  have jh := R.duo.single R.tr R.ni R.hj R.nj R.ji R.ja hr nh hi ha
  subst h
  exact ⟨b,⟨R.duo,R.tr.append path,R.nj,R.tr.here,R.ni,R.ji.symm,eq,R.wj,R.bw,R.vi,R.bv⟩,fix⟩

theorem turn (R : Places g L k e c a P B Z i j d v w) :
    ∃ f x, x ≠ v ∧ f ≠ i ∧ f ≠ j ∧ v ∉ g f ∧ d f ∉ rim g i d v ∧
      Places g L k e c a P B Z f j (Function.update d i (d f)) x w := by
  obtain ⟨u,hu,ui⟩ := R.duo.side R.tr.here R.ni
  have bu := (bankMem.mp (mem_sdiff.mp hu).1).2
  have ends := R.duo.good.ends R.tr.here ui bu R.vi R.bv
  have loss := R.duo.good.loses
  obtain ⟨t,tl,nt⟩ := loss.ins.gap R.vi d
  obtain ⟨mv,got⟩ := missing loss.ins.bad (R.tr.near loss.base) (ends.trans Sym2.eq_swap) tl nt
  obtain ⟨f,fi,uf,rfl⟩ := rimMem.mp got
  have tr := R.tr.step ⟨fi.symm,u,ui,uf⟩ mv
  have nf : f ∉ chosen g (region g L e c) Z := by
    intro hf
    obtain ⟨fr,y,yz,yf⟩ := chosenMem.mp hf
    have byy := (bankMem.mp (tipMem.mp (R.duo.sel yz)).1).2
    exact (mem_sdiff.mp hu).2 (R.duo.good.cut.unique fr yf uf byy bu ▸ yz)
  have miss := (loss.which R.duo.good.cut R.duo.good.big R.tr ui bu).2
  have fj : f ≠ j := fun he => miss ⟨j,R.hj,R.ji,he ▸ uf,R.ja⟩
  obtain ⟨_,x,fe,_,bx⟩ := R.duo.good.cut tr.here
  have xf : x ∈ g f := by simp [fe]
  have nv : v ∉ g f := fun vf => nt (rimMem.mpr ⟨f,fi,vf,rfl⟩)
  exact ⟨f,x,fun h => nv (h ▸ xf),fi,fj,nv,nt,R.duo,tr,nf,R.hj,R.nj,fj.symm,
    (Function.update_of_ne R.ji ..).trans R.ja,xf,bx,R.wj,R.bw⟩

end Places

#print axioms Places.swap
#print axioms Places.turn

end Stripe

end
end LECC.Hole
