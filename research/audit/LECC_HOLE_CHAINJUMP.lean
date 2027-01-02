import LECC_HOLE_CHAINESCAPE

/-! # Prescribing one real edge of the matching simultaneously with all selected tips -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

theorem Bank.jump (H : Bank g L k e c a P B)
    (sel : Z ⊆ tips g (region g L e c) B)
    (tr : Travel g L e c i d) (ni : i ∉ chosen g (region g L e c) Z) :
    ∃ j ∈ region g L e c, j ≠ i ∧ j ∉ chosen g (region g L e c) Z ∧ d j = a ∧
      ∃ b, Travel g L i d j b ∧ b i = a ∧
      ∀ f ∉ chosen g (region g L e c) Z, f ≠ i → b f = d f := by
  have mv := H.loses.free tr
  obtain ⟨m,hm⟩ := occupied H.loses.ins.bad (tr.near H.loses.base) (mem_filter.mp mv).1
  obtain ⟨adj,ma⟩ := blockerMem.mp hm
  have step : Travel g L i d m (Function.update d i (d m)) :=
    Travel.step .start adj (ma.symm ▸ mv)
  have after := tr.append step
  by_cases inZ : m ∈ chosen g (region g L e c) Z
  · obtain ⟨_,u,uz,um⟩ := chosenMem.mp inZ
    have F : Strip g L k e c a P B Z m (Function.update d i (d m)) u :=
      ⟨H,sel,after,uz,um⟩
    obtain ⟨j,hj,ji,nj,aj,b,out,fixed⟩ := F.escape i
    rw [Function.update_of_ne ji] at aj
    exact ⟨j,hj,ji,nj,aj,b,step.append out,(fixed i ni).trans ((Function.update_self ..).trans ma),
      fun f nf fi => (fixed f nf).trans (Function.update_of_ne fi ..)⟩
  exact ⟨m,after.here,adj.1.symm,inZ,ma,_,step,(Function.update_self ..).trans ma,
    fun _ _ fi => Function.update_of_ne fi ..⟩

theorem Bank.pin (H : Bank g L k e c a P B)
    (sel : Z ⊆ tips g (region g L e c) B)
    (hi : i ∈ region g L e c) (ni : i ∉ chosen g (region g L e c) Z) :
    ∃ j b, Travel g L e c j b ∧ i ≠ j ∧ b i = a ∧
      ∀ x ∈ Z, Hit g (region g L e c) j b a x := by
  obtain ⟨d,tr⟩ := regionMem.mp hi
  obtain ⟨j,hj,ji,nj,_,b,next,eq,_⟩ := H.jump sel tr ni
  refine ⟨j,b,tr.append next,ji.symm,eq,?_⟩
  intro x xz
  exact H.loses.off (tr.append next) (bankMem.mp (tipMem.mp (sel xz)).1).1
    (fun xj => nj (chosenMem.mpr ⟨hj,x,xz,xj⟩))

#print axioms Bank.jump
#print axioms Bank.pin

end Stripe

end
end LECC.Hole
