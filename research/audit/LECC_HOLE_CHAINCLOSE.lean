import LECC_HOLE_CHAINJUMP

/-! # A common outside palette fixes the whole restricted path -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m n : E} {o o' : E → ℕ}
namespace Stripe

namespace Strip

theorem closes (F : Strip g L k e c a P B Z m o u)
    (hi : i ∈ spanOf g L e c Z m o) (adj : Adj g i j)
    (hj : j ∈ region g L e c) (xz : x ∈ Z) (xj : x ∈ g j)
    (eq : wall g L e c u = wall g L e c x) :
    j ∈ spanOf g L e c Z m o := by
  obtain ⟨ne,v,vi,vj⟩ := adj
  by_cases bv : B v
  · have vb := bankMem.mpr ⟨⟨i,hi,vi⟩,bv⟩
    exact (arm.mp (show j ∈ arms g (spanOf g L e c Z m o) v by
      rw [(F.left vb).2]; exact arm.mpr ⟨hj,vj⟩)).1
  obtain ⟨d,p⟩ := chainMem.mp hi
  have tr := F.base.append p.travel
  obtain ⟨y,_,ey,byy,_⟩ := F.cut hi
  have yi : y ∈ g i := by simp [ey]
  have op := F.banked.opposite (F.sel (F.atLeft hi yi byy)) tr yi vi bv
  rw [← F.equal hi yi byy,eq] at op
  have r := rimMem.mpr (show ∃ z, z ≠ i ∧ v ∈ g z ∧ d z = d j from ⟨j,ne.symm,vj,rfl⟩)
  rw [op] at r
  have ja := (mem_insert.mp r).resolve_right (tr.notWall F.banked.loses.base hj ne.symm xj)
  exact chainMem.mpr ⟨_,p.step (chosenMem.mpr ⟨hj,x,xz,xj⟩)
    ⟨ne,v,vi,vj⟩ (ja.symm ▸ F.banked.loses.free tr)⟩

theorem wholeSpan (F : Strip g L k e c a P B Z m o u) (G : Strip g L k e c a P B Z m o' u) :
    spanOf g L e c Z m o = spanOf g L e c Z m o' := by
  have inc ⦃b d⦄ (A : Strip g L k e c a P B Z m b u) (C : Strip g L k e c a P B Z m d u) :
      spanOf g L e c Z m b ⊆ spanOf g L e c Z m d := by
    intro j hj
    have all ⦃i s⦄ (p : Walk g L (chosen g (region g L e c) Z) m b i s) :
        i ∈ spanOf g L e c Z m d := by
      induction p with
      | start => exact C.first
      | step old nxt adj mv ih =>
        obtain ⟨jr,x,xz,xj⟩ := chosenMem.mp nxt
        have bx := (bankMem.mp (tipMem.mp (A.sel xz)).1).2
        have inA := chainMem.mpr ⟨_,old.step (chosenMem.mpr ⟨jr,x,xz,xj⟩) adj mv⟩
        exact C.closes ih adj jr xz xj (A.equal inA xj bx)
    obtain ⟨d,p⟩ := chainMem.mp hj
    exact all p
  exact Subset.antisymm (inc F G) (inc G F)

theorem sameEnds (F : Strip g L k e c a P B Z m o u) (G : Strip g L k e c a P B Z m o' u) :
    openRight g (spanOf g L e c Z m o) B m o a =
    openRight g (spanOf g L e c Z m o') B m o' a := by
  ext v
  rw [openMem,openMem]
  have eq := F.wholeSpan G
  by_cases hv : v ∈ bank g (spanOf g L e c Z m o) (fun x => ¬ B x)
  · have hv' : v ∈ bank g (spanOf g L e c Z m o') (fun x => ¬ B x) := eq ▸ hv
    have len := F.status hv
    rw [eq] at len
    rw [eq]
    simp only [hv',true_and]
    have both := G.status hv'
    split at len <;> split at both <;> first | omega | tauto
  rw [eq] at hv
  rw [eq]
  simp [hv]

end Strip

#print axioms Strip.wholeSpan
#print axioms Strip.sameEnds

end Stripe

end
end LECC.Hole
