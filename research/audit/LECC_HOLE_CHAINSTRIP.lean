import LECC_HOLE_CHAINWALK

/-! # A common boundary palette and maximum degree two in the restricted region -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

abbrev spanOf (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) (Z : Finset V)
    (m : E) (o : E → ℕ) := chain g L (chosen g (region g L e c) Z) m o

structure Strip (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P B : V → Prop) (Z : Finset V) (m : E) (o : E → ℕ) (u : V) : Prop where
  banked : Bank g L k e c a P B
  sel : Z ⊆ tips g (region g L e c) B
  base : Travel g L e c m o
  uz : u ∈ Z
  um : u ∈ g m

namespace Strip

theorem first (F : Strip g L k e c a P B Z m o u) :
    m ∈ spanOf g L e c Z m o :=
  chainMem.mpr ⟨o,.start (chosenMem.mpr ⟨F.base.here,u,F.uz,F.um⟩)⟩

theorem sub : spanOf g L e c Z m o ⊆ region g L e c :=
  fun _ h => chosenSub (mem_filter.mp h).1

theorem cut (F : Strip g L k e c a P B Z m o u) :
    Bipartition g (spanOf g L e c Z m o) B := F.banked.cut.restrict sub

theorem atLeft (F : Strip g L k e c a P B Z m o u)
    (hi : i ∈ spanOf g L e c Z m o) (xi : x ∈ g i) (bx : B x) : x ∈ Z := by
  obtain ⟨h,y,hy,yi⟩ := chosenMem.mp (mem_filter.mp hi).1
  have byy := (bankMem.mp (tipMem.mp (F.sel hy)).1).2
  exact (F.banked.cut.unique h xi yi bx byy).symm ▸ hy

theorem equal (F : Strip g L k e c a P B Z m o u)
    (hi : i ∈ spanOf g L e c Z m o) (xi : x ∈ g i) (bx : B x) :
    wall g L e c u = wall g L e c x := by
  have all ⦃h d⦄ (p : Walk g L (chosen g (region g L e c) Z) m o h d) :
      ∀ y ∈ Z, y ∈ g h → wall g L e c u = wall g L e c y := by
    induction p with
    | start =>
      intro y hy ym
      have bu := (bankMem.mp (tipMem.mp (F.sel F.uz)).1).2
      have byy := (bankMem.mp (tipMem.mp (F.sel hy)).1).2
      rw [F.banked.cut.unique F.base.here F.um ym bu byy]
    | step old _ adj mv ih =>
      intro y hy yj
      obtain ⟨_,w,wz,wi⟩ := chosenMem.mp old.mem
      exact (ih w wz wi).trans (F.banked.handoff (F.sel wz) (F.sel hy)
        (F.base.append old.travel) wi yj adj mv)
  obtain ⟨d,p⟩ := chainMem.mp hi
  exact all p x (F.atLeft hi xi bx) xi

theorem left (F : Strip g L k e c a P B Z m o u)
    (hx : x ∈ bank g (spanOf g L e c Z m o) B) :
    x ∈ Z ∧ arms g (spanOf g L e c Z m o) x = arms g (region g L e c) x := by
  obtain ⟨⟨i,hi,xi⟩,bx⟩ := bankMem.mp hx
  have xz := F.atLeft hi xi bx
  obtain ⟨d,p⟩ := chainMem.mp hi
  have tr := F.base.append p.travel
  obtain ⟨j,ji,xj,mv⟩ := F.banked.loses.ins.donor (tr.near F.banked.loses.base) xi
  have adj : Adj g i j := ⟨ji.symm,x,xi,xj⟩
  have jr := tr.there adj mv
  have hj : j ∈ spanOf g L e c Z m o :=
    chainMem.mpr ⟨_,p.step (chosenMem.mpr ⟨jr,x,xz,xj⟩) adj mv⟩
  refine ⟨xz,Subset.antisymm (armsSub x sub) ?_⟩
  intro f hf
  obtain ⟨fr,xf⟩ := arm.mp hf
  rcases armChoice (tipMem.mp (F.sel xz)).2.le tr.here xi jr xj ji.symm fr xf with eq|eq
  · exact arm.mpr ⟨eq.symm ▸ hi,xf⟩
  exact arm.mpr ⟨eq.symm ▸ hj,xf⟩

end Strip

#print axioms Strip.equal
#print axioms Strip.left

namespace Strip

theorem only (F : Strip g L k e c a P B Z m o u)
    (p : Walk g L (chosen g (region g L e c) Z) m o i d)
    (vi : v ∈ g i) (bv : ¬ B v) (hf : f ∈ spanOf g L e c Z m o)
    (vf : v ∈ g f) (fi : f ≠ i) : d f = a := by
  have hi : i ∈ spanOf g L e c Z m o := chainMem.mpr ⟨d,p⟩
  have tr := F.base.append p.travel
  obtain ⟨x,_,ei,bx,_⟩ := F.cut hi
  obtain ⟨y,_,ef,byy,_⟩ := F.cut hf
  have xi : x ∈ g i := by simp [ei]
  have yf : y ∈ g f := by simp [ef]
  have op := F.banked.opposite (F.sel (F.atLeft hi xi bx)) tr xi vi bv
  rw [← F.equal hi xi bx,F.equal hf yf byy] at op
  have r : d f ∈ rim g i d v := rimMem.mpr ⟨f,fi,vf,rfl⟩
  rw [op] at r
  exact (mem_insert.mp r).resolve_right
    (tr.notWall F.banked.loses.base (sub hf) fi yf)

theorem right (F : Strip g L k e c a P B Z m o u)
    (hv : v ∈ bank g (spanOf g L e c Z m o) (fun x => ¬ B x)) :
    (arms g (spanOf g L e c Z m o) v).card ≤ 2 := by
  obtain ⟨⟨i,hi,vi⟩,bv⟩ := bankMem.mp hv
  obtain ⟨d,p⟩ := chainMem.mp hi
  have s : i ∈ arms g (spanOf g L e c Z m o) v := arm.mpr ⟨hi,vi⟩
  rw [← card_erase_add_one s]
  apply Nat.add_le_add_right
  apply card_le_one.mpr
  intro h hh f hf
  obtain ⟨ne,ha⟩ := mem_erase.mp hh
  obtain ⟨ne',fa⟩ := mem_erase.mp hf
  obtain ⟨hc,vh⟩ := arm.mp ha
  obtain ⟨fc,vf⟩ := arm.mp fa
  by_contra dif
  exact (F.base.append p.travel).ne F.banked.loses.base ne ne' ⟨dif,v,vh,vf⟩
    ((F.only p vi bv hc vh ne).trans (F.only p vi bv fc vf ne').symm)

end Strip

#print axioms Strip.only
#print axioms Strip.right

end Stripe

end
end LECC.Hole
