import LECC_HOLE_SHORE

/-! # The opposite rim when the hole is at a degree-two vertex of the larger shore -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

variable {B P : V → Prop} {D Z : Finset V} {m : E} {o : E → ℕ}
namespace Stripe

structure Bank (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P B : V → Prop) : Prop where
  loses : Shortage g L k e c a P
  cut : Bipartition g (region g L e c) B
  big : Larger g (region g L e c) B

theorem Bank.ends (H : Bank g L k e c a P B) (hi : i ∈ region g L e c)
    (ui : u ∈ g i) (bu : B u) (vi : v ∈ g i) (bv : ¬ B v) : g i = s(u,v) := by
  obtain ⟨x,y,eq,bx,byy⟩ := H.cut hi
  have ux := H.cut.unique hi ui (by simp [eq]) bu bx
  have vy := H.cut.swap.unique hi vi (by simp [eq]) bv byy
  rwa [ux,vy]

theorem Bank.number (H : Bank g L k e c a P B) (ut : u ∈ tips g (region g L e c) B) :
    (wall g L e c u).card + 2 = k := by
  let S := region g L e c
  have inj : Set.InjOn c (↑(starAt g u \ S) : Set E) := by
    intro i hi j hj eq
    have ne (f) (hf : f ∈ starAt g u \ S) : f ≠ e := fun he =>
      (mem_sdiff.mp hf).2 (he.symm ▸ startMem)
    by_contra dif
    exact Travel.start.ne H.loses.base (ne _ hi) (ne _ hj)
      ⟨dif,u,(mem_filter.mp (mem_sdiff.mp hi).1).2,(mem_filter.mp (mem_sdiff.mp hj).1).2⟩ eq
  have eq : starAt g u \ S = starAt g u \ arms g S u := by
    ext i
    simp [arm,starAt]
    tauto
  obtain ⟨hu,ct⟩ := tipMem.mp ut
  change ((starAt g u \ S).image c).card + 2 = k
  rw [card_image_of_injOn inj,eq,← ct]
  exact (card_sdiff_add_card_eq_card (armsSub u (subset_univ _))).trans
    (H.loses.uniform H.cut H.big hu).full

theorem Bank.opposite (H : Bank g L k e c a P B) (ut : u ∈ tips g (region g L e c) B)
    (tr : Travel g L e c i d) (ui : u ∈ g i) (vi : v ∈ g i) (bv : ¬ B v) :
    rim g i d v = insert a (wall g L e c u) := by
  have bu := (bankMem.mp (tipMem.mp ut).1).2
  have bi := H.ends tr.here ui bu vi bv
  have miss := (H.loses.which H.cut H.big tr ui bu).2
  obtain ⟨f,_,fi,vf,fa⟩ := H.loses.oneEnd tr ui vi (fun h => bv (h ▸ bu)) miss
  have no : a ∉ wall g L e c u := tr.safe ui (H.loses.allowed tr.here)
  symm
  apply eq_of_subset_of_card_le
  · refine insert_subset (rimMem.mpr ⟨f,fi,vf,fa⟩) ?_
    intro x hx
    obtain ⟨j,oj,uj,rfl⟩ := wallMem.mp hx
    obtain ⟨_,h,_,hi,vh,eq⟩ := H.loses.repeatOutside H.cut H.big bu oj uj tr bi
    exact rimMem.mpr ⟨h,hi,vh,eq⟩
  obtain ⟨s,pr,bd⟩ := H.loses.ins.rows
  rw [card_insert_of_notMem no]
  have := H.number ut
  have := rimLt pr bd vi d
  omega

#print axioms Bank.opposite

end Stripe

end
end LECC.Hole
