import LECC_HOLE_BANKTEST

/-! # Every ordinary row contributes an outside edge at the larger side -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

variable {B : V → Prop}

theorem Shortage.rowOutside (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (pr : Proper g s) (bd : ∀ i, s i < k) (ht : t < k) :
    ∃ u ∈ bank g (region g L e c) B, ∃ j ∉ region g L e c, u ∈ g j ∧ s j = t := by
  by_contra no
  let M := (region g L e c).filter fun i => s i = t
  apply big.uncovered cut (P := fun v => v ∈ bank g (region g L e c) B) (fun _ hu => hu)
  refine ⟨M,filter_subset ..,?_,?_⟩
  · intro i hi j hj adj
    exact pr i j adj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  intro u hu
  have inj : Set.InjOn s (↑(starAt g u) : Set E) := by
    intro i hi j hj eq
    by_contra ne
    exact pr i j ⟨ne,u,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩ eq
  have eq : (starAt g u).image s = range k := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (bd j)
    rw [card_range,card_image_of_injOn inj,(A.uniform cut big hu).full]
  have tx : t ∈ (starAt g u).image s := eq.symm ▸ mem_range.mpr ht
  obtain ⟨j,hj,tj⟩ := mem_image.mp tx
  have uj := (mem_filter.mp hj).2
  have jr : j ∈ region g L e c := not_not.mp fun n => no ⟨u,hu,j,n,uj,tj⟩
  exact ⟨j,mem_filter.mpr ⟨jr,tj⟩,uj⟩

theorem Shortage.repeatOutside (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (bu : B u) (out : j ∉ region g L e c) (uj : u ∈ g j)
    (tr : Travel g L e c i d) (ends : g i = s(u,v)) :
    c j ≠ a ∧ ∃ f, f ≠ j ∧ f ≠ i ∧ v ∈ g f ∧ d f = c j := by
  have ui : u ∈ g i := by simp [ends]
  have hu : u ∈ bank g (region g L e c) B := bankMem.mpr ⟨⟨i,tr.here,ui⟩,bu⟩
  obtain ⟨_,W,_,_,same,ext⟩ := A.uniform cut big hu
  obtain ⟨hw,ne⟩ := ext j out uj
  have ti : c j ∈ L i := (same i tr.here ui).symm ▸ hw
  have ij : i ≠ j := fun h => out (h ▸ tr.here)
  have adj : Adj g i j := ⟨ij,u,ui,uj⟩
  have nope : c j ∉ moves g L i d := by
    intro m
    rw [← tr.away out] at m
    exact out (tr.there adj m)
  have pair : ∃ f ∈ blockers g i d (c j), f ≠ j := by
    by_contra none
    apply nope
    refine mem_filter.mpr ⟨ti,card_eq_one.mpr ⟨j,?_⟩⟩
    ext f
    rw [mem_singleton]
    constructor
    · exact fun h => not_not.mp fun n => none ⟨f,h,n⟩
    rintro rfl
    exact blockerMem.mpr ⟨adj,tr.away out⟩
  obtain ⟨f,hf,fj⟩ := pair
  obtain ⟨⟨n,x,xi,xf⟩,eq⟩ := blockerMem.mp hf
  refine ⟨ne,f,fj,n.symm,?_,eq⟩
  rw [ends,Sym2.mem_iff] at xi
  rcases xi with rfl|rfl
  · exact (tr.ne A.base n.symm ij.symm ⟨fj,x,xf,uj⟩ (eq.trans (tr.away out).symm)).elim
  exact xf

#print axioms Shortage.rowOutside
#print axioms Shortage.repeatOutside

end
end LECC.Hole
