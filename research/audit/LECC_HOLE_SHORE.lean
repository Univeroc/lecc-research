import LECC_HOLE_STRIPCOUNT

/-! # The three degree-two vertices on the larger side when the other side has full internal degree -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

variable {P : V → Prop}

structure Shore (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a : ℕ) (P B : V → Prop) : Prop where
  loses : Shortage g L 3 e c a P
  cut : Bipartition g (region g L e c) B
  big : Larger g (region g L e c) B
  full : ∀ v ∈ bank g (region g L e c) (fun x => ¬ B x),
    (arms g (region g L e c) v).card = 3

def tips (g : E → Sym2 V) (T : Finset E) (B : V → Prop) :=
  (bank g T B).filter fun u => (arms g T u).card = 2

omit [Fintype E] in
theorem tipMem : u ∈ tips g T B ↔ u ∈ bank g T B ∧ (arms g T u).card = 2 := mem_filter

omit [Fintype E] in
theorem edgeCount (cut : Bipartition g T B) :
    ∑ u ∈ bank g T B, (arms g T u).card = T.card := by
  have dis : (↑(bank g T B) : Set V).PairwiseDisjoint (arms g T) := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro i ui vi
    exact ne (cut.unique (arm.mp ui).1 (arm.mp ui).2 (arm.mp vi).2
      (bankMem.mp hu).2 (bankMem.mp hv).2)
  have eq : (bank g T B).biUnion (arms g T) = T := by
    ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨_,_,ui⟩
      exact (arm.mp ui).1
    intro hi
    obtain ⟨u,v,ends,bu,_⟩ := cut hi
    have ui : u ∈ g i := by simp [ends]
    exact ⟨u,bankMem.mpr ⟨⟨i,hi,ui⟩,bu⟩,arm.mpr ⟨hi,ui⟩⟩
  rw [← card_biUnion dis,eq]

theorem Shore.bound (A : Shore g L e c a P B) (u : V) : (starAt g u).card ≤ 3 := by
  obtain ⟨s,pr,bd⟩ := A.loses.ins.rows
  exact sizeStar pr bd u

theorem Shore.small (A : Shore g L e c a P B) (u : V) :
    (arms g (region g L e c) u).card ≤ 3 :=
  (card_le_card (armsSub u (subset_univ _))).trans (A.bound u)

theorem Shore.inside (A : Shore g L e c a P B)
    (hv : v ∈ bank g (region g L e c) (fun x => ¬ B x)) (vi : v ∈ g i) :
    i ∈ region g L e c := by
  have eq : arms g (region g L e c) v = starAt g v :=
    eq_of_subset_of_card_le (armsSub v (subset_univ _)) ((A.full v hv).symm ▸ A.bound v)
  exact (arm.mp (show i ∈ arms g (region g L e c) v by
    rw [eq]; exact mem_filter.mpr ⟨mem_univ _,vi⟩)).1

theorem Shore.lower (A : Shore g L e c a P B) (hu : u ∈ bank g (region g L e c) B) :
    2 ≤ (arms g (region g L e c) u).card := by
  obtain ⟨⟨i,hi,ui⟩,_⟩ := bankMem.mp hu
  obtain ⟨d,tr⟩ := regionMem.mp hi
  obtain ⟨j,ji,uj,mv⟩ := A.loses.ins.donor (tr.near A.loses.base) ui
  have hj := tr.there ⟨ji.symm,u,ui,uj⟩ mv
  by_contra! lt
  exact ji (thin (by omega : (arms g (region g L e c) u).card ≤ 1) hj uj tr.here ui)

theorem Shore.three (A : Shore g L e c a P B) :
    (tips g (region g L e c) B).card = 3 := by
  have eq (u) (hu : u ∈ bank g (region g L e c) B) :
      (arms g (region g L e c) u).card +
      (if (arms g (region g L e c) u).card = 2 then 1 else 0) = 3 := by
    have := A.small u
    have := A.lower hu
    split <;> omega
  have tot := sum_congr (s₂ := bank g (region g L e c) B) rfl eq
  rw [sum_add_distrib,edgeCount A.cut,← sum_filter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,mul_one] at tot
  have col := edgeCount A.cut.swap
  rw [sum_congr (s₂ := bank g (region g L e c) (fun v => ¬ B v)) rfl A.full,
    sum_const,smul_eq_mul] at col
  have big := A.big
  unfold Larger at big
  unfold tips
  omega

theorem Shore.outside (A : Shore g L e c a P B) (hu : u ∈ tips g (region g L e c) B) :
    ∃ j ∉ region g L e c, u ∈ g j := by
  obtain ⟨ub,sz⟩ := tipMem.mp hu
  have lt : (arms g (region g L e c) u).card < (starAt g u).card := by
    rw [sz,(A.loses.uniform A.cut A.big ub).full]
    decide
  obtain ⟨j,hj,no⟩ := exists_mem_notMem_of_card_lt_card lt
  have uj := (mem_filter.mp hj).2
  exact ⟨j,fun h => no (arm.mpr ⟨h,uj⟩),uj⟩

#print axioms Shore.inside
#print axioms Shore.three
#print axioms Shore.outside

end Stripe

end
end LECC.Hole
