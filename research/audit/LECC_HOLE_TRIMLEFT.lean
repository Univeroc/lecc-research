import LECC_HOLE_TRIMRIGHT

/-! # Bounding left stars by the available boundary vertices -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {R R' : V → Prop} {d : ℕ}
variable {B : Finset V} {A : Finset U}


def low (l : E → U) (G : Finset E) (P : E → Finset ℕ) (C : Finset ℕ) :=
  (tips l G).filter fun u => ∃ i ∈ G, l i = u ∧ P i = C

theorem Board.lowDisjoint (b : Board l r G P) (ne : C ≠ C') :
    Disjoint (low l G P C) (low l G P C') := by
  apply disjoint_left.mpr
  intro u hu hu'
  obtain ⟨i,hi,iu,pi⟩ := (mem_filter.mp hu).2
  obtain ⟨j,hj,ju,pj⟩ := (mem_filter.mp hu').2
  exact ne (pi.symm.trans ((b.lab.eq hi hj (iu.trans ju.symm)).trans pj))

theorem Basin.leftBound (w : Basin l r G T P X Y C B) (a : Trim l r G T X Y)
    (b : Board l r G P) :
    ((marked r T P C B).image l).card ≤ (B \ {X,Y}).card + (low l G P C).card := by
  let M := (G \ T).filter (fun j => r j ∈ B)
  have size : M.card ≤ (B \ {X,Y}).card := by
    apply card_le_card_of_injOn r
    · intro j hj
      obtain ⟨gj,rj⟩ := mem_filter.mp hj
      obtain ⟨ge,nt⟩ := mem_sdiff.mp gj
      refine mem_sdiff.mpr ⟨rj,?_⟩
      intro h
      rcases mem_insert.mp h with hx|hy
      · exact nt (a.all b ge hx)
      exact nt (a.swap.all b ge (mem_singleton.mp hy))
    intro i hi j hj eq
    obtain ⟨gi,ni⟩ := mem_sdiff.mp (mem_filter.mp hi).1
    obtain ⟨gj,nj⟩ := mem_sdiff.mp (mem_filter.mp hj).1
    exact a.missing b gi ni gj nj eq
  have sub : (marked r T P C B).image l ⊆ M.image l ∪ low l G P C := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨ti,bi,pi⟩ := markedMem.mp hi
    have gi := a.sub ti
    have li := inImage l gi
    by_cases two : (pile l G (l i)).card = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨li,two⟩,i,gi,rfl,pi⟩)
    have lt : (pile l T (l i)).card < (pile l G (l i)).card := by
      have le := card_le_card (pileSub l (l i) a.sub)
      have gg := a.left _ li
      omega
    obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨gj,eq⟩ := atPile.mp hj
    have nt : j ∉ T := fun tj => nj (atPile.mpr ⟨tj,eq⟩)
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨gj,nt⟩,
      w.next gi bi pi gj nt eq.symm⟩,eq⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans size) _))

theorem Basin.closed (w : Basin l r G T P X Y {p,s} B) (a : Trim l r G T X Y)
    (b : Board l r G P) (o : Case l r T P X Y p q s)
    (few : (low l G P {p,s}).card ≤ 1)
    (hi : i ∈ marked r T P {p,s} B) (hj : j ∈ T) (eq : l i = l j) :
    j ∈ marked r T P {p,s} B := by
  let F := marked r T P {p,s} B
  have left : ∀ u ∈ F.image l, (pile l T u).card = 2 := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    exact a.left _ (inImage l (a.sub (markedMem.mp he).1))
  have sub : F ⊆ T.filter fun j => l j ∈ F.image l :=
    fun _ he => mem_filter.mpr ⟨(markedMem.mp he).1,inImage l he⟩
  have same := eq_of_subset_of_card_le sub (by
    rw [pileCount _ _ _ 2 left]
    have le : (F.image l).card ≤ _ := w.leftBound a b
    have num : F.card = _ := w.number a o
    omega)
  have hit : j ∈ T.filter fun e => l e ∈ F.image l :=
    mem_filter.mpr ⟨hj,mem_image.mpr ⟨i,hi,eq⟩⟩
  change j ∈ F
  rw [same]
  exact hit

#print axioms Basin.closed

end
end LECC.Splice

