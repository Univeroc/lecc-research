import LECC_OMIT_SAME

/-! # Extract the actual high and low ends of each three-neighbour exception -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

theorem Matching.both (m : Matching g C) (large : 2 ≤ (nb g C e).card)
    (ve : v ∈ g e) : ∃ y ∈ C, v ∈ g y := by
  by_contra! no
  obtain ⟨u,ends⟩ := Sym2.mem_iff_exists.mp ve
  have same (y) (t : y ∈ nb g C e) : y ∈ C ∧ u ∈ g y := by
    obtain ⟨yc,_,x,xe,xy⟩ := mem_nb.mp t
    rw [ends,Sym2.mem_iff] at xe
    rcases xe with rfl | rfl
    · exact False.elim (no _ yc xy)
    exact ⟨yc,xy⟩
  have le : (nb g C e).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact m.ends (same x hx).1 (same y hy).1 (same x hx).2 (same y hy).2
  omega

structure Spread (g : E → Sym2 V) (D A B C X : Finset E) : Prop
    extends Narrow g D A B C X where
  dis : Disjoint A B
  few : ∀ e ∈ X, (nb g B e).card ≤ 1
  total : ∀ e ∈ X, (nb g (A ∪ B) e).card ≤ 2
  move : ∀ e ∈ X, ∀ i ∈ B, Adj g e i → g i ≠ g e

theorem Spread.pin (N : Spread g D A B C X) (nl : ∀ i, ¬(g i).IsDiag)
    (he : e ∈ hard g D (B ∪ C)) : ∃ r x y, Pin g A B C e r x y := by
  have ex := N.toNarrow.locate he
  obtain ⟨ed,hi⟩ := mem_filter.mp he
  rw [nbUnion] at hi
  have large := hi.trans_le (card_union_le ..)
  have few := N.few _ ex
  have two := N.third.neighbours e
  have bc : 2 ≤ (nb g C e).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (nb g B e).card by omega)
  obtain ⟨xb,adj⟩ := mem_nb.mp hx
  have diff := N.move e ex x xb adj
  obtain ⟨_,v,ve,vx⟩ := adj
  have ne : e ∉ B ∪ C := fun y => N.allowed e (by rw [union_assoc]; exact mem_union_right _ y) ed
  let u := Sym2.Mem.other ve
  have vu : v ≠ u := (Sym2.other_ne (nl _) ve).symm
  have ue : u ∈ g e := Sym2.other_mem ve
  have ux : u ∉ g x := fun t => diff (Sym2.eq_of_ne_mem vu vx t ve ue)
  obtain ⟨y,yc,vy⟩ := N.third.both bc ve
  obtain ⟨r,rc,ur⟩ := N.third.both bc ue
  have bx (j) (t : j ∈ B) (ej : Adj g e j) : j = x :=
    card_le_one.mp few _ (mem_nb.mpr ⟨t,ej⟩) x hx
  have alone : Solo g (B ∪ C) r u := by
    refine ⟨ur,?_⟩
    intro j hj uj
    rcases mem_union.mp hj with jb | jc
    · have ej : Adj g e j := ⟨fun eq => ne (eq.symm ▸ hj),u,ue,uj⟩
      exact False.elim (ux (bx _ jb ej ▸ uj))
    exact N.third.ends jc rc uj ur
  have cover : nb g (B ∪ C) e ⊆ {r,x,y} := by
    intro j hj
    obtain ⟨t,ej⟩ := mem_nb.mp hj
    simp only [mem_insert,mem_singleton]
    rcases mem_union.mp t with jb | jc
    · exact .inr (.inl (bx _ jb ej))
    obtain ⟨_,w,we,wj⟩ := ej
    rw [(Sym2.mem_and_mem_iff vu).mp ⟨ve,ue⟩,Sym2.mem_iff] at we
    rcases we with rfl | eq
    · exact .inr (.inr (N.third.ends jc yc wj vy))
    exact .inl (N.third.ends jc rc (eq ▸ wj) ur)
  have keep : (nb g A e).card ≤ 1 := by
    have sub : nb g A e ⊆ (nb g (A ∪ B) e).erase x := by
      intro j hj
      refine mem_erase.mpr ⟨?_,nbSub subset_union_left hj⟩
      intro eq
      exact disjoint_left.mp N.dis (mem_nb.mp hj).1 (eq.symm ▸ xb)
    have l := (card_le_card sub).trans_lt (card_erase_lt_of_mem (nbSub subset_union_right hx))
    have k := N.total _ ex
    omega
  have xy : x ≠ y := fun t => disjoint_left.mp N.sep xb (t.symm ▸ yc)
  exact ⟨r,x,y,⟨mem_union_right _ rc,⟨u,ue,alone⟩,mem_union_left _ xb,mem_union_right _ yc,
    ⟨xy,v,vx,vy⟩,⟨v,ve,vx,vy⟩,cover⟩,rc,xb,yc,keep⟩

theorem Spread.solve [Fintype E] (N : Spread g D A B C X)
    (M : Missing g L a D) (nl : ∀ i, ¬(g i).IsDiag) : Sol g L :=
  N.toNarrow.resolve M (fun _ he => N.pin nl he)

#print axioms Spread.pin
#print axioms Spread.solve

end
end LECC.OmitRows
