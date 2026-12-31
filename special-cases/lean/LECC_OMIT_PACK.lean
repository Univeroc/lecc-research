import LECC_OMIT_ROOM

/-! # Three disjoint rows on the graph remaining after a deletion -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

structure Pack (g : E → Sym2 V) (D A B C : Finset E) : Prop extends Rows g D A B C where
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C

theorem Pack.rot (z : Pack g D A B C) : Pack g D B C A :=
  ⟨z.rotate,z.bc,z.ab.symm,z.ac.symm⟩

theorem Pack.flip (z : Pack g D A B C) : Pack g D B A C := by
  refine ⟨⟨z.second,z.first,z.third,?_,?_⟩,z.ab.symm,z.bc,z.ac⟩
  · rw [union_comm B]; exact z.allowed
  rw [union_comm B]; exact z.cover

theorem Pack.pair (z : Pack g D A B C) (n : i ∈ A ∪ B) : i ∉ D :=
  z.allowed _ (mem_union_left _ n)

def lack (g : E → Sym2 V) (A : Finset E) (J : Finset V) := J \ tips g A

theorem mem_lack : v ∈ lack g A J ↔ v ∈ J ∧ ∀ i ∈ A, v ∉ g i := by
  simp [lack,mem_tips]

theorem Pack.sealEdge [Fintype E] (z : Pack g D A B C) (cl : Seal g (univ \ D) J) :
    Seal g (A ∪ B) J :=
  fun _ h => cl _ (mem_sdiff.mpr ⟨mem_univ _,z.pair h⟩)

theorem Seal.inner (cl : Seal g (A ∪ B) J) : Closed g (A ∪ B) (inside g (A ∪ B) J) := by
  intro x hx y hy xy
  obtain ⟨xh,v,vj,vx⟩ := mem_filter.mp hx
  obtain ⟨_,u,ux,uy⟩ := xy
  exact mem_filter.mpr ⟨hy,u,cl x xh v vj vx u ux,uy⟩

theorem Pack.cross (z : Pack g D A B C) (cl : Seal g (A ∪ B) J) :
    Pack g D (change A B (inside g (A ∪ B) J)) (change B A (inside g (A ∪ B) J)) C := by
  have ac : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨z.ac,z.bc⟩
  exact ⟨z.turn cl.inner,changeDis z.ab,ac.mono_left changeSub,
    (disjoint_union_left.mpr ⟨z.bc,z.ac⟩).mono_left changeSub⟩

theorem swapGap (cl : Seal g (A ∪ B) J) (Y : Finset V) :
    lack g (change A B (inside g (A ∪ B) J)) Y =
      (lack g A Y \ J) ∪ (lack g B Y ∩ J) := by
  let P := inside g (A ∪ B) J
  ext v
  by_cases vj : v ∈ J
  · have eq (i) (vi : v ∈ g i) : i ∈ change A B P ↔ i ∈ B := by
      constructor
      · intro hi
        exact (changeIn (show i ∈ P from mem_filter.mpr ⟨changeSub hi,v,vj,vi⟩)).mp hi
      intro ib
      exact (changeIn (show i ∈ P from mem_filter.mpr ⟨mem_union_right _ ib,v,vj,vi⟩)).mpr ib
    have same : v ∈ tips g (change A B P) ↔ v ∈ tips g B := by
      simp only [mem_tips]
      exact exists_congr fun i => and_congr_left (eq i)
    simp only [lack,mem_union,mem_inter,mem_sdiff,vj,not_true_eq_false,and_false,false_or,
      and_true]
    rw [same]
  have eq (i) (vi : v ∈ g i) : i ∈ change A B P ↔ i ∈ A := by
    have out : i ∉ P := by
      intro ip
      obtain ⟨ih,u,uj,ui⟩ := mem_filter.mp ip
      exact vj (cl i ih u uj ui v vi)
    exact changeOut out
  have same : v ∈ tips g (change A B P) ↔ v ∈ tips g A := by
    simp only [mem_tips]
    exact exists_congr fun i => and_congr_left (eq i)
  simp only [lack,mem_union,mem_inter,mem_sdiff,vj,not_false_eq_true,and_true,and_false,
    or_false]
  rw [same]

#print axioms Pack.cross
#print axioms swapGap

end
end LECC.OmitRows
