import LECC_OMIT_DUO

/-! # Effects of a switch on its two gaps and on any other two-row path -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

theorem Pack.relabel (z : Pack g D A B C) (cl : Seal g (A ∪ B) O) (J) :
    ∃ X Y, Pack g D X Y C ∧
      lack g X J = (lack g A J \ O) ∪ (lack g B J ∩ O) ∧
      lack g Y J = (lack g B J \ O) ∪ (lack g A J ∩ O) ∧
      duo g X Y J = duo g A B J := by
  obtain ⟨eq1,eq2⟩ := And.intro (swapGap cl J)
    (swapGap (show Seal g (B ∪ A) O by rw [union_comm]; exact cl) J)
  rw [union_comm B A] at eq2
  refine ⟨_,_,z.cross cl,eq1,eq2,?_⟩
  unfold duo
  rw [eq1,eq2]
  ext v
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

variable [Fintype V]

theorem Board.cutPair (b : Board g D) (z : Pack g D A B C)
    (x : v ∈ lack g A J) (y : u ∈ lack g A J) (ne : v ≠ u)
    (eq : area g (A ∪ B) v = area g (A ∪ B) u) :
    ∃ X Y, Pack g D X Y C ∧ lack g X J = lack g A J \ {v,u} := by
  have both := b.lockPair z (mem_union_left _ x) (mem_union_left _ y) ne eq
  obtain ⟨X,Y,zz,r,_,_⟩ := z.relabel (sealArea (g := g) (H := A ∪ B) (v := v)) J
  refine ⟨_,_,zz,?_⟩
  rw [r]
  ext w
  have seen : (w ∈ area g (A ∪ B) v ∧ (w ∈ lack g A J ∨ w ∈ lack g B J)) ↔
      w ∈ ({v,u} : Finset V) := by
    rw [← both,mem_inter,duo,mem_union]
  have no : w ∈ ({v,u} : Finset V) → w ∈ lack g A J := fun h =>
    (insert_subset x (singleton_subset_iff.mpr y)) h
  have dis : w ∈ lack g A J → w ∈ lack g B J → False := fun h => disjoint_left.mp (b.gapDis z) h
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

theorem Board.alternative (b : Board g D) (z : Pack g D A B C)
    (cl : Seal g (A ∪ B) J) (one : lack g A J = {v}) :
    ∃ u ∈ duo g A B J, u ≠ v ∧ ∃ X Y, Pack g D X Y C ∧ lack g X J = {u} ∧
      duo g X Y J = duo g A B J := by
  have va : v ∈ lack g A J := one.symm ▸ mem_singleton_self _
  have vw : v ∈ duo g A B J := mem_union_left _ va
  obtain ⟨u,uw,ne,uv⟩ := b.duoMate z cl vw
  have ub := (mem_union.mp uw).resolve_left (by rw [one,mem_singleton]; exact ne)
  have q := b.lockPair z vw uw ne.symm (areaSame uv).symm
  obtain ⟨X,Y,zz,r,_,same⟩ := z.relabel (sealArea (g := g) (H := A ∪ B) (v := v)) J
  refine ⟨_,uw,ne,_,_,zz,?_,same⟩
  have none : lack g A J \ area g (A ∪ B) v = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (by rw [one]; exact singleton_subset_iff.mpr home)
  rw [r,none,empty_union]
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨ub,uv⟩))
  intro w hw
  obtain ⟨wb,wq⟩ := mem_inter.mp hw
  have seen : w ∈ area g (A ∪ B) v ∩ duo g A B J :=
    mem_inter.mpr ⟨wq,mem_union_right _ wb⟩
  rw [q,mem_insert] at seen
  exact seen.resolve_left fun h => disjoint_left.mp (b.gapDis z) va (h ▸ wb)

def SoloCells (g : E → Sym2 V) (H : Finset E) (I : Finset V) :=
  ∀ v ∈ I, ∀ u ∈ I, area g H v = area g H u → v = u

theorem Pack.shift (z : Pack g D A B C) (sub : I ⊆ duo g A B J)
    (one : SoloCells g (A ∪ B) I) :
    ∃ X Y, Pack g D X Y C ∧ duo g X Y J = duo g A B J ∧ I ⊆ lack g Y J := by
  let O := (I ∩ lack g A J).biUnion (area g (A ∪ B))
  have cl : Seal g (A ∪ B) O := by
    intro i hi x hx xi v vi
    obtain ⟨w,hw,xw⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨w,hw,sealArea _ hi _ xw xi v vi⟩
  obtain ⟨X,Y,zz,_,r,same⟩ := z.relabel cl J
  refine ⟨_,_,zz,same,?_⟩
  rw [r]
  intro u hu
  by_cases ua : u ∈ lack g A J
  · exact mem_union_right _ (mem_inter.mpr ⟨ua,mem_biUnion.mpr
      ⟨u,mem_inter.mpr ⟨hu,ua⟩,home⟩⟩)
  refine mem_union_left _ (mem_sdiff.mpr ⟨(mem_union.mp (sub hu)).resolve_left ua,?_⟩)
  intro h
  obtain ⟨w,hw,uw⟩ := mem_biUnion.mp h
  have e := one _ hu _ (mem_inter.mp hw).1 (areaSame uw)
  exact ua (e.symm ▸ (mem_inter.mp hw).2)

#print axioms Board.cutPair
#print axioms Board.alternative
#print axioms Pack.shift

end
end LECC.OmitRows
