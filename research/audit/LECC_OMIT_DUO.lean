import LECC_OMIT_BOARD

/-! # Exact endpoints of two-row paths -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

def duo (g : E → Sym2 V) (A B : Finset E) (J : Finset V) := lack g A J ∪ lack g B J

theorem duoMem : v ∈ duo g A B J ↔ v ∈ J ∧ (v ∉ tips g A ∨ v ∉ tips g B) := by
  simp only [duo,lack,mem_union,mem_sdiff,and_or_left]

theorem Seal.lower (cl : Seal g F J) (sub : H ⊆ F) : Seal g H J :=
  fun _ h => cl _ (sub h)

theorem Board.duoSum (b : Board g D) (z : Pack g D A B C) (J) :
    (duo g A B J).card = (lack g A J).card + (lack g B J).card :=
  card_union_of_disjoint (b.gapDis z)

theorem Board.twoCount (b : Board g D) (z : Pack g D A B C) (cl : Seal g (A ∪ B) J) :
    2 * (inside g (A ∪ B) J).card + (duo g A B J).card = 2 * J.card := by
  have ma := z.first.balance (cl.lower subset_union_left) b.nl
  have mb := z.second.balance (cl.lower subset_union_right) b.nl
  have se : Disjoint (inside g A J) (inside g B J) :=
    z.ab.mono (filter_subset ..) (filter_subset ..)
  have eq : inside g (A ∪ B) J = inside g A J ∪ inside g B J := filter_union ..
  rw [b.duoSum z,eq,card_union_of_disjoint se]
  omega

variable [Fintype V]

theorem Board.duoCap (b : Board g D) (z : Pack g D A B C) (J) (v) :
    (area g (A ∪ B) v ∩ duo g A B J).card ≤ 2 := by
  have sub : area g (A ∪ B) v ∩ duo g A B J ⊆ duo g A B (area g (A ∪ B) v) := by
    intro u hu
    exact duoMem.mpr ⟨(mem_inter.mp hu).1,(duoMem.mp (mem_inter.mp hu).2).2⟩
  refine (card_le_card sub).trans ?_
  have h := b.twoCount z (sealArea (g := g) (H := A ∪ B) (v := v))
  have l := areaTree g (A ∪ B) v
  omega

theorem Board.duoMate (b : Board g D) (z : Pack g D A B C) (cl : Seal g (A ∪ B) J)
    (h : v ∈ duo g A B J) :
    ∃ u ∈ duo g A B J, u ≠ v ∧ u ∈ area g (A ∪ B) v := by
  let Y := area g (A ∪ B) v
  have vy : v ∈ duo g A B Y := duoMem.mpr ⟨home,(duoMem.mp h).2⟩
  have ne : (duo g A B Y).Nontrivial := by
    have c := b.twoCount z (show Seal g (A ∪ B) Y from sealArea)
    have p := card_pos.mpr ⟨_,vy⟩
    apply one_lt_card.mp
    omega
  obtain ⟨u,hu,n⟩ := ne.exists_ne v
  obtain ⟨uy,m⟩ := duoMem.mp hu
  exact ⟨u,duoMem.mpr ⟨areaSub (duoMem.mp h).1 cl uy,m⟩,n,uy⟩

theorem Board.lockPair (b : Board g D) (z : Pack g D A B C)
    (x : v ∈ duo g A B J) (y : u ∈ duo g A B J) (ne : v ≠ u)
    (eq : area g (A ∪ B) v = area g (A ∪ B) u) :
    area g (A ∪ B) v ∩ duo g A B J = {v,u} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_inter.mpr ⟨home,x⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨eq.symm ▸ home,y⟩))
  rw [card_pair ne]
  exact b.duoCap z _ _

#print axioms Board.duoCap
#print axioms Board.duoMate
#print axioms Board.lockPair

end
end LECC.OmitRows
