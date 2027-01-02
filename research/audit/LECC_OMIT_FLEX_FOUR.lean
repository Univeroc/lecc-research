import LECC_OMIT_HALVES

/-! # Local flexibility for any number of third-row omissions -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

theorem divideReceivers (sub : I ⊆ O) (two : 1 < I.card)
    (inj : Set.InjOn (fun v => if v ∈ J then J else Rv) ↑I) :
    ∃ v ∈ J, ∃ u ∈ O \ J, v ∈ O ∧ I = {v,u} := by
  obtain ⟨v,hv,u,hu,ne⟩ := one_lt_card.mp two
  have get (x) (hx : x ∈ I) (y) (hy : y ∈ I) (xy : x ≠ y) (m : x ∈ J) :
      ∃ v ∈ J, ∃ u ∈ O \ J, v ∈ O ∧ I = {v,u} := by
    have n : y ∉ J := fun t => xy (inj hx hy (by simp only [ite_eq_left m,ite_eq_left t]))
    refine ⟨x,m,y,mem_sdiff.mpr ⟨sub hy,n⟩,sub hx,?_⟩
    apply Subset.antisymm _ (insert_subset hx (singleton_subset_iff.mpr hy))
    intro w hw
    rw [mem_insert,mem_singleton]
    by_cases wj : w ∈ J
    · exact .inl (inj hw hx (by simp only [ite_eq_left wj,ite_eq_left m]))
    exact .inr (inj hw hy (by simp only [ite_eq_right wj,ite_eq_right n]))
  by_cases vj : v ∈ J
  · exact get _ hv _ hu ne vj
  have uj : u ∈ J := by
    by_contra no
    exact ne (inj hv hu (by simp only [ite_eq_right vj,ite_eq_right no]))
  exact get _ hu _ hv ne.symm uj

variable [Fintype V] [Fintype E]

theorem Anchor.flex (a : Anchor g D J O v₁) (b : Board g D)
    (cl : Seal g (univ \ D) J) (sub : O ⊆ J ∩ tips g D) (four : O.card = 4) :
    Flexible g D J O := by
  obtain ⟨Y,yo,sz,safe⟩ := a.halves b cl sub four
  refine ⟨(fun v => if v ∈ Y then Y else J \ Y),?_,?_⟩
  · intro v hv
    dsimp only
    split
    next h =>
      exact ⟨h,yo.trans (sub.trans inter_subset_left),
        (card_le_card inter_subset_left).trans sz.le⟩
    next h =>
      have sm : (J \ Y) ∩ O ⊆ O \ Y := fun _ hu =>
        mem_sdiff.mpr ⟨(mem_inter.mp hu).2,(mem_sdiff.mp (mem_inter.mp hu).1).2⟩
      refine ⟨mem_sdiff.mpr ⟨hv,h⟩,sdiff_subset,(card_le_card sm).trans ?_⟩
      rw [card_sdiff_of_subset yo,four,sz]
  intro I hi inj
  rcases le_or_gt I.card 1 with le|gt
  · exact a.short b cl le
  obtain ⟨v,vy,u,uy,vo,rfl⟩ := divideReceivers hi gt inj
  by_contra no
  exact safe v vy u uy ⟨vo,(mem_sdiff.mp uy).1,
    fun h => (mem_sdiff.mp uy).2 (h ▸ vy),no⟩

theorem Board.flex4 (b : Board g D) (cl : Seal g (univ \ D) J)
    (z : Pack g D A B C) (eq : duo g A B J = O)
    (sub : O ⊆ J ∩ tips g D) (sm : O.card ≤ 4) : Flexible g D J O := by
  by_cases yes : Whole g D J
  · exact yes.flex b cl sub
  by_cases found : ∃ v, Anchor g D J O v
  · obtain ⟨v,a⟩ := found
    by_cases four : O.card = 4
    · exact a.flex b cl sub four
    have cnt := b.twoCount z (z.sealEdge cl)
    rw [eq] at cnt
    have le : O.card ≤ 2 := by omega
    refine ⟨fun _ => J,fun _ h => ⟨h,Subset.refl _,(card_le_card inter_subset_right).trans le⟩,?_⟩
    intro I _ inj
    exact a.short b cl (card_le_one.mpr fun _ hi _ hj => inj hi hj rfl)
  exact b.noAnchor cl z eq sm yes (not_exists.mp found)

#print axioms Anchor.flex
#print axioms Board.flex4

end
end LECC.OmitRows
