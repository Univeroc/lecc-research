import LECC_OMIT_CROSS

/-! # Choose a local arrangement after receiving a set of requests -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

def Whole (g : E → Sym2 V) (D : Finset E) (J : Finset V) :=
  ∃ A B C, Pack g D A B C ∧ lack g A J = ∅

def Anchor (g : E → Sym2 V) (D : Finset E) (J O : Finset V) (v : V) :=
  ∃ A B C, Pack g D A B C ∧ lack g A J = {v} ∧ duo g A B J = O

def Alone (g : E → Sym2 V) (D : Finset E) (J : Finset V) (v : V) :=
  ∃ A B C, Pack g D A B C ∧ lack g A J = {v}

theorem Anchor.alone (a : Anchor g D J O v) : Alone g D J v := by
  obtain ⟨A,B,C,hz,one,_⟩ := a
  exact ⟨_,_,_,hz,one⟩

theorem Anchor.mem (a : Anchor g D J O v) : v ∈ O := by
  obtain ⟨A,B,C,_,one,rfl⟩ := a
  exact mem_union_left _ (by rw [one]; exact mem_singleton_self v)

theorem Anchor.second [Fintype E] [Fintype V] (a : Anchor g D J O v)
    (b : Board g D) (cl : Seal g (univ \ D) J) : ∃ u, u ≠ v ∧ Anchor g D J O u := by
  obtain ⟨A,B,C,z,one,rfl⟩ := a
  obtain ⟨u,_,ne,X,Y,zz,l,s⟩ := b.alternative z (z.sealEdge cl) one
  exact ⟨_,ne,_,_,_,zz,l,s⟩

variable [Fintype V]

def Answer (g : E → Sym2 V) (D : Finset E) (J O I : Finset V) :=
  ∃ A B C, Pack g D A B C ∧ lack g A J ⊆ O \ I ∧ SoloCells g (B ∪ C) I

def Flexible (g : E → Sym2 V) (D : Finset E) (J O : Finset V) :=
  ∃ cell : V → Finset V,
    (∀ v ∈ J, v ∈ cell v ∧ cell v ⊆ J ∧ (cell v ∩ O).card ≤ 2) ∧
    ∀ I ⊆ O, Set.InjOn cell ↑I → Answer g D J O I

theorem byPaths (z : Pack g D A B C) (cl : Seal g (A ∪ B) J)
    (b : Board g D) (sub : O ⊆ duo g A B J)
    (ans : ∀ I ⊆ O, SoloCells g (A ∪ B) I → Answer g D J O I) :
    Flexible g D J O := by
  refine ⟨area g (A ∪ B),?_,fun I h inj => ans _ h (fun _ hx _ hy eq => inj hx hy eq)⟩
  intro v hv
  exact ⟨home,areaSub hv cl,(card_le_card (inter_subset_inter (Subset.refl _) sub)).trans
    (b.duoCap z _ _)⟩

theorem Whole.flex [Fintype E] (all : Whole g D J) (b : Board g D)
    (cl : Seal g (univ \ D) J) (sub : O ⊆ J ∩ tips g D) : Flexible g D J O := by
  obtain ⟨A,B,C,z,x⟩ := all
  have little : O ⊆ duo g B C J := by
    intro v hv
    obtain ⟨vj,vd⟩ := mem_inter.mp (sub hv)
    apply b.someGap z vj vd
    by_contra no
    exact (notMem_empty v) (x ▸ (show v ∈ lack g A J from mem_sdiff.mpr ⟨vj,no⟩))
  exact byPaths z.rot (z.rot.sealEdge cl) b little fun _ _ solo =>
    ⟨_,_,_,z,by rw [x]; exact empty_subset _,solo⟩

theorem Board.noContact (b : Board g D) (z : Pack g D A B C)
    (no : ¬Whole g D J) (few : (lack g A J).card ≤ 2)
    (sub : I ⊆ lack g A J) : SoloCells g (A ∪ B) I := by
  intro v hv u hu eq
  by_contra ne
  obtain ⟨X,Y,zz,name⟩ := b.cutPair z (sub hv) (sub hu) ne eq
  have fill : ({v,u} : Finset V) = lack g A J :=
    eq_of_subset_of_card_le (insert_subset (sub hv) (singleton_subset_iff.mpr (sub hu)))
      (by rw [card_pair ne]; exact few)
  rw [← fill,sdiff_self] at name
  exact no ⟨_,_,_,zz,name⟩

theorem Board.noAnchor [Fintype E] (b : Board g D) (cl : Seal g (univ \ D) J)
    (z : Pack g D A B C) (W : duo g A B J = O) (small : O.card ≤ 4)
    (no : ¬Whole g D J) (none : ∀ v, ¬Anchor g D J O v) : Flexible g D J O := by
  refine byPaths z (z.sealEdge cl) b W.ge ?_
  intro I hi sep
  obtain ⟨X,Y,zz,same,ys⟩ := z.shift (hi.trans W.ge) sep
  have sw := same.trans W
  have pos : (lack g X J).Nontrivial := by
    apply one_lt_card.mp
    by_contra! le
    have ne : lack g X J ≠ ∅ := fun h => no ⟨_,_,_,zz,h⟩
    have eq : (lack g X J).card = 1 := by
      have p := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
      omega
    obtain ⟨v,h⟩ := card_eq_one.mp eq
    exact none v ⟨_,_,_,zz,h,sw⟩
  have cnt := b.duoSum zz J
  rw [sw] at cnt
  have two := one_lt_card.mpr pos
  have low := b.noContact zz.rot no (by omega) ys
  refine ⟨_,_,_,zz,?_,low⟩
  intro v hv
  exact mem_sdiff.mpr ⟨sw ▸ (show v ∈ duo g X Y J from mem_union_left _ hv),
    fun vi => disjoint_left.mp (b.gapDis zz) hv (ys vi)⟩

#print axioms Whole.flex
#print axioms Board.noAnchor

end
end LECC.OmitRows
