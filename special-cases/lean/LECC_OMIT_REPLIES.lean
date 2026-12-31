import LECC_OMIT_FLEX_FOUR

/-! # One choice of receivers and independent choices of the three local rows -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

variable {α β γ : Finset V → Finset E} [Fintype V] [Fintype E]

def Welcomes (g : E → Sym2 V) (D T : Finset E) :=
  ∀ v, Flexible g D (region g D v) (region g D v ∩ tips g T)

structure Replies (g : E → Sym2 V) (D T : Finset E) (I : Finset V)
    (α β γ : Finset V → Finset E) : Prop where
  hit : ∀ e ∈ T, ∃ v ∈ I, v ∈ g e
  rows : ∀ v, Pack g D (α (region g D v)) (β (region g D v)) (γ (region g D v))
  chosen : ∀ v, lack g (α (region g D v)) (region g D v) ⊆
    (region g D v ∩ tips g T) \ (region g D v ∩ I)
  split : ∀ v, SoloCells g (β (region g D v) ∪ γ (region g D v)) (region g D v ∩ I)

theorem Board.getReplies (b : Board g D) (sub : T ⊆ D) (all : Welcomes g D T) :
    ∃ I α β γ, Replies g D T I α β γ := by
  let R := region g D
  have pick (J : Finset V) : ∃ cell : V → Finset V, (∃ v, R v = J) →
      (∀ v ∈ J, v ∈ cell v ∧ cell v ⊆ J ∧ (cell v ∩ (J ∩ tips g T)).card ≤ 2) ∧
      ∀ I ⊆ J ∩ tips g T, Set.InjOn cell ↑I → Answer g D J (J ∩ tips g T) I := by
    by_cases yes : ∃ v, R v = J
    · obtain ⟨v,rfl⟩ := yes
      obtain ⟨x,h⟩ := all v
      exact ⟨x,fun _ => h⟩
    exact ⟨fun _ => ∅,fun h => (yes h).elim⟩
  choose cells hc using pick
  let slot (v) := cells (R v) v
  have hslot (v) := (hc _ ⟨v,rfl⟩).1 v home
  have le (v) : (slot v ∩ tips g T).card ≤ 2 := by
    refine (card_le_card ?_).trans (hslot v).2.2
    intro u hu
    obtain ⟨h,k⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨h,mem_inter.mpr ⟨(hslot v).2.1 h,k⟩⟩
  obtain ⟨I,f⟩ := (b.mat.sub sub).receivers b.nl slot (fun v => (hslot v).1) le
  have reply (v) : Answer g D (R v) (R v ∩ tips g T) (R v ∩ I) := by
    apply (hc _ ⟨v,rfl⟩).2 _ (inter_subset_inter (Subset.refl _) f.source)
    intro x hx y hy eq
    obtain ⟨xv,xi⟩ := mem_inter.mp hx
    obtain ⟨yv,yi⟩ := mem_inter.mp hy
    have a : R x = R v := areaSame xv
    have c : R y = R v := areaSame yv
    apply f.unique x xi y yi
    unfold slot
    rw [a,c]
    exact eq
  have data (J : Finset V) : ∃ A B C, (∃ v, R v = J) →
      Pack g D A B C ∧ lack g A J ⊆ (J ∩ tips g T) \ (J ∩ I) ∧ SoloCells g (B ∪ C) (J ∩ I) := by
    by_cases yes : ∃ v, R v = J
    · obtain ⟨v,rfl⟩ := yes
      obtain ⟨A,B,C,h⟩ := reply v
      exact ⟨A,B,C,fun _ => h⟩
    exact ⟨∅,∅,∅,fun h => (yes h).elim⟩
  choose a d c h using data
  exact ⟨_,a,d,c,f.receives,fun v => (h _ ⟨v,rfl⟩).1,
    fun v => (h _ ⟨v,rfl⟩).2.1,fun v => (h _ ⟨v,rfl⟩).2.2⟩

#print axioms Board.getReplies

end
end LECC.OmitRows
