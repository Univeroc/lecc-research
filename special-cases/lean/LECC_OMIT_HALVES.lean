import LECC_OMIT_CLASH

/-! # Splitting a four-element set along all obstructed pairs -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem Anchor.spare (a : Anchor g D J O v₁) (b : Board g D)
    (h : Clash g D J O v u) (k : Clash g D J O v w)
    (x : v₂ ∈ O) (xv : v₂ ≠ v) (xu : v₂ ≠ u) (xw : v₂ ≠ w)
    (small : O.card ≤ 4) (notv : v₁ ≠ v) (ne : u ≠ w) :
    Alone g D J v₂ := by
  by_cases same : v₂ = v₁
  · exact same.symm ▸ a.alone
  by_cases alt : v₁ = u
  · exact a.rest b k notv (by rwa [alt]) x xv xw same small
  exact a.rest b h notv alt x xv xu same small

theorem Anchor.unique (a : Anchor g D J O v₁) (b : Board g D)
    (cl : Seal g (univ \ D) J) (sub : O ⊆ J ∩ tips g D) (four : O.card = 4)
    (h : Clash g D J O v u) (k : Clash g D J O v w) : u = w := by
  by_contra ne
  have less : ({v,u,w} : Finset V).card < O.card := by
    rw [card_insert_of_notMem (by simp [h.ne,k.ne]),card_pair ne,four]
    decide
  obtain ⟨x,xo,out⟩ := exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨xv,xu,xw⟩ := out
  have alt : Alone g D J x := by
    by_cases nv : v₁ = v
    · obtain ⟨y,ny,ya⟩ := a.second b cl
      exact ya.spare b h k xo xv xu xw four.le (by rwa [← nv]) ne
    exact a.spare b h k xo xv xu xw four.le nv ne
  exact ne (b.noTwo sub h k alt xo xv xu xw)

theorem Anchor.halves (a : Anchor g D J O v₁) (b : Board g D)
    (cl : Seal g (univ \ D) J) (sub : O ⊆ J ∩ tips g D) (four : O.card = 4) :
    ∃ Y ⊆ O, Y.card = 2 ∧ ∀ v ∈ Y, ∀ u ∈ O \ Y, ¬Clash g D J O v u := by
  by_cases has : ∃ v u, Clash g D J O v u
  · obtain ⟨v,u,h⟩ := has
    refine ⟨{v,u},insert_subset h.left (singleton_subset_iff.mpr h.right),card_pair h.ne,?_⟩
    intro x hx y hy k
    have out := (mem_sdiff.mp hy).2
    apply out
    rw [mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact .inr (a.unique b cl sub four k h)
    exact .inl (a.unique b cl sub four k h.rev)
  obtain ⟨Y,subY,two⟩ := exists_subset_card_eq (show 2 ≤ O.card by omega)
  exact ⟨Y,subY,two,fun v _ u _ bad => has ⟨v,u,bad⟩⟩

theorem Anchor.short (a : Anchor g D J O v₁) (b : Board g D)
    (cl : Seal g (univ \ D) J) (le : I.card ≤ 1) : Answer g D J O I := by
  have alt : ∃ v, Anchor g D J O v ∧ v ∉ I := by
    by_cases inI : v₁ ∈ I
    · obtain ⟨u,ne,au⟩ := a.second b cl
      exact ⟨u,au,fun ui => ne (card_le_one.mp le _ ui _ inI)⟩
    exact ⟨v₁,a,inI⟩
  obtain ⟨x,ax,out⟩ := alt
  have xo := ax.mem
  obtain ⟨A,B,C,z,one,_⟩ := ax
  refine ⟨_,_,_,z,?_,fun _ hu _ hv _ => card_le_one.mp le _ hu _ hv⟩
  rw [one]
  exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨xo,out⟩)

#print axioms Anchor.unique
#print axioms Anchor.halves

end
end LECC.OmitRows
