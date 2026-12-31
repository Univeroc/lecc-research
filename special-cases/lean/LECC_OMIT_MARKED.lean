import LECC_OMIT_TWO

/-! # Picking a first row in a component with marked or unmarked ends -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

def Intact (g : E → Sym2 V) (s : E → ℕ) (D : Finset E) (J : Finset V) :=
  ∃ k, k < 3 ∧ ∀ e ∈ D, ∀ v ∈ J, v ∈ g e → s e ≠ k

def Marked (g : E → Sym2 V) (s : E → ℕ) (D T : Finset E) (J : Finset V) :=
  (J ∩ tips g T).card ≤ 2 ∧
  ∃ a b : ℕ, a < 3 ∧ b < 3 ∧ a ≠ b ∧
    ∀ e ∈ D, ∀ v ∈ J, v ∈ g e → s e = a ∨ s e = b → e ∈ T

def Permitted (g : E → Sym2 V) (s : E → ℕ) (D T : Finset E) (J I : Finset V) (k : ℕ) :=
  k < 3 ∧ ∀ e ∈ D, ∀ v ∈ J, v ∈ g e → s e = k → e ∈ T ∧ v ∉ I

theorem Marked.choose (ma : Marked g s D T J) (d0 : Matching g D)
    (one : ∀ v ∈ I, v ∈ J → ∀ u ∈ I, u ∈ J → v = u) :
    ∃ k, Permitted g s D T J I k := by
  obtain ⟨_,a,b,aa,bb,ne,mark⟩ := ma
  by_cases used : ∃ e ∈ D, ∃ v ∈ J, v ∈ g e ∧ s e = a ∧ v ∈ I
  · obtain ⟨e,ed,v,vj,ve,ea,vi⟩ := used
    refine ⟨b,bb,?_⟩
    intro f fd u uj uf fb
    refine ⟨mark _ fd _ uj uf (.inr fb),?_⟩
    intro ui
    have eq := d0.ends ed fd ve (show v ∈ g f from (one _ vi vj _ ui uj).symm ▸ uf)
    exact ne (ea.symm.trans ((congrArg s eq).trans fb))
  refine ⟨a,aa,?_⟩
  intro e ed v vj ve ea
  exact ⟨mark _ ed _ vj ve (.inl ea),fun vi => used ⟨e,ed,v,vj,ve,ea,vi⟩⟩

def markedTwo (s : E → ℕ) (D : Finset E) := D.filter fun e => s e = 0 ∨ s e = 1

variable [Fintype E]

theorem Tait.smallRoom (G : Tait g s) (d0 : Matching g D)
    (cl : Seal g (univ \ D) J) (low : (J ∩ tips g D).card ≤ 4) :
    Intact g s D J ∨ Marked g s D (markedTwo s D) J := by
  by_cases yes : Intact g s D J
  · exact .inl yes
  have pos (a) (a3 : a < 3) : 0 < (foot g s D a J).card := by
    by_contra h
    apply yes
    refine ⟨a,a3,?_⟩
    intro e ed v vj ve ea
    exact h (card_pos.mpr ⟨v,mem_foot.mpr ⟨vj,e,ed,ve,ea⟩⟩)
  have span (a) (a3 : a < 3) := G.parity (D := D) a3
    (show Seal g (line s a \ D) J from fun _ hi =>
      cl _ (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩))
  have p := pos 0 (by decide)
  have q := pos 1 (by decide)
  have r := pos 2 (by decide)
  have x := span 0 (by decide)
  have y := span 1 (by decide)
  have z := span 2 (by decide)
  have cnt := G.amount d0 J
  right
  refine ⟨?_,0,1,by decide,by decide,by decide,?_⟩
  · have sub : J ∩ tips g (markedTwo s D) ⊆ foot g s D 0 J ∪ foot g s D 1 J := by
      intro v hv
      obtain ⟨vj,t⟩ := mem_inter.mp hv
      obtain ⟨i,hi,vi⟩ := mem_tips.mp t
      obtain ⟨id,pair⟩ := mem_filter.mp hi
      rcases pair with a|b
      · exact mem_union_left _ (mem_foot.mpr ⟨vj,i,id,vi,a⟩)
      exact mem_union_right _ (mem_foot.mpr ⟨vj,i,id,vi,b⟩)
    refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
    omega
  exact fun _ he _ _ _ eq => mem_filter.mpr ⟨he,eq⟩

#print axioms Marked.choose
#print axioms Tait.smallRoom

end
end LECC.OmitRows
