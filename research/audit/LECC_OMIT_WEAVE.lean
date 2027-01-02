import LECC_OMIT_REPLIES

/-! # Assemble the selected local colourings in the original multigraph -/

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

def weave (g : E → Sym2 V) (D : Finset E) (α : Finset V → Finset E) :=
  univ.filter fun i => i ∉ D ∧ i ∈ α (region g D (g i).out.1)

theorem regionStep (id : i ∉ D) (vi : v ∈ g i) (ui : u ∈ g i) :
    region g D v = region g D u :=
  areaStep (mem_sdiff.mpr ⟨mem_univ _,id⟩) vi ui

theorem weaveAt (vi : v ∈ g i) :
    i ∈ weave g D α ↔ i ∉ D ∧ i ∈ α (region g D v) := by
  simp only [weave,mem_filter,mem_univ,true_and]
  exact and_congr_right fun id => by rw [regionStep id (Sym2.out_fst_mem _) vi]

theorem weaveMat (z : ∀ v, Matching g (α (region g D v))) : Matching g (weave g D α) := by
  intro i hi j hj ij
  obtain ⟨v,vi,vj⟩ := ij.2
  exact z v _ ((weaveAt vi).mp hi).2 _ ((weaveAt vj).mp hj).2 ij

theorem Replies.full (z : Replies g D T I α β γ) :
    Rows g D (weave g D α) (weave g D β) (weave g D γ) := by
  refine ⟨weaveMat (fun v => (z.rows v).first),weaveMat (fun v => (z.rows v).second),
    weaveMat (fun v => (z.rows v).third),?_,?_⟩
  · intro i hi
    simp only [mem_union,weaveAt (Sym2.out_fst_mem (g i))] at hi
    tauto
  intro i id
  have h := (z.rows (g i).out.1).cover i id
  simp only [mem_union,weaveAt (Sym2.out_fst_mem (g i)),and_iff_right id] at h ⊢
  exact h

def route (g : E → Sym2 V) (D : Finset E) (β γ : Finset V → Finset E) (v : V) :=
  area g (β (region g D v) ∪ γ (region g D v)) v

theorem weavePair (vi : v ∈ g i) (hi : i ∈ weave g D β ∪ weave g D γ) :
    i ∉ D ∧ i ∈ β (region g D v) ∪ γ (region g D v) := by
  simp only [mem_union,weaveAt vi,← and_or_left] at hi
  exact ⟨hi.1,mem_union.mpr hi.2⟩

theorem weaveRoute : Tracked g (weave g D β ∪ weave g D γ) (route g D β γ) := by
  intro i hi v vi u ui
  obtain ⟨id,ih⟩ := weavePair vi hi
  unfold route
  rw [← regionStep id vi ui]
  exact areaStep ih vi ui

theorem Replies.splitRoute (z : Replies g D T I α β γ)
    (vi : v ∈ I) (ui : u ∈ I) (eq : route g D β γ v = route g D β γ u) : v = u := by
  have uv : u ∈ route g D β γ v := eq.symm ▸ (show u ∈ route g D β γ u from home)
  have inV : u ∈ region g D v := areaSub home ((z.rows v).rot.sealEdge sealArea) uv
  exact z.split v v (mem_inter.mpr ⟨home,vi⟩) u (mem_inter.mpr ⟨inV,ui⟩) (areaSame uv).symm

theorem Replies.tag (z : Replies g D T I α β γ) (b : Board g D) (sub : T ⊆ D) :
    Tagged g D (weave g D β ∪ weave g D γ) I := by
  intro e ed v ve high
  obtain ⟨x,xh,y,yh,ne,vx,vy⟩ := high
  have out := b.high (z.rows v) (mem_tips.mpr ⟨e,ed,ve⟩)
    ⟨x,(weavePair vx xh).2,y,(weavePair vy yh).2,ne,vx,vy⟩
  obtain ⟨h,no⟩ := mem_sdiff.mp (z.chosen v (mem_sdiff.mpr ⟨home,out⟩))
  obtain ⟨f,ft,vf⟩ := mem_tips.mp (mem_inter.mp h).2
  have et : e ∈ T := (b.mat.ends ed (sub ft) ve vf).symm ▸ ft
  exact ⟨fun vi => no (mem_inter.mpr ⟨home,vi⟩),z.hit _ et⟩

theorem Welcomes.solve (ok : Welcomes g D T) (b : Board g D) (sub : T ⊆ D)
    (M : Missing g L a D) : Sol g L := by
  obtain ⟨_,_,_,_,z⟩ := b.getReplies sub ok
  exact z.full.byTags M (z.tag b sub) weaveRoute (fun _ vi _ ui => z.splitRoute vi ui)

#print axioms Replies.full
#print axioms Replies.tag
#print axioms Welcomes.solve

end
end LECC.OmitRows
