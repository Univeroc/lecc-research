import LECC_OMIT_AREA

/-! # Counting the missing ends of each ordinary row -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

structure Tait (g : E → Sym2 V) (s : E → ℕ) : Prop where
  noLoop : ∀ i, ¬(g i).IsDiag
  ok : Proper g s
  bd : ∀ i, s i < 3
  full : ∀ v k, k < 3 → ∃ i, v ∈ g i ∧ s i = k

theorem Tait.unique (G : Tait g s) (vi : v ∈ g i) (vj : v ∈ g j) (eq : s i = s j) :
    i = j := by
  by_contra ne
  exact G.ok _ _ ⟨ne,v,vi,vj⟩ eq

variable [Fintype E]

def foot (g : E → Sym2 V) (s : E → ℕ) (D : Finset E) (k : ℕ) (J : Finset V) :=
  J ∩ tips g (D ∩ line s k)

theorem mem_foot : v ∈ foot g s D k J ↔ v ∈ J ∧ ∃ i ∈ D, v ∈ g i ∧ s i = k := by
  simp only [foot,mem_inter,mem_tips,line,mem_filter,mem_univ,true_and]
  exact and_congr_right fun _ => exists_congr fun _ => by tauto

theorem footAdd (d0 : Matching g D) (ne : a ≠ b) :
    Disjoint (foot g s D a J) (foot g s D b J) := by
  apply disjoint_left.mpr
  intro v ha hb
  obtain ⟨_,i,id,vi,ia⟩ := mem_foot.mp ha
  obtain ⟨_,j,jd,vj,jb⟩ := mem_foot.mp hb
  exact ne (ia.symm.trans ((congrArg s (d0.ends id jd vi vj)).trans jb))

theorem Tait.amount (G : Tait g s) (d0 : Matching g D) (J : Finset V) :
    (foot g s D 0 J).card + (foot g s D 1 J).card + (foot g s D 2 J).card =
    (J ∩ tips g D).card := by
  have eq : foot g s D 0 J ∪ foot g s D 1 J ∪ foot g s D 2 J = J ∩ tips g D := by
    ext v
    simp only [mem_union,mem_foot,mem_inter,mem_tips]
    constructor
    · rintro ((⟨h,i,hi,vi,_⟩|⟨h,i,hi,vi,_⟩)|⟨h,i,hi,vi,_⟩) <;> exact ⟨h,i,hi,vi⟩
    rintro ⟨h,i,hi,vi⟩
    have bd := G.bd i
    rcases (show s i = 0 ∨ s i = 1 ∨ s i = 2 by omega) with a|b|c
    · exact .inl (.inl ⟨h,i,hi,vi,a⟩)
    · exact .inl (.inr ⟨h,i,hi,vi,b⟩)
    exact .inr ⟨h,i,hi,vi,c⟩
  have h : Disjoint (foot g s D 0 J ∪ foot g s D 1 J) (foot g s D 2 J) :=
    disjoint_union_left.mpr ⟨footAdd d0 (by decide),footAdd d0 (by decide)⟩
  rw [← card_union_of_disjoint (footAdd d0 (by decide : 0 ≠ 1)),
    ← card_union_of_disjoint h,eq]

theorem Tait.parity (G : Tait g s) (k3 : k < 3) (cl : Seal g (line s k \ D) J) :
    2 * (inside g (line s k \ D) J).card + (foot g s D k J).card = J.card := by
  let Y := inside g (line s k \ D) J
  have info (i) (hi : i ∈ Y) : s i = k ∧ i ∉ D ∧ ∀ v ∈ g i, v ∈ J := by
    obtain ⟨t,u,uj,ui⟩ := mem_filter.mp hi
    obtain ⟨h,nh⟩ := mem_sdiff.mp t
    exact ⟨(mem_filter.mp h).2,nh,cl i t u uj ui⟩
  have mat : Matching g Y := fun i hi j hj ij =>
    G.ok i j ij ((info i hi).1.trans (info j hj).1.symm)
  have eq : tips g Y ∪ foot g s D k J = J := by
    apply Subset.antisymm
    · refine union_subset ?_ inter_subset_left
      intro v hv
      obtain ⟨i,hi,vi⟩ := mem_tips.mp hv
      exact (info i hi).2.2 v vi
    intro v hv
    obtain ⟨i,vi,ik⟩ := G.full v k k3
    by_cases id : i ∈ D
    · exact mem_union_right _ (mem_foot.mpr ⟨hv,i,id,vi,ik⟩)
    have iy : i ∈ Y := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ik⟩,id⟩,v,hv,vi⟩
    exact mem_union_left _ (mem_tips.mpr ⟨_,iy,vi⟩)
  have dis : Disjoint (tips g Y) (foot g s D k J) := by
    apply disjoint_left.mpr
    intro v hv vt
    obtain ⟨i,hi,vi⟩ := mem_tips.mp hv
    obtain ⟨_,j,jd,vj,jk⟩ := mem_foot.mp vt
    have eqij := G.unique vi vj ((info i hi).1.trans jk.symm)
    exact (info i hi).2.1 (eqij.symm ▸ jd)
  have t := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,mat.double G.noLoop,mul_comm] at t
  exact t

#print axioms Tait.amount
#print axioms Tait.parity

end
end LECC.OmitRows
