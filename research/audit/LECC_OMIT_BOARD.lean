import LECC_OMIT_PACK

/-! # Count the unmatched vertices of a partial row before and after switching -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

structure Board (g : E → Sym2 V) (D : Finset E) : Prop where
  cubic : ∃ s, Tait g s
  mat : Matching g D

theorem Board.nl (b : Board g D) (i) : ¬(g i).IsDiag := by
  obtain ⟨s,t⟩ := b.cubic
  exact t.noLoop i

theorem Board.gapDis (b : Board g D) (z : Pack g D A B C) :
    Disjoint (lack g A J) (lack g B J) := by
  obtain ⟨s,t⟩ := b.cubic
  apply disjoint_left.mpr
  intro v a m
  have belongs (i) (vi : v ∈ g i) : i ∈ D ∨ i ∈ C := by
    by_cases id : i ∈ D
    · exact .inl id
    right
    rcases mem_union.mp (z.cover i id) with ab | ic
    · rcases mem_union.mp ab with ia | ib
      · exact False.elim ((mem_lack.mp a).2 i ia vi)
      exact False.elim ((mem_lack.mp m).2 i ib vi)
    exact ic
  obtain ⟨x,vx,x0⟩ := t.full v 0 (by decide)
  obtain ⟨y,vy,y1⟩ := t.full v 1 (by decide)
  obtain ⟨w,vw,w2⟩ := t.full v 2 (by decide)
  have diff {i j} (vi : v ∈ g i) (vj : v ∈ g j) (ne : s i ≠ s j)
      (iD : i ∈ D) : j ∈ C :=
    (belongs j vj).resolve_left fun jD => ne (congrArg s (b.mat.ends iD jD vi vj))
  rcases belongs x vx with xd|xc
  · have yc := diff vx vy (by omega) xd
    have wc := diff vx vw (by omega) xd
    have := congrArg s (z.third.ends yc wc vy vw)
    omega
  have yd := (belongs y vy).resolve_right fun yc =>
    (show s x ≠ s y by omega) (congrArg s (z.third.ends xc yc vx vy))
  have wc := diff vy vw (by omega) yd
  have := congrArg s (z.third.ends xc wc vx vw)
  omega

theorem Board.high (b : Board g D) (z : Pack g D A B C)
    (vd : v ∈ tips g D) (vt : twice g (B ∪ C) v) : v ∉ tips g A := by
  obtain ⟨s,t⟩ := b.cubic
  obtain ⟨e,ed,ve⟩ := mem_tips.mp vd
  obtain ⟨x,xh,y,yh,xy,vx,vy⟩ := vt
  intro va
  obtain ⟨i,ia,vi⟩ := mem_tips.mp va
  have dis : Disjoint A (B ∪ C) := disjoint_union_right.mpr ⟨z.ab,z.ac⟩
  have ne (j) (nj : j ∉ D) (vj : v ∈ g j) : s e ≠ s j :=
    t.ok e j ⟨fun h => nj (h ▸ ed),v,ve,vj⟩
  have avoid (j) (jh : j ∈ B ∪ C) (vj : v ∈ g j) : s i ≠ s j :=
    t.ok i j ⟨fun h => disjoint_left.mp dis ia (h.symm ▸ jh),v,vi,vj⟩
  have h1 := ne x (z.rot.pair xh) vx
  have h2 := ne y (z.rot.pair yh) vy
  have h3 := ne i (z.pair (mem_union_left _ ia)) vi
  have h4 := avoid x xh vx
  have h5 := avoid y yh vy
  have h6 := t.ok x y ⟨xy,v,vx,vy⟩
  have e3 := t.bd e
  have x3 := t.bd x
  have y3 := t.bd y
  have i3 := t.bd i
  omega

theorem Board.someGap (b : Board g D) (z : Pack g D A B C) (vj : v ∈ J)
    (vd : v ∈ tips g D) (used : v ∈ tips g A) :
    v ∈ lack g B J ∪ lack g C J := by
  by_contra no
  have vb : v ∈ tips g B := by
    by_contra nb
    exact no (mem_union_left _ (mem_sdiff.mpr ⟨vj,nb⟩))
  have vc : v ∈ tips g C := by
    by_contra nc
    exact no (mem_union_right _ (mem_sdiff.mpr ⟨vj,nc⟩))
  obtain ⟨x,xb,vx⟩ := mem_tips.mp vb
  obtain ⟨y,yc,vy⟩ := mem_tips.mp vc
  exact b.high z vd ⟨x,mem_union_left _ xb,y,mem_union_right _ yc,
    fun h => disjoint_left.mp z.bc xb (h.symm ▸ yc),vx,vy⟩ used

theorem Matching.balance (m : Matching g A) (cl : Seal g A J) (nl : ∀ i, ¬(g i).IsDiag) :
    2 * (inside g A J).card + (lack g A J).card = J.card := by
  have eq : tips g (inside g A J) = J ∩ tips g A := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,vi⟩ := mem_tips.mp h
      obtain ⟨ia,u,uj,ui⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨cl _ ia _ uj ui _ vi,mem_tips.mpr ⟨_,ia,vi⟩⟩
    intro h
    obtain ⟨vj,va⟩ := mem_inter.mp h
    obtain ⟨i,ia,vi⟩ := mem_tips.mp va
    exact mem_tips.mpr ⟨i,mem_filter.mpr ⟨ia,v,vj,vi⟩,vi⟩
  have h := (m.sub (show inside g A J ⊆ A from filter_subset ..)).double nl
  rw [eq,mul_comm] at h
  rw [← h,add_comm]
  exact card_sdiff_add_card_inter ..

#print axioms Board.high
#print axioms Matching.balance

end
end LECC.OmitRows
