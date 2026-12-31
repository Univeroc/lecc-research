import LECC_OMIT_WEAVE

/-! # Four marked ends per region, in particular six arbitrary ends -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {R₁ R₂ M₁ N₁ M₂ N₂ : Finset V} {P₁ P₂ : Finset E} {v₁ v₂ v₃ v₄ : V}

variable [Fintype E]

theorem Tait.pack (G : Tait g s) (D : Finset E) :
    Pack g D (line s 0 \ D) (line s 1 \ D) (line s 2 \ D) := by
  have z := ofRows G.ok G.bd
  exact ⟨z.drop D,z.ab.mono sdiff_subset sdiff_subset,z.ac.mono sdiff_subset sdiff_subset,
    z.bc.mono sdiff_subset sdiff_subset⟩

theorem Tait.footLack (G : Tait g s) (k3 : k < 3) (D : Finset E) (J : Finset V) :
    lack g (line s k \ D) J = foot g s D k J := by
  ext v
  rw [mem_lack,mem_foot]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro no
    obtain ⟨i,vi,ik⟩ := G.full v k k3
    refine ⟨i,?_,vi,ik⟩
    by_contra id
    exact no i (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ik⟩,id⟩) vi
  rintro ⟨i,id,vi,ik⟩ j hj vj
  obtain ⟨jl,nd⟩ := mem_sdiff.mp hj
  have eq := G.unique vi vj (ik.trans (mem_filter.mp jl).2.symm)
  exact nd (eq ▸ id)

theorem Tait.markDuo (G : Tait g s) (D : Finset E) (J : Finset V) :
    duo g (line s 0 \ D) (line s 1 \ D) J = J ∩ tips g (markedTwo s D) := by
  rw [duo,G.footLack (by decide : 0 < 3),G.footLack (by decide : 1 < 3)]
  ext v
  simp only [mem_union,mem_foot,mem_inter,mem_tips,markedTwo,mem_filter]
  constructor
  · rintro (⟨vj,i,id,vi,hi⟩|⟨vj,i,id,vi,hi⟩)
    · exact ⟨vj,i,⟨id,.inl hi⟩,vi⟩
    exact ⟨vj,i,⟨id,.inr hi⟩,vi⟩
  rintro ⟨vj,i,⟨id,ha|hb⟩,vi⟩
  · exact .inl ⟨vj,i,id,vi,ha⟩
  exact .inr ⟨vj,i,id,vi,hb⟩

def Suits (g : E → Sym2 V) (D T : Finset E) (J : Finset V) :=
  Whole g D J ∨ ((J ∩ tips g T).card ≤ 4 ∧ ∃ A B C, Pack g D A B C ∧
    duo g A B J = J ∩ tips g T)

variable [Fintype V]

theorem Board.adaptive (b : Board g D) (sub : T ⊆ D)
    (all : ∀ v, Suits g D T (region g D v)) (M : Missing g L a D) : Sol g L := by
  refine Welcomes.solve ?_ b sub M
  intro v
  have incl : region g D v ∩ tips g T ⊆ region g D v ∩ tips g D := by
    apply inter_subset_inter (Subset.refl _)
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_tips.mp hx
    exact mem_tips.mpr ⟨_,sub hi,xi⟩
  rcases all v with yes|⟨sm,A,B,C,z,eq⟩
  · exact yes.flex b sealArea incl
  exact b.flex4 sealArea z eq incl sm

omit [Fintype V] in
theorem Tait.sixRoom (G : Tait g s) (d0 : Matching g D)
    (cl : Seal g (univ \ D) J) (small : (J ∩ tips g D).card ≤ 6) :
    Suits g D (markedTwo s D) J := by
  have z := G.pack D
  have b : Board g D := ⟨⟨_,G⟩,d0⟩
  by_cases all : Whole g D J
  · exact .inl all
  have pos : 0 < (foot g s D 2 J).card := by
    by_contra! h
    apply all
    refine ⟨_,_,_,z.rot.rot,?_⟩
    rw [G.footLack (by decide : 2 < 3)]
    exact card_eq_zero.mp (by omega)
  have m := G.markDuo D J
  refine .inr ⟨?_,_,_,_,z,m⟩
  have total := G.amount d0 J
  have even := b.twoCount z (z.sealEdge cl)
  have cnt := b.duoSum z J
  rw [m] at even
  rw [m,G.footLack (by decide : 0 < 3),G.footLack (by decide : 1 < 3)] at cnt
  omega

theorem Tait.sixPerRegion (G : Tait g s) (M : Missing g L a D)
    (small : ∀ v, (region g D v ∩ tips g D).card ≤ 6) : Sol g L :=
  (show Board g D from ⟨⟨_,G⟩,M.apart⟩).adaptive
    (T := markedTwo s D) (filter_subset ..) (fun v => G.sixRoom M.apart sealArea (small v)) M

theorem sixTerminals (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < 3)
    (full : ∀ v k, k < 3 → ∃ i, v ∈ g i ∧ s i = k)
    (sz : ∀ i, (L i).card = 3)
    (ind : ∀ i, a ∉ L i → ∀ j, a ∉ L j → ¬Adj g i j)
    (small : ∀ v, (region g (omitted L a) v ∩ tips g (omitted L a)).card ≤ 6) :
    ∃ c, Proper g c ∧ ∀ i, c i ∈ L i :=
  (show Tait g s from ⟨nl,ok,bd,full⟩).sixPerRegion (D := omitted L a) (a := a)
    ⟨sz,by simp [omitted],
      fun i hi j hj => ind i (mem_filter.mp hi).2 j (mem_filter.mp hj).2⟩ small

#print axioms Board.adaptive
#print axioms Tait.sixRoom
#print axioms Tait.sixPerRegion
#print axioms sixTerminals

end
end LECC.OmitRows
