import LECC_OMIT_SEGMENT

/-! # The first ordinary switch gives at most one second-row neighbour at either exception -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

theorem Segment.firstFew (s : Segment g D A B P e) (m : Full g A B C) (ea : e ∈ A) :
    (nb g (change (B \ D) (A \ D) P) e).card ≤ 1 := by
  by_cases has : (nb g (change (B \ D) (A \ D) P) e).Nonempty
  · obtain ⟨i,hi⟩ := has
    obtain ⟨z,ei⟩ := mem_nb.mp hi
    obtain ⟨_,_,j,jp,jb,ej⟩ := s.eSide m ea z ei
    have sub : nb g (change (B \ D) (A \ D) P) e ⊆ (nb g B e).erase j := by
      intro x hx
      obtain ⟨p,ex⟩ := mem_nb.mp hx
      obtain ⟨xb,xp,_⟩ := s.eSide m ea p ex
      exact mem_erase.mpr ⟨fun eq => xp (eq.symm ▸ jp),
        mem_nb.mpr ⟨(mem_sdiff.mp xb).1,ex⟩⟩
    have h := (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_nb.mpr ⟨jb,ej⟩))
    have := m.b.neighbours e
    omega
  rw [not_nonempty_iff_eq_empty.mp has,card_empty]
  omega

theorem Segment.secondFew (s : Segment g D A B P e) (m : Full g A B C)
    (ea : e ∈ A) (fb : f ∈ B) (ed : e ∈ D) (fd : f ∈ D) :
    (nb g (change (B \ D) (A \ D) P) f).card ≤ 1 := by
  have sub : nb g (change (B \ D) (A \ D) P) f ⊆ nb g P f := by
    intro i hi
    obtain ⟨z,fi⟩ := mem_nb.mp hi
    exact mem_nb.mpr ⟨(s.fSide m fb z fi).2,fi⟩
  refine (card_le_card sub).trans ?_
  by_cases has : P.Nonempty
  · obtain ⟨j,hj⟩ := has
    obtain ⟨x,xp,ex⟩ := s.used j hj
    have pos := card_pos.mpr (show (nb g P e).Nonempty from ⟨x,mem_nb.mpr ⟨xp,ex⟩⟩)
    have le := s.rim m ea fb ed fd
    omega
  simp [nb,not_nonempty_iff_eq_empty.mp has]

theorem Segment.firstReal (s : Segment g D A B P e) (m : Full g A B C) (ea : e ∈ A)
    (z : i ∈ change (B \ D) (A \ D) P) (ei : Adj g e i) : g i ≠ g e := by
  obtain ⟨ib,ip,j,jp,jb,_,v,ve,vj⟩ := s.eSide m ea z ei
  intro same
  have eq := m.b.ends (mem_sdiff.mp ib).1 jb (same.symm ▸ ve) vj
  exact ip (eq.symm ▸ jp)

theorem Segment.secondReal (s : Segment g D A B P e) (m : Full g A B C)
    (d : Matching g D) (ea : e ∈ A) (fb : f ∈ B) (ed : e ∈ D) (fd : f ∈ D)
    (z : i ∈ change (B \ D) (A \ D) P) (fi : Adj g f i) : g i ≠ g f := by
  obtain ⟨ia,ip⟩ := s.fSide m fb z fi
  intro same
  have isolated : Closed g P {i} := by
    intro x hx y hy xy
    rw [mem_singleton] at hx
    subst x
    have yb := (mem_union.mp (s.home hy)).resolve_left
      fun ya => m.a _ (mem_sdiff.mp ia).1 _ ya xy
    obtain ⟨_,v,vi,vy⟩ := xy
    exact False.elim (s.outside hy (m.b.ends fb yb (same ▸ vi) vy ▸ fd))
  obtain ⟨j,jp,ej⟩ := s.used i ip
  have ji := mem_singleton.mp (s.linked _ (singleton_subset_iff.mpr ip)
    (singleton_nonempty i) isolated jp)
  have ne : e ≠ f := fun eq => disjoint_left.mp m.ab ea (eq.symm ▸ fb)
  subst j
  obtain ⟨_,v,ve,vi⟩ := ej
  exact d e ed f fd ⟨ne,v,ve,same ▸ vi⟩

theorem Segment.spread (s : Segment g D A B P e) (m : Full g A B C)
    (d : Matching g D) (ea : e ∈ A) (fb : f ∈ B) (ed : e ∈ D) (fd : f ∈ D)
    (rest : ∀ i ∈ D, i ∉ ({e,f} : Finset E) → i ∈ C) :
    Spread g D (change (A \ D) (B \ D) P) (change (B \ D) (A \ D) P)
      (C \ D) {e,f} := by
  have sep : Disjoint (change (B \ D) (A \ D) P) (C \ D) := by
    refine disjoint_left.mpr ?_
    intro j hj cj
    rcases mem_union.mp (changeSub hj) with b | a
    · exact disjoint_left.mp m.bc (mem_sdiff.mp b).1 (mem_sdiff.mp cj).1
    exact disjoint_left.mp m.ac (mem_sdiff.mp a).1 (mem_sdiff.mp cj).1
  have out (i) (di : i ∈ D) (n : i ∉ ({e,f} : Finset E)) (j) (hj : j ∈ C \ D) :=
    m.c i (rest i di n) j (mem_sdiff.mp hj).1
  refine ⟨⟨(m.drop D).turn s.closed,sep,card_le_two,out⟩,
    changeDis (m.ab.mono sdiff_subset sdiff_subset),?_,?_,?_⟩
  · intro i hi
    rw [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact s.firstFew m ea
    exact s.secondFew m ea fb ed fd
  · rw [changePair]
    intro i hi
    have sub : (A \ D) ∪ (B \ D) ⊆ A ∪ B := union_subset_union sdiff_subset sdiff_subset
    refine (card_le_card (nbSub sub)).trans (m.a.pair m.b i ?_)
    rw [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_union_left _ ea
    exact mem_union_right _ fb
  intro j hj i hi ji
  rw [mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact s.firstReal m ea hi ji
  exact s.secondReal m d ea fb ed fd hi ji

#print axioms Segment.firstReal
#print axioms Segment.secondReal
#print axioms Segment.spread

end
end LECC.OmitRows
