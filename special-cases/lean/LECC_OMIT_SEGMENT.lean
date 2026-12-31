import LECC_OMIT_PIN

/-! # Choose a segment before the first row switch -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

structure Full (g : E → Sym2 V) (A B C : Finset E) : Prop where
  a : Matching g A
  b : Matching g B
  c : Matching g C
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  all : ∀ i, i ∈ A ∪ B ∪ C

theorem Full.drop (m : Full g A B C) (D : Finset E) :
    Rows g D (A \ D) (B \ D) (C \ D) := by
  refine ⟨m.a.sub sdiff_subset,m.b.sub sdiff_subset,m.c.sub sdiff_subset,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with z | z
    · rcases mem_union.mp z with t | t <;> exact (mem_sdiff.mp t).2
    exact (mem_sdiff.mp z).2
  intro i ni
  simpa only [mem_union,mem_sdiff,ni,not_false_eq_true,and_true] using m.all i

theorem Full.swap (m : Full g A B C) : Full g B A C :=
  ⟨m.b,m.a,m.c,m.ab.symm,m.bc,m.ac,by rw [union_comm B A]; exact m.all⟩

theorem Full.rotate (m : Full g A B C) : Full g B C A :=
  ⟨m.b,m.c,m.a,m.bc,m.ab.symm,m.ac.symm,by rw [union_comm _ A,← union_assoc]; exact m.all⟩

theorem Matching.empty (m : Matching g A) (ia : i ∈ A) (sub : B ⊆ A) : nb g B i = ∅ :=
  noContact (fun _ hj => m _ ia _ (sub hj))

theorem Full.blank [Fintype E] (m : Full g A B C) (M : Missing g L a D)
    (none : Disjoint D A) : Sol g L := by
  apply (m.drop D).easy M
  intro i hi
  have other := m.all i
  rw [union_assoc,mem_union] at other
  rw [nbUnion]
  rcases mem_union.mp (other.resolve_left (disjoint_left.mp none hi)) with ib | ic
  · rw [m.b.empty ib sdiff_subset,empty_union]
    exact (m.c.sub sdiff_subset).neighbours _
  rw [m.c.empty ic sdiff_subset,union_empty]
  exact (m.b.sub sdiff_subset).neighbours _

structure Segment (g : E → Sym2 V) (D A B P : Finset E) (e : E) : Prop
    extends Part g ((A \ D) ∪ (B \ D)) P where
  start : ∀ j ∈ B \ D, Adj g e j → ∃ i ∈ P, Adj g e i
  used : ∀ j ∈ P, ∃ i ∈ P, Adj g e i

theorem takeSegment (g : E → Sym2 V) (D A B : Finset E) (e : E) :
    ∃ P, Segment g D A B P e := by
  by_cases h : ∃ j ∈ B \ D, Adj g e j
  · obtain ⟨j,hj,ej⟩ := h
    obtain ⟨P,jp,q⟩ := partAt (g := g) (mem_union_right (A \ D) hj)
    exact ⟨P,q,fun _ _ _ => ⟨j,jp,ej⟩,fun _ _ => ⟨j,jp,ej⟩⟩
  exact ⟨∅,⟨empty_subset _,by simp [Closed],fun _ _ _ _ => empty_subset _⟩,
    fun j hj ej => False.elim (h ⟨j,hj,ej⟩),by simp⟩

theorem Segment.outside (s : Segment g D A B P e) (hi : i ∈ P) : i ∉ D := by
  rcases mem_union.mp (s.sub hi) with t | t <;> exact (mem_sdiff.mp t).2

theorem Segment.home (s : Segment g D A B P e) : P ⊆ A ∪ B :=
  s.sub.trans (union_subset_union sdiff_subset sdiff_subset)

theorem Segment.eSide (s : Segment g D A B P e) (m : Full g A B C)
    (ea : e ∈ A) (z : i ∈ change (B \ D) (A \ D) P) (ei : Adj g e i) :
    i ∈ B \ D ∧ i ∉ P ∧ ∃ j ∈ P, j ∈ B ∧ Adj g e j := by
  have ip : i ∉ P := fun t => m.a e ea i
    (mem_sdiff.mp ((changeIn t).mp z)).1 ei
  have ib := (changeOut ip).mp z
  obtain ⟨j,jp,ej⟩ := s.start _ ib ei
  exact ⟨ib,ip,j,jp,(mem_union.mp (s.home jp)).resolve_left (fun ja => m.a _ ea _ ja ej),ej⟩

theorem Segment.fSide (_s : Segment g D A B P e) (m : Full g A B C)
    (fb : f ∈ B) (z : i ∈ change (B \ D) (A \ D) P) (fi : Adj g f i) :
    i ∈ A \ D ∧ i ∈ P := by
  have ip : i ∈ P := by_contra fun n => m.b f fb i
    (mem_sdiff.mp ((changeOut n).mp z)).1 fi
  exact ⟨(changeIn ip).mp z,ip⟩

theorem Segment.rim (s : Segment g D A B P e) (m : Full g A B C)
    (ea : e ∈ A) (fb : f ∈ B) (ed : e ∈ D) (fd : f ∈ D) :
    (nb g P e).card + (nb g P f).card ≤ 2 := by
  have ne : e ≠ f := fun t => disjoint_left.mp m.ab ea (t.symm ▸ fb)
  have dis : Disjoint P ({e,f} : Finset E) := by
    apply disjoint_left.mpr
    intro x hx t
    rw [mem_insert,mem_singleton] at t
    rcases t with rfl | rfl
    · exact s.outside hx ed
    exact s.outside hx fd
  have sub : P ∪ {e,f} ⊆ A ∪ B := union_subset s.home
    (insert_subset (mem_union_left _ ea) (singleton_subset_iff.mpr (mem_union_right _ fb)))
  have t := s.linked.tree.out dis (fun i hi =>
    (card_le_card (nbSub sub)).trans (m.a.pair m.b _ (s.home hi)))
  rwa [sum_insert (by simpa using ne : e ∉ ({f} : Finset E)),sum_singleton] at t

#print axioms Full.blank
#print axioms takeSegment
#print axioms Segment.rim

end
end LECC.OmitRows
