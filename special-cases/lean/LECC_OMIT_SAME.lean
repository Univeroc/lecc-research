import LECC_OMIT_SWITCH

/-! # Two distinguished positions on a single residual path -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

structure Pin (g : E → Sym2 V) (A B C : Finset E) (e r x y : E) : Prop
    extends Gate g (B ∪ C) e r x y where
  remote : r ∈ C
  one : x ∈ B
  other : y ∈ C
  few : (nb g A e).card ≤ 1

theorem nbUnion (g : E → Sym2 V) (A B : Finset E) (i : E) :
    nb g (A ∪ B) i = nb g A i ∪ nb g B i := by
  ext j
  simp only [mem_nb,mem_union,or_and_right]

theorem noContact (none : ∀ j ∈ C, ¬Adj g e j) : nb g C e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  exact none j (mem_nb.mp hj).1 (mem_nb.mp hj).2

theorem Pin.after (pin : Pin g A B C e r x y) (sep : Disjoint B C)
    (cl : Closed g (B ∪ C) P) (rp : r ∈ P) :
    (nb g (change C B P ∪ A) e).card ≤ 2 := by
  have hold : nb g (change C B P) e ⊆
      ({if x ∈ P then x else y} : Finset E) := by
    intro z hz
    obtain ⟨t,ez⟩ := mem_nb.mp hz
    have zh : z ∈ B ∪ C := by rw [union_comm]; exact changeSub t
    have cases := pin.cover (mem_nb.mpr ⟨zh,ez⟩)
    simp only [mem_insert,mem_singleton] at cases
    apply mem_singleton.mpr
    rcases cases with eq | eq | eq
    · subst z
      exact False.elim (disjoint_left.mp sep ((changeIn rp).mp t) pin.remote)
    · subst z
      have xp : x ∈ P := by_contra fun np =>
        disjoint_left.mp sep pin.one ((changeOut np).mp t)
      exact (ite_eq_left xp).symm
    subst z
    have np : x ∉ P := fun xp => disjoint_left.mp sep
      ((changeIn (cl x xp y pin.right pin.link)).mp t) pin.other
    exact (ite_eq_right np).symm
  rw [nbUnion]
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_le_card hold).trans (card_singleton _).le) pin.few)

structure Narrow (g : E → Sym2 V) (D A B C X : Finset E) : Prop
    extends Rows g D A B C where
  sep : Disjoint B C
  small : X.card ≤ 2
  away : ∀ e ∈ D, e ∉ X → ∀ i ∈ C, ¬Adj g e i

theorem Narrow.locate (N : Narrow g D A B C X) :
    hard g D (B ∪ C) ⊆ X := by
  intro e he
  obtain ⟨ed,large⟩ := mem_filter.mp he
  by_contra out
  rw [nbUnion,noContact (N.away e ed out),union_empty] at large
  exact large.not_ge (N.second.neighbours e)

theorem Narrow.together [Fintype E] (N : Narrow g D A B C X) (M : Missing g L a D)
    (he : e ∈ hard g D (B ∪ C)) (hf : f ∈ hard g D (B ∪ C)) (ne : e ≠ f)
    (pe : Pin g A B C e r i j) (pf : Pin g A B C f q x y)
    (part : Part g (B ∪ C) P) (rp : r ∈ P) (qp : q ∈ P) : Sol g L := by
  have ed := (mem_filter.mp he).1
  have fd := (mem_filter.mp hf).1
  have full : ({e,f} : Finset E) = X :=
    eq_of_subset_of_card_le (insert_subset (N.locate he)
      (singleton_subset_iff.mpr (N.locate hf))) (by rw [card_pair ne]; exact N.small)
  apply (N.toRows.rotate.turn part.closed).easy M
  intro z zd
  by_cases mark : z ∈ X
  · rw [← full,mem_insert,mem_singleton] at mark
    rcases mark with rfl | rfl
    · exact pe.after N.sep part.closed rp
    exact pf.after N.sep part.closed qp
  have no : ∀ l ∈ change C B P, ¬ Adj g z l := by
    intro l hl zl
    rcases mem_union.mp hl with keep | swap
    · exact N.away z zd mark _ (mem_sdiff.mp keep).1 zl
    obtain ⟨lb,lp⟩ := mem_inter.mp swap
    have nc : z ∉ C := fun t => N.allowed _ (mem_union_right _ t) zd
    have iso := N.second.contact lb zl (N.away z zd mark) nc
    rcases Slots part N.second N.third rfl M.apart ed fd ne pe.low pf.low rp qp lp iso
      with eq | eq
    · exact disjoint_left.mp N.sep lb (eq.symm ▸ pe.remote)
    exact disjoint_left.mp N.sep lb (eq.symm ▸ pf.remote)
  rw [nbUnion,noContact no,empty_union]
  exact N.first.neighbours z

theorem Narrow.resolve [Fintype E] (N : Narrow g D A B C X) (M : Missing g L a D)
    (pin : ∀ e ∈ hard g D (B ∪ C), ∃ r x y, Pin g A B C e r x y) : Sol g L := by
  let U := hard g D (B ∪ C)
  have ex (e) : ∃ r x y, e ∈ U → Pin g A B C e r x y := by
    by_cases he : e ∈ U
    · obtain ⟨r,x,y,t⟩ := pin _ he
      exact ⟨r,x,y,fun _ => t⟩
    exact ⟨e,e,e,fun h => False.elim (he h)⟩
  choose u v w data using ex
  by_cases sep : Separate g (B ∪ C) U u
  · exact N.toRows.start M (ρ := u) (ξ := v) (η := w)
      (fun e he => (data _ he).toGate) sep
  unfold Separate at sep
  push Not at sep
  obtain ⟨P,part,e,he,ep,f,hf,fp,ne⟩ := sep
  exact N.together M he hf ne (data _ he) (data _ hf) part ep fp

#print axioms Pin.after
#print axioms Narrow.together
#print axioms Narrow.resolve

end
end LECC.OmitRows
