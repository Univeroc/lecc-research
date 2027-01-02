import LECC_U3_DIFF_PAD
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L D : Lists n}
    {b : Row n} {i : Col n} {M N H : Finset (Row n)} {y : Row n → Word n}
    {E : Col n → Finset ℕ}

variable {z : Row n → Word n}

def enlarge (N : Finset (Row n)) (y z : Row n → Word n) (b : Row n) :=
  if b ∈ N then y b else z b

theorem added_size (sub : M ⊆ N) : (Nᶜ ∪ M).card = n - N.card + M.card := by
  have dis : Disjoint Nᶜ M :=
    disjoint_left.mpr fun _ a b => mem_compl.mp a (sub b)
  rw [card_union_of_disjoint dis,card_compl,Fintype.card_fin]

theorem Pad.order (w : Pad L D N z x) (m : Marks L N M y) :
    Sequential univ (Nᶜ ∪ M) (enlarge N y z) := by
  intro t le
  rw [added_size m.sub] at le
  have aux (b) (out : b ∈ Nᶜ) (pos : 0 < t) : Peaks (enlarge N y z) b (n - (univ : Finset (Row n)).card + t) := by
    intro a
    apply le_trans _ (show 1 ≤ n - (univ : Finset (Row n)).card + t by omega)
    apply card_le_one.mpr
    intro i mi j mj
    have eq := (mem_filter.mp mi).2.trans (mem_filter.mp mj).2.symm
    unfold enlarge at eq
    rw [ite_eq_right (mem_compl.mp out)] at eq
    exact (w.aux b (mem_compl.mp out)).1 eq
  by_cases small : t ≤ n-N.card
  · obtain ⟨H,sub,cnt⟩ := exists_subset_card_eq (show t ≤ Nᶜ.card by
      rw [card_compl,Fintype.card_fin]; exact small)
    refine ⟨H,sub.trans subset_union_left,cnt,fun b mb => aux _ (sub mb) ?_⟩
    rw [← cnt]
    exact card_pos.mpr ⟨_,mb⟩
  obtain ⟨H,sub,cnt,pk⟩ := m.order (t - (n-N.card)) (by omega)
  refine ⟨Nᶜ ∪ H,union_subset_union Subset.rfl sub,?_,?_⟩
  · rw [added_size (sub.trans m.sub)]; omega
  intro b mb
  rcases mem_union.mp mb with out|inside
  · exact aux b out (by omega)
  intro a
  unfold enlarge
  rw [ite_eq_left (m.sub (sub inside))]
  exact (pk b inside a).trans (by omega)

theorem Pad.mark (w : Pad L D N z x) (m : Marks L N M y) :
    Marks D univ (Nᶜ ∪ M) (enlarge N y z) := by
  have orig (b) (mb : b ∈ N) : base D b = base L b := by
    ext a
    simp only [mem_base,w.keep b mb]
  have gap_eq (b) (mb : b ∈ N) : gap D b = gap L b := by rw [gap,gap,orig _ mb]
  refine ⟨subset_univ _,?_,?_,w.order m,?_⟩
  · intro b mb
    rcases mem_union.mp mb with out|inside
    · rw [← avail_size w.size b 0,((w.aux b (mem_compl.mp out)).2 0).1,card_singleton]
    rw [gap_eq b (m.sub inside),m.single _ inside]
  · intro b _ one i
    unfold enlarge
    by_cases mb : b ∈ N
    · rw [ite_eq_left mb,avail,w.keep b mb,orig b mb]
      exact m.list b mb ((gap_eq b mb).symm.trans one) i
    rw [ite_eq_right mb]
    exact ((w.aux _ mb).2 i).1
  intro b _ one out
  have mb : b ∈ N := by
    by_contra no
    exact out (mem_union.mpr (.inl (mem_compl.mpr no)))
  have le := m.stop b mb ((gap_eq b mb).symm.trans one) (fun hit =>
    out (mem_union.mpr (.inr hit)))
  unfold enlarge
  rw [ite_eq_left mb,added_size m.sub,card_univ,Fintype.card_fin]
  have := card_le_univ N
  rw [Fintype.card_fin] at this
  omega

theorem Pad.same (w : Pad L D N z x) (m : Marks L N M y) :
    Rectangle.names (flags (Nᶜ ∪ M) (enlarge N y z)) x =
    Rectangle.names (flags M y) x := by
  have hit (i) : x i ∈ flags (Nᶜ ∪ M) (enlarge N y z) i ↔ x i ∈ flags M y i := by
    constructor
    · intro h
      obtain ⟨b,mb,e⟩ := mem_image.mp h
      change enlarge N y z b i = x i at e
      unfold enlarge at e
      rcases mem_union.mp mb with out|inside
      · rw [ite_eq_right (mem_compl.mp out)] at e
        exact (((w.aux b (mem_compl.mp out)).2 i).2 e).elim
      rw [ite_eq_left (m.sub inside)] at e
      exact mem_image.mpr ⟨_,inside,e⟩
    intro h
    obtain ⟨b,mb,e⟩ := mem_image.mp h
    exact mem_image.mpr ⟨b,mem_union.mpr (.inr mb),by simp only [enlarge,m.sub mb,ite_true]; exact e⟩
  simp only [Rectangle.names,hit]

theorem localRule (hn : 2 ≤ n) (sz : Normalize.lengths L) (fixed : Fixed L N) :
    ∃ E m, Local L N E m := by
  obtain ⟨M,y,mark⟩ := select_marks sz N
  refine ⟨flags M y,M.card,fun _ => card_image_le,card_le_card mark.sub,?_⟩
  intro x big
  obtain ⟨D,z,w⟩ := padding hn sz fixed x
  have enough : n < (Rectangle.names (flags (Nᶜ ∪ M) (enlarge N y z)) x).card + (Nᶜ ∪ M).card := by
    rw [w.same mark,added_size mark.sub]
    omega
  obtain ⟨f,fit,prop⟩ := (w.mark mark).solve hn w.size w.fixed enough
  refine ⟨f,?_,?_,?_⟩
  · intro b mb i
    have ok := fit (b,i)
    unfold Residue at ok
    rw [w.keep _ mb] at ok
    exact ok
  · intro b _ i j eq
    exact (Prod.mk.inj (prop (b,i) (b,j) (.inl rfl) eq)).2
  intro i b _ r _ eq
  exact (Prod.mk.inj (prop (b,i) (r,i) (.inr rfl) eq)).1

#print axioms Pad.mark
#print axioms Pad.same
#print axioms localRule
end U3DiffPrivate.RowCore
end
