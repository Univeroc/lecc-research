import LECC_OMIT_PART

/-! # Budgets on a connected set and an ordering from a specified end -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

theorem nbSub (sub : X ⊆ Y) : nb g X i ⊆ nb g Y i := by
  intro j hj
  exact mem_nb.mpr ⟨sub (mem_nb.mp hj).1,(mem_nb.mp hj).2⟩

theorem countNbr (g : E → Sym2 V) (P : Finset E) (i : E) :
    (nb g P i).card = ∑ j ∈ P, if Adj g i j then (1 : ℕ) else 0 := by
  rw [← sum_filter]
  simp [nb]

theorem reverseSum (g : E → Sym2 V) (P Q : Finset E) :
    ∑ j ∈ Q, (nb g P j).card = ∑ i ∈ P, (nb g Q i).card := by
  simp only [countNbr]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show Adj g j i = Adj g i j from propext ⟨rev,rev⟩]

theorem TreeBound.out (tree : TreeBound g P) (sep : Disjoint P Q)
    (bd : ∀ i ∈ P, (nb g (P ∪ Q) i).card ≤ 2) :
    ∑ j ∈ Q, (nb g P j).card ≤ 2 := by
  rw [reverseSum]
  apply tree.cost
  intro i hi
  have d : Disjoint (nb g P i) (nb g Q i) :=
    sep.mono (filter_subset ..) (filter_subset ..)
  rw [← card_union_of_disjoint d]
  exact (card_le_card (union_subset (nbSub subset_union_left)
    (nbSub subset_union_right))).trans (bd i hi)

theorem TreeBound.leaves (tree : TreeBound g P)
    (bd : ∀ i ∈ P, (nb g P i).card ≤ 2) :
    (P.filter fun i => (nb g P i).card ≤ 1).card ≤ 2 := by
  let h (i) := if (nb g P i).card ≤ 1 then (1 : ℕ) else 0
  have cost := tree.cost h (by
    intro i hi
    have := bd i hi
    unfold h
    split <;> omega)
  unfold h at cost
  rw [← sum_filter] at cost
  simpa using cost

theorem TreeBound.next (tree : TreeBound g P) (sub : P ⊆ H)
    (start : r ∈ P) (leaf : (nb g H r).card ≤ 1)
    (bd : ∀ i ∈ H, (nb g H i).card ≤ 2) (jh : j ∈ H) (jp : j ∉ P) :
    (nb g P j).card ≤ 1 := by
  have count := tree.cost (fun i => (if r = i then 1 else 0) +
      (if Adj g j i then 1 else 0)) (by
    intro i hi
    have bound : (nb g P i).card + (if Adj g j i then 1 else 0) ≤ (nb g H i).card := by
      split
      next ji =>
        exact card_lt_card ⟨nbSub sub,fun back =>
          jp (mem_nb.mp (back (mem_nb.mpr ⟨jh,rev ji⟩))).1⟩
      exact (Nat.add_zero _).le.trans (card_le_card (nbSub sub))
    split
    next eq => subst i; omega
    have := bd _ (sub hi)
    omega)
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left start,← countNbr] at count
  omega

structure Order (g : E → Sym2 V) (P : Finset E) (h : E → ℕ) : Prop where
  diff : ∀ i ∈ P, ∀ j ∈ P, Adj g i j → h i ≠ h j
  one : ∀ i ∈ P, ((nb g P i).filter fun j => h j < h i).card ≤ 1

theorem Order.add (old : Order g P h) (n : j ∉ P) (little : (nb g P j).card ≤ 1) :
    ∃ d, Order g (insert j P) d ∧ ∀ x ∈ P, d x = h x := by
  let d (x) := if x = j then (P.sup h) + 1 else h x
  have keep (x) (hx : x ∈ P) : d x = h x := by
    have n0 : x ≠ j := fun eq => n (eq ▸ hx)
    simp [d,n0]
  have above (x) (hx : x ∈ P) : d x < d j := by
    rw [keep _ hx]
    simpa [d] using Nat.lt_succ_of_le (le_sup (f := h) hx)
  refine ⟨d,⟨?_,?_⟩,keep⟩
  · intro x hx y hy xy
    rcases mem_insert.mp hx with rfl | xp
    · exact (above _ ((mem_insert.mp hy).resolve_left xy.1.symm)).ne.symm
    rcases mem_insert.mp hy with rfl | yp
    · exact (above _ xp).ne
    rw [keep _ xp,keep _ yp]
    exact old.diff x xp y yp xy
  intro i hi
  rcases mem_insert.mp hi with rfl | ip
  · refine (card_le_card ?_).trans little
    intro x hx
    obtain ⟨t,_⟩ := mem_filter.mp hx
    obtain ⟨u,ix⟩ := mem_nb.mp t
    exact mem_nb.mpr ⟨(mem_insert.mp u).resolve_left ix.1.symm,ix⟩
  refine (card_le_card ?_).trans (old.one _ ip)
  intro x hx
  obtain ⟨z,l⟩ := mem_filter.mp hx
  obtain ⟨u,ix⟩ := mem_nb.mp z
  have xp := (mem_insert.mp u).resolve_left (fun eq => (above _ ip).not_ge (eq ▸ l.le))
  rw [keep _ xp,keep _ ip] at l
  exact mem_filter.mpr ⟨mem_nb.mpr ⟨xp,ix⟩,l⟩

theorem Part.order (part : Part g H P) (start : r ∈ P) (leaf : (nb g H r).card ≤ 1)
    (bd : ∀ i ∈ H, (nb g H i).card ≤ 2) :
    ∃ h, Order g P h ∧ h r = 0 := by
  let F := P.powerset.filter fun X => r ∈ X ∧ TreeBound g X ∧ ∃ h, Order g X h ∧ h r = 0
  have base : {r} ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr start),
      mem_singleton_self _,by simp [TreeBound],fun _ => 0,⟨?_,?_⟩,rfl⟩
    · simp [Adj]
    simp
  obtain ⟨X,hx,m⟩ := exists_max_image F Finset.card ⟨_,base⟩
  obtain ⟨xp,rx,tree,h,old,h0⟩ := mem_filter.mp hx
  rw [mem_powerset] at xp
  have cl : Closed g P X := by
    intro i hi j hj ij
    by_contra n
    have one := tree.next (xp.trans part.sub) rx leaf bd (part.sub hj) n
    obtain ⟨d,ord,keep⟩ := old.add n one
    have ins : insert j X ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj xp),
      mem_insert_of_mem rx,tree.add hi n ij,d,ord,(keep _ rx).trans h0⟩
    have le := m _ ins
    rw [card_insert_of_notMem n] at le
    omega
  rw [← Subset.antisymm xp (part.linked _ xp ⟨r,rx⟩ cl)]
  exact ⟨h,old,h0⟩

#print axioms TreeBound.out
#print axioms TreeBound.leaves
#print axioms Part.order

end
end LECC.OmitRows
