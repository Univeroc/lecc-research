import LECC_HOLE_LINKTRI

/-! # Pairs of actual edges at one end of a bipartite graph -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}


def pile (l : E → U) (T : Finset E) (u : U) := T.filter fun i => l i = u

theorem atPile {u : U} : i ∈ pile l T u ↔ i ∈ T ∧ l i = u := mem_filter

theorem pileSub (l : E → U) (u : U) (s : S ⊆ T) : pile l S u ⊆ pile l T u :=
  filter_subset_filter _ s

def Twins (l : E → U) (T : Finset E) :=
  ∀ ⦃i⦄, i ∈ T → (pile l T (l i)).card = 2

def Apart (l : E → U) (S T : Finset E) :=
  ∀ ⦃i j⦄, i ∈ S → j ∈ T → l i ≠ l j

theorem Apart.symm (h : Apart l S T) : Apart l T S := fun _ _ hi hj => (h hj hi).symm

theorem Apart.sub (h : Apart l S T) (d : D ⊆ S) (g : G ⊆ T) : Apart l D G :=
  fun _ _ hi hj => h (d hi) (g hj)

theorem Apart.dj (h : Apart l S T) : Disjoint S T :=
  disjoint_left.mpr fun _ hi hj => h hi hj rfl

theorem twinPair (ne : i ≠ j) (eq : l i = l j) : Twins l {i,j} := by
  intro e he
  have le : l e = l j := by
    rcases mem_insert.mp he with h|h
    · rw [h,eq]
    rw [mem_singleton.mp h]
  have sub : ({i,j} : Finset E) ⊆ pile l {i,j} (l e) :=
    insert_subset_iff.mpr ⟨by simp [atPile,le,eq],singleton_subset_iff.mpr (by simp [atPile,le])⟩
  rw [← eq_of_subset_of_card_le sub (card_le_card (filter_subset _ _)),card_pair ne]

theorem Twins.mate (h : Twins l T) (hi : i ∈ T) : ∃ j ∈ T, j ≠ i ∧ l i = l j := by
  obtain ⟨j,hj,ij⟩ := exists_mem_ne (show 1 < (pile l T (l i)).card by rw [h hi]; decide) i
  exact ⟨j,(atPile.mp hj).1,ij,(atPile.mp hj).2.symm⟩

theorem Twins.contains (h : Twins l T) (s : S ⊆ T) (a : Twins l S)
    (hi : i ∈ S) (hj : j ∈ T) (eq : l i = l j) : j ∈ S := by
  have same := eq_of_subset_of_card_le (pileSub l (l i) s) (by rw [a hi,h (s hi)])
  exact (atPile.mp (same.symm ▸ (atPile.mpr ⟨hj,eq.symm⟩ : j ∈ pile l T (l i)) :
    j ∈ pile l S (l i))).1

theorem Twins.off (h : Twins l T) (s : S ⊆ T) (a : Twins l S) :
    Apart l S (T \ S) :=
  fun _ _ hi hj eq => (mem_sdiff.mp hj).2 (h.contains s a hi (mem_sdiff.mp hj).1 eq)

theorem Twins.rest (h : Twins l T) (s : S ⊆ T) (a : Twins l S) : Twins l (T \ S) := by
  intro i hi
  have t := mem_sdiff.mp hi
  have same : pile l (T \ S) (l i) = pile l T (l i) := by
    apply Subset.antisymm (pileSub _ _ sdiff_subset)
    intro e he
    obtain ⟨te,eq⟩ := atPile.mp he
    exact atPile.mpr ⟨mem_sdiff.mpr ⟨te,fun se => h.off s a se hi eq⟩,eq⟩
  rw [same,h t.1]

theorem Twins.glue (h : Twins l T) (a : Twins l S) (d : Apart l T S) :
    Twins l (T ∪ S) := by
  intro i hi
  rcases mem_union.mp hi with ti|si
  · have same : pile l (T ∪ S) (l i) = pile l T (l i) := by
      apply Subset.antisymm _ (pileSub _ _ subset_union_left)
      intro e he
      obtain ⟨te,eq⟩ := atPile.mp he
      exact atPile.mpr ⟨(mem_union.mp te).resolve_right (fun se => d ti se eq.symm),eq⟩
    rw [same,h ti]
  have same : pile l (T ∪ S) (l i) = pile l S (l i) := by
    apply Subset.antisymm _ (pileSub _ _ subset_union_right)
    intro e he
    obtain ⟨te,eq⟩ := atPile.mp he
    exact atPile.mpr ⟨(mem_union.mp te).resolve_left (fun te => d te si eq),eq⟩
  rw [same,a si]

theorem twoSub (hi : i ∈ S) (hj : j ∈ S) : ({i,j} : Finset E) ⊆ S :=
  insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩

theorem Twins.unique (h : Twins l T) (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j)
    (eq : l i = l j) (hk : k ∈ T) (ek : l i = l k) : k = i ∨ k = j := by
  have kk := h.contains (twoSub hi hj) (twinPair ne eq) (i := i) (by simp) hk ek
  simpa using kk

#print axioms Twins.rest
#print axioms Twins.unique

end
end LECC.Splice

