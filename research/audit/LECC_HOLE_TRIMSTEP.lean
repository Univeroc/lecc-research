import LECC_HOLE_TRIM

/-! # Transferring a missing right incidence through a single star -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}


theorem pileAdd (l : E → U) (u : U) (nt : i ∉ T) :
    (pile l (insert i T) u).card = (pile l T u).card + (if l i = u then 1 else 0) := by
  by_cases eq : l i = u
  · have he : pile l (insert i T) u = insert i (pile l T u) := by
      ext e
      simp only [atPile,mem_insert]
      grind
    rw [he,card_insert_of_notMem (by simp [atPile,nt]),ite_eq_left eq]
  have he : pile l (insert i T) u = pile l T u := by
    ext e
    simp only [atPile,mem_insert]
    grind
  rw [he,ite_eq_right eq,Nat.add_zero]

theorem pileExchange (l : E → U) (u : U) (ti : i ∈ T) (nj : j ∉ T) :
    (pile l (insert j (T.erase i)) u).card + (if l i = u then 1 else 0) =
      (pile l T u).card + (if l j = u then 1 else 0) := by
  have h := pileAdd l u (notMem_erase i T)
  rw [insert_erase ti] at h
  rw [pileAdd _ _ (show j ∉ T.erase i from fun h => nj (mem_erase.mp h).2),h]
  omega

theorem Trim.step (d : Trim l r G T X Y) (b : Board l r G P)
    (hi : i ∈ G) (ri : r i = X) (hj : j ∈ G) (nj : j ∉ T) (eq : l i = l j) :
    Trim l r G (insert j (T.erase i)) (r j) Y := by
  have ti := d.all b hi ri
  have jx : r j ≠ X := fun ex => nj (d.all b hj ex)
  have jy : r j ≠ Y := fun ey => nj (d.swap.all b hj ey)
  refine ⟨insert_subset_iff.mpr ⟨hj,(erase_subset ..).trans d.sub⟩,?_,?_,
    inImage r hj,d.last,jy⟩
  · intro u hu
    have ww := pileExchange l u ti nj
    rw [eq,d.left u hu] at ww
    omega
  intro v hv
  have ww := pileExchange r v ti nj
  rw [ri,d.right v hv] at ww
  by_cases vx : v = X
  · subst v
    simp [jx,d.ne,jx.symm] at ww ⊢
    omega
  by_cases vj : v = r j
  · subst v
    simp [jx,jy,jx.symm] at ww ⊢
    omega
  simp [vx,Ne.symm vx,vj,Ne.symm vj] at ww ⊢
  exact ww

theorem Diagram.missA (z : Diagram l r T P D F p q s) (t : ℕ) : Miss P D t := by
  by_contra no
  have a (i) (hi : i ∈ D) : t ∈ P i := by_contra fun nt => no ⟨i,hi,nt⟩
  have one := a _ z.abc.first
  have two := a _ z.abc.second
  have three := a _ z.abc.third
  simp only [z.left,z.first,z.first',mem_insert,mem_singleton] at one two three
  have ⟨_,_,_⟩ := z.sep
  grind

theorem Diagram.missB (z : Diagram l r T P D F p q s) (t : ℕ) : Miss P F t := by
  obtain ⟨i,hi,nt⟩ := z.missA t
  obtain ⟨j,hj,eq⟩ := z.copyB hi
  exact ⟨j,hj,by rwa [eq]⟩

#print axioms Trim.step

end
end LECC.Splice

