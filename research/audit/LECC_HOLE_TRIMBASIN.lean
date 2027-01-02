import LECC_HOLE_TRIMPURE
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A finite set closed under transfers of one type -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {R R' : V → Prop} {d : ℕ}
variable {B : Finset V} {A : Finset U}


structure Basin (l : E → U) (r : E → V) (G T : Finset E) (P : E → Finset ℕ)
    (X Y : V) (C : Finset ℕ) (B : Finset V) : Prop where
  sub : B ⊆ G.image r
  first : X ∈ B
  last : Y ∈ B
  pure : ∀ Z ∈ B, Z ≠ X → Z ≠ Y → Uniform r G P C Z
  next : ∀ ⦃i j⦄, i ∈ G → r i ∈ B → P i = C → j ∈ G → j ∉ T → l i = l j → r j ∈ B

theorem Diagram.basin (w : Case l r T P X Y p q s) (a : Trim l r G T X Y)
    (b : Board l r G P) (no : Denied l r G P) (bad : Bad l r T P X Y) :
    ∃ B, Basin l r G T P X Y {p,s} B := by
  let L := fun v => ∃ d, layer l r G T P X {p,s} d v
  let R := fun v => ∃ d, layer l r G T P Y {p,s} d v
  refine ⟨(G.image r).filter (fun v => L v ∨ R v),filter_subset ..,
    mem_filter.mpr ⟨a.first,.inl ⟨0,rfl⟩⟩,mem_filter.mpr ⟨a.last,.inr ⟨0,rfl⟩⟩,?_,?_⟩
  · intro v hv vx vy
    rcases (mem_filter.mp hv).2 with ⟨d,h⟩|⟨d,h⟩
    · exact w.pure a b no bad h vx
    exact (w.reverse bad.mesh).pure a.swap b no bad.symm h vy
  intro i j hi ri pi hj nj eq
  apply mem_filter.mpr
  refine ⟨inImage r hj,?_⟩
  rcases (mem_filter.mp ri).2 with ⟨d,h⟩|⟨d,h⟩
  · refine .inl ⟨d+1,?_⟩
    rw [layer]
    exact .inr ⟨i,hi,j,hj,pi,nj,eq,rfl,h⟩
  refine .inr ⟨d+1,?_⟩
  rw [layer]
  exact .inr ⟨i,hi,j,hj,pi,nj,eq,rfl,h⟩

theorem pileCount (l : E → U) (T : Finset E) (A : Finset U) (d : ℕ)
    (h : ∀ u ∈ A, (pile l T u).card = d) :
    (T.filter fun e => l e ∈ A).card = A.card * d := by
  rw [← sum_card_fiberwise_eq_card_filter T A l]
  exact sum_const_nat h

theorem Trim.missing (a : Trim l r G T X Y) (b : Board l r G P)
    (hi : i ∈ G) (ni : i ∉ T) (hj : j ∈ G) (nj : j ∉ T) (eq : r i = r j) : i = j := by
  have sub := pileSub r (r i) a.sub
  have small : (pile r G (r i) \ pile r T (r i)).card ≤ 1 := by
    have m := inImage r hi
    have h := card_sdiff_add_card_eq_card sub
    rw [b.right _ m,a.right _ m] at h
    split at h <;> omega
  apply card_le_one.mp small
  · exact mem_sdiff.mpr ⟨atPile.mpr ⟨hi,rfl⟩,fun h => ni (atPile.mp h).1⟩
  exact mem_sdiff.mpr ⟨atPile.mpr ⟨hj,eq.symm⟩,fun h => nj (atPile.mp h).1⟩

#print axioms Diagram.basin
#print axioms Trim.missing

end
end LECC.Splice

