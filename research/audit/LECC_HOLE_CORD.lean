import LECC_HOLE_TWINS

/-! # Two free ends of an alternating line of incidences -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}


/-- S includes both end edges. Only the right constraints on S minus
the two end edges are imposed inside the line. -/
inductive Cord (l : E → U) (r : E → V) : Finset E → E → E → Prop
  | one {i j : E} (ne : i ≠ j) (eq : l i = l j) : Cord l r {i,j} i j
  | more {i k n j : E} {S : Finset E} (ne : i ≠ k) (eq : l i = l k)
      (kn : k ≠ n) (er : r k = r n)
      (al : Apart l {i,k} S) (ar : Apart r {k,n} (S \ {n,j}))
      (tail : Cord l r S n j) : Cord l r ({i,k} ∪ S) i j

namespace Cord

theorem ends (p : Cord l r S i j) : i ∈ S ∧ j ∈ S ∧ i ≠ j := by
  induction p with
  | one ne eq => exact ⟨by simp,by simp,ne⟩
  | @more i k n j S ne eq kn er al ar tail ih =>
    exact ⟨by simp,mem_union_right _ ih.2.1,
      fun ij => al (i := i) (by simp) ih.2.1 (congrArg l ij)⟩

theorem left (p : Cord l r S i j) : Twins l S := by
  induction p with
  | one ne eq => exact twinPair ne eq
  | more ne eq kn er al ar tail ih => exact (twinPair ne eq).glue ih al

theorem middle (p : Cord l r S n j) (ne : i ≠ k) (al : Apart l {i,k} S) :
    ({i,k} ∪ S) \ {i,j} = {k,n} ∪ (S \ {n,j}) := by
  have ⟨ns,js,nj⟩ := p.ends
  have ni : i ∉ S := (disjoint_left.mp al.dj) (by simp)
  have nk : k ∉ S := (disjoint_left.mp al.dj) (by simp)
  ext e
  simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
  grind

theorem right (p : Cord l r S i j) : Twins r (S \ {i,j}) := by
  induction p with
  | one ne eq => simp [Twins]
  | more ne eq kn er al ar tail ih =>
    rw [tail.middle ne al]
    exact (twinPair kn er).glue ih ar

/-- A property stable under passage across a left pair and each
internal right pair holds throughout the line. -/
theorem spread (p : Cord l r S i j) (Q : E → Prop) (start : Q i)
    (a : ∀ ⦃m n⦄, m ∈ S → n ∈ S → l m = l n → Q m → Q n)
    (b : ∀ ⦃m n⦄, m ∈ S \ {i,j} → n ∈ S \ {i,j} → r m = r n → Q m → Q n) :
    ∀ e ∈ S, Q e := by
  induction p with
  | @one i j ne eq =>
    intro e he
    exact a (by simp) he (by
      rcases mem_insert.mp he with h|h
      · rw [h]
      rw [mem_singleton.mp h,eq]) start
  | @more i k n j S ne eq kn er al ar tail ih =>
    have step := a (m := i) (n := k) (by simp) (by simp) eq start
    rw [tail.middle ne al] at b
    have later := b (m := k) (n := n) (by simp) (by simp) er step
    intro e he
    rcases mem_union.mp he with u|u
    · rcases mem_insert.mp u with h|h
      · exact h.symm ▸ start
      exact (mem_singleton.mp h).symm ▸ step
    exact ih later (fun _ _ m v => a (mem_union_right _ m) (mem_union_right _ v))
      (fun _ _ m v => b (mem_union_right _ m) (mem_union_right _ v)) e u

theorem fromLast (p : Cord l r S i j) (Q : E → Prop) (last : Q j)
    (a : ∀ ⦃m n⦄, m ∈ S → n ∈ S → l m = l n → Q m → Q n)
    (b : ∀ ⦃m n⦄, m ∈ S \ {i,j} → n ∈ S \ {i,j} → r m = r n → Q m → Q n) :
    ∀ e ∈ S, Q e := by
  have s : Q i := by
    by_contra hi
    exact p.spread (fun e => ¬Q e) hi (fun _ _ u v eq no yes => no (a v u eq.symm yes))
      (fun _ _ u v eq no yes => no (b v u eq.symm yes)) j p.ends.2.1 last
  exact p.spread Q s a b

end Cord

#print axioms Cord.right
#print axioms Cord.spread

end
end LECC.Splice

