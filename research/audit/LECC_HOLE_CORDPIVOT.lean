import LECC_HOLE_CORDCHANGE

/-! # One fixed path identifies the new common colour -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {x y t : ℕ}
variable {A B : Finset E} {u v s : ℕ}
variable {p q : ℕ}
variable {X Y Z : V} {D' : Finset ℕ}
variable {T' : Finset E} {p' q' s' : ℕ}


theorem Stuck.ne (a : Bad l r T P X Y) : X ≠ Y := by
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (pile r T X).card by rw [a.ca]; decide)
  exact fun eq => disjoint_left.mp a.dis hk (eq ▸ hk)

namespace Shift

variable (d : Shift r P T T' X Y Z {p,s})
  (a : Bad l r T P X Y) (b : Bad l r T' P Z Y)
  (o : Case l r T P X Y p q s) (w : Case l r T' P Z Y p' q' s')

include d a b in
theorem fixed (h : e ∈ o.S) : w.active e := by
  have n (e) (he : e ∈ o.S) : P e ≠ {p,s} := by rw [o.main e he]; exact o.sep.pq_ps
  apply o.line.line.fromLast w.active (d.start w o.def'.first (n _ o.line.line.ends.2.1)) _ _ e h
  · intro u v _ hv eq hu
    exact w.closeL b.mesh hu ((d.keep (n _ hv)).mp (o.line.sub hv)) eq
  intro u v hu hv eq act
  have vv := (mem_sdiff.mp hv).1
  have ns := d.outside a o w (e := u) (.inl (mem_sdiff.mp hu).1)
  have oy := (Part.ordinary (X := X) (Y := Y) o.line hu).2
  exact (w.other b.mesh act ns oy ((d.keep (n _ vv)).mp (o.line.sub vv)) eq).1

include d a b o w in
theorem pivot : s' = q := by
  have act := d.fixed a b o w o.line.line.ends.1
  have eqx := (atPile.mp o.abc.first).2
  have eqn := (atPile.mp o.abc.third).2
  have xt : o.n ∈ T' := (d.keep (i := o.n) (by rw [o.first']; exact o.sep.ps_qs.symm)).mp
    (atPile.mp o.abc.third).1
  have nx : r o.i ≠ Z := fun ez => d.xz (eqx.symm.trans ez)
  have ny : r o.i ≠ Y := fun ey => a.ne (eqx.symm.trans ey)
  have ne : P o.i ≠ P o.n := by rw [o.left,o.first']; exact o.sep.pq_qs
  have sm := (w.other b.mesh act nx ny xt (eqx.trans eqn.symm)).2 ne
  simp only [o.left,o.first',mem_insert,mem_singleton] at sm
  have ps := o.sep.2.1
  grind

end Shift

#print axioms Shift.pivot

end
end LECC.Splice

