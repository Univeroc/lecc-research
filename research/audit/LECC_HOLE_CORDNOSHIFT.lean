import LECC_HOLE_CORDPIVOT

/-! # A change of one pair type cannot move an obstruction -/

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

namespace Shift

variable (d : Shift r P T T' X Y Z {p,s})
  (a : Bad l r T P X Y) (b : Bad l r T' P Z Y)
  (o : Case l r T P X Y p q s) (w : Case l r T' P Z Y p' q' s')

include d a b o w in
theorem impossible : False := by
  have main := d.pivot a b o w
  have good : w.active o.m :=
    d.start w o.def'.second (by rw [o.last]; exact o.sep.ps_qs.symm)
  have all : ∀ e ∈ o.D, w.active e ∧ P e = {q,s} := by
    apply o.arm.line.fromLast (fun e => w.active e ∧ P e = {q,s}) ⟨good,o.last⟩
    · intro i j hi hj eq u
      have pj := (a.lab.eq (o.arm.sub hi) (o.arm.sub hj) eq).symm.trans u.2
      have nj : P j ≠ {p,s} := by rw [pj]; exact o.sep.ps_qs.symm
      exact ⟨w.closeL b.mesh u.1 ((d.keep nj).mp (o.arm.sub hj)) eq,pj⟩
    intro i j hi hj eq u
    have si := (mem_sdiff.mp hi).1
    have sj := (mem_sdiff.mp hj).1
    have ⟨ix,iy⟩ := Part.ordinary (X := X) (Y := Y) o.arm hi
    have iz := d.outside a o w (e := i) (.inr (.inl si))
    have ni : P i ≠ {p,s} := by rw [u.2]; exact o.sep.ps_qs.symm
    have tj := d.next (o.arm.sub si) ni ix iz (o.arm.sub sj) eq
    obtain ⟨act,turn⟩ := w.other b.mesh u.1 iz iy tj eq
    refine ⟨act,?_⟩
    by_cases same : P i = P j
    · exact same.symm.trans u.2
    have qj : q ∈ P j := main ▸ (turn same).2
    exact twoMem (a.lab.two (o.arm.sub sj)) qj (o.aux j sj) o.sep.2.2
  exact o.sep.ps_qs (o.first.symm.trans (all o.k o.arm.line.ends.1).2)

include d a b o in
theorem rulesOut : False := by
  obtain ⟨p',q',s',⟨w⟩⟩ := b.pattern
  exact d.impossible a b o w

end Shift

#print axioms Shift.rulesOut

end
end LECC.Splice

