import LECC_HOLE_TRIMLEFT

/-! # Rechoosing the common-colour matching in the two-high-vertex case -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {R R' : V → Prop} {d : ℕ}
variable {B : Finset V} {A : Finset U}


theorem Diagram.lowCount (w : Case l r T P X Y p q s) (a : Trim l r G T X Y)
    (b : Board l r G P) (no : Denied l r G P) (bad : Bad l r T P X Y) :
    2 ≤ (low l G P {p,s}).card := by
  by_contra n
  have few : (low l G P {p,s}).card ≤ 1 := by omega
  obtain ⟨B,h⟩ := w.basin a b no bad
  obtain ⟨tk,rx⟩ := atPile.mp w.abc.second
  have start := markedMem.mpr (show w.k ∈ T ∧ r w.k ∈ B ∧ P w.k = {p,s} from
    ⟨tk,rx.symm ▸ h.first,w.first⟩)
  have whole : ∀ i ∈ w.D, i ∈ marked r T P {p,s} B := by
    apply w.arm.line.spread (fun i => i ∈ marked r T P {p,s} B) start
    · exact fun _ _ _ hj eq hi => h.closed a b w few hi (w.arm.sub hj) eq
    intro i j hi hj eq mi
    have ri := (markedMem.mp mi).2.1
    have ⟨ix,iy⟩ := Part.ordinary (X := X) (Y := Y) w.arm hi
    have tj := w.arm.sub (mem_sdiff.mp hj).1
    exact markedMem.mpr ⟨tj,eq ▸ ri,h.pure (r i) ri ix iy (a.sub tj) eq.symm⟩
  have endType := (markedMem.mp (whole _ w.arm.line.ends.2.1)).2.2
  exact w.sep.ps_qs (endType.symm.trans w.last)

/-- The premise concerns one ordinary deletion pattern. The conclusion
may use a different deletion pattern. Both delete one incidence at every
full left vertex and none at a left vertex of degree two. -/
theorem Board.reselect (b : Board l r G P) (a : Trim l r G T X Y)
    (vx : Varied P (pile r T X)) (vy : Varied P (pile r T Y))
    (empty : ∀ t, Miss P (pile r T X) t ∨ Miss P (pile r T Y) t) :
    ∃ N Z W, Trim l r G N Z W ∧ Paintable l r N P := by
  by_contra none
  have no : Denied l r G P := fun T X Y d win => none ⟨T,X,Y,d,win⟩
  have bad := a.fail b no vx vy empty
  obtain ⟨p,q,s,⟨w⟩⟩ := bad.pattern
  have lo := w.lowCount a b no bad
  have hi := w.swap.lowCount a b no bad
  have dj := b.lowDisjoint w.sep.ps_qs
  have sub : low l G P {p,s} ∪ low l G P {q,s} ⊆ tips l G :=
    union_subset (filter_subset ..) (filter_subset ..)
  have bound := card_le_card sub
  rw [card_union_of_disjoint dj,b.three] at bound
  omega

#print axioms Diagram.lowCount
#print axioms Board.reselect

end
end LECC.Splice

