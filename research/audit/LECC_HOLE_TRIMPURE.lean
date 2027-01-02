import LECC_HOLE_TRIMPOOL

/-! # Every reachable noninitial right vertex has a single type -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {R R' : V → Prop} {d : ℕ}


theorem Trim.reach (a : Trim l r G T X Y) (b : Board l r G P)
    (h : layer l r G T P X C d Z) :
    ∃ N, Moved l r G T N P Y Z C (layer l r G T P X C d) := by
  induction d generalizing Z with
  | zero =>
    rw [layer] at h
    subst Z
    exact ⟨T,a,fun _ _ => Iff.rfl⟩
  | succ d ih =>
    by_cases z : layer l r G T P X C d Z
    · obtain ⟨N,m⟩ := ih z
      exact ⟨N,m.sub (fun _ hv => layer.next hv)⟩
    have hz := h
    rw [layer] at h
    obtain ⟨i,hi,j,hj,pi,nj,eq,rfl,ri⟩ := h.resolve_left z
    obtain ⟨N,m⟩ := ih ri
    exact ⟨_,m.add b hi hj eq pi nj ri z (fun _ hv => layer.next hv) hz⟩

theorem Diagram.variedB (w : Diagram l r T P D F p q s) : Varied P F := by
  intro K h
  have same := (h _ w.def'.first).trans (h _ w.def'.second).symm
  rw [w.right,w.last] at same
  exact w.sep.pq_qs same

theorem Diagram.shiftEnd (w : Case l r T P X Y p q s) (a : Trim l r G T X Y)
    (b : Board l r G P) (no : Denied l r G P) (bad : Bad l r T P X Y)
    (a' : Trim l r G N Z Y) (sh : Shift r P T N X Y Z {p,s})
    (hj : j ∈ G) (rj : r j = Z) (pj : P j = {p,s}) : Uniform r G P {p,s} Z := by
  by_contra mix
  have vx : Varied P (pile r N Z) := by
    intro K all
    apply mix
    rw [a'.full b] at all
    intro e he re
    exact (all _ (atPile.mpr ⟨he,re⟩)).trans
      ((all _ (atPile.mpr ⟨hj,rj⟩)).symm.trans pj)
  have same : pile r N Y = pile r T Y := (a'.swap.full b).trans (a.swap.full b).symm
  have bad' := a'.fail b no vx (same.symm ▸ w.variedB)
    (fun t => .inr (same.symm ▸ w.missB t))
  exact sh.rulesOut bad bad' w

theorem Diagram.pure (w : Case l r T P X Y p q s) (a : Trim l r G T X Y)
    (b : Board l r G P) (no : Denied l r G P) (bad : Bad l r T P X Y)
    (h : layer l r G T P X {p,s} d Z) (zx : Z ≠ X) : Uniform r G P {p,s} Z := by
  induction d generalizing Z with
  | zero =>
    rw [layer] at h
    exact (zx h).elim
  | succ d ih =>
    rw [layer] at h
    by_cases z : layer l r G T P X {p,s} d Z
    · exact ih z zx
    obtain ⟨i,hi,j,hj,pi,nj,eq,rfl,ri⟩ := h.resolve_left z
    obtain ⟨N,m⟩ := a.reach b ri
    let R (v) := layer l r G T P X {p,s} d v ∨ v = r j
    have step := m.add (R' := R) b hi hj eq pi nj ri z (fun _ h => .inl h) (.inr rfl)
    have pure (v) (rv : R v) (vx : v ≠ X) (vj : v ≠ r j) : Uniform r G P {p,s} v :=
      ih (rv.resolve_right vj) vx
    exact w.shiftEnd a b no bad step.trim (step.change zx.symm pure a) hj rfl
      ((b.lab.eq hi hj eq).symm.trans pi)

#print axioms Trim.reach
#print axioms Diagram.pure

end
end LECC.Splice

