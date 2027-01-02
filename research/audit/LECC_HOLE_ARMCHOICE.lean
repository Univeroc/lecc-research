import LECC_HOLE_ARMSPLIT

/-! # A full switch or a partial switch from either end of one arm -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}
variable {H₁ H₂ : Finset V} {R R' : Prop}


structure Choice (l : E → U) (r : E → V) (S M : Finset E) (i j : E)
    (R : Prop) (D : Finset E) (H : Finset V) : Prop where
  sub : D ⊆ S
  use : i ∈ D ↔ R
  end' : j ∈ D
  inner : Stable l (S \ {i,j}) D
  pool : H ⊆ S.image r
  side : ∀ ⦃e f⦄, e ∈ S → f ∈ S → r e = r f → r e ∉ H → (e ∈ D ↔ f ∈ D)
  high : ∀ ⦃e⦄, e ∈ S → r e ∈ H → (e ∈ D ↔ e ∈ M)

theorem Arm.whole (h : Arm l r G K u v S i j) (yes : R) :
    Choice l r S M i j R S ∅ :=
  ⟨Subset.refl _,iff_of_true h.path.line.ends.1 yes,h.path.line.ends.2.1,
   fun _ _ a b _ => iff_of_true (mem_sdiff.mp a).1 (mem_sdiff.mp b).1,empty_subset _,
   fun _ _ a b _ _ => iff_of_true a b,fun _ _ h => (notMem_empty _ h).elim⟩

theorem Arm.startTurn (h : Arm l r G K u v S i j) (d : Band l r G M K u)
    (same : ∀ ⦃e f⦄, e ∈ G → f ∈ G → l e = l f → P e = P f) (diff : P i ≠ P j)
    (no : ¬R) :
    ∃ D X, Choice l r S M i j R D {X} ∧
      Varied P (pile r G X) ∧ ∃ e ∈ pile r G X, P e = P i := by
  have sg := h.path.sub.trans d.sub
  have alt := d.altR.sub h.path.sub
  obtain ⟨T,X,w⟩ := h.path.line.turn alt (d.altL.sub h.path.inner)
    (fun _ _ a b => same (sg (mem_sdiff.mp a).1) (sg (mem_sdiff.mp b).1)) diff
  obtain ⟨mem,vr,hit⟩ := w.mixed sg
  refine ⟨S \ T,X,⟨sdiff_subset,iff_of_false (fun t => (mem_sdiff.mp t).2 w.yes) no,
    mem_sdiff.mpr ⟨h.path.line.ends.2.1,w.no⟩,?_,singleton_subset_iff.mpr mem,?_,?_⟩,vr,hit⟩
  · intro e f a b eq
    simp only [mem_sdiff,(mem_sdiff.mp a).1,(mem_sdiff.mp b).1,true_and]
    exact not_congr (w.left a b eq)
  · intro e f a b eq low
    simp only [mem_sdiff,a,b,true_and]
    exact not_congr (w.right a b eq (fun x => low (mem_singleton.mpr x)))
  intro e he ex
  have notm : i ∉ M := d.blueTip (h.left.symm ▸ h.tip)
  rw [mem_sdiff,w.either h.path.line alt he (mem_singleton.mp ex)]
  simp [he,notm]

theorem Arm.endTurn (h : Arm l r G K u v S i j) (d : Band l r G M K u)
    (same : ∀ ⦃e f⦄, e ∈ G → f ∈ G → l e = l f → P e = P f) (diff : P i ≠ P j)
    (no : ¬R) :
    ∃ D X, Choice l r S M i j R D {X} ∧
      Varied P (pile r G X) ∧ ∃ e ∈ pile r G X, P e = P j := by
  have sg := h.path.sub.trans d.sub
  have alt := d.altR.sub h.path.sub
  have p := h.path.reverse d.mesh
  obtain ⟨T,X,w⟩ := p.line.turn alt (d.altL.sub p.inner)
    (fun _ _ a b => same (sg (mem_sdiff.mp a).1) (sg (mem_sdiff.mp b).1)) diff.symm
  obtain ⟨mem,vr,hit⟩ := w.mixed sg
  refine ⟨T,X,⟨w.sub,iff_of_false w.no no,w.yes,?_,singleton_subset_iff.mpr mem,?_,?_⟩,vr,hit⟩
  · rw [pair_comm i j]
    exact w.left
  · exact fun _ _ a b eq low => w.right a b eq (fun x => low (mem_singleton.mpr x))
  intro e he ex
  have mj := d.center (sg h.path.line.ends.2.1) h.right
  rw [w.either p.line alt he (mem_singleton.mp ex)]
  simp [mj]

#print axioms Arm.startTurn
#print axioms Arm.endTurn

end
end LECC.Splice

