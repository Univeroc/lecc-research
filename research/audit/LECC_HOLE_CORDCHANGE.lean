import LECC_HOLE_CORDREVERSE

/-! # Where a changed high vertex can lie -/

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


structure Shift (r : E → V) (P : E → Finset ℕ) (T T' : Finset E)
    (X Y Z : V) (F : Finset ℕ) : Prop where
  xz : X ≠ Z
  yz : Y ≠ Z
  keep : ∀ ⦃i⦄, P i ≠ F → (i ∈ T ↔ i ∈ T')
  next : ∀ ⦃i j⦄, i ∈ T → P i ≠ F → r i ≠ X → r i ≠ Z →
    j ∈ T → r i = r j → j ∈ T'

namespace Shift

variable (d : Shift r P T T' X Y Z {p,s})
  (a : Bad l r T P X Y) (o : Case l r T P X Y p q s) (w : Case l r T' P Z Y p' q' s')

include d w in
theorem copy (h : i ∈ pile r T Y) (ne : P i ≠ {p,s}) : ∃ f ∈ pile r T Z, P f = P i := by
  obtain ⟨ti,iy⟩ := atPile.mp h
  have m : i ∈ pile r T' Y := atPile.mpr ⟨(d.keep ne).mp ti,iy⟩
  obtain ⟨f,hf,eq⟩ := w.copyA m
  obtain ⟨ft,fz⟩ := atPile.mp hf
  exact ⟨f,atPile.mpr ⟨(d.keep (eq.symm ▸ ne : P f ≠ {p,s})).mpr ft,fz⟩,eq⟩

include d a w in
theorem outside (he : o.active e) : r e ≠ Z := by
  intro ez
  have ex : r e ≠ X := fun ex => d.xz (ex.symm.trans ez)
  have ey : r e ≠ Y := fun ey => d.yz (ey.symm.trans ez)
  obtain ⟨i,hi,ip⟩ := d.copy w o.def'.first (by rw [o.right]; exact o.sep.pq_ps)
  obtain ⟨j,hj,jp⟩ := d.copy w o.def'.second (by rw [o.last]; exact o.sep.ps_qs.symm)
  obtain ⟨ti,iz⟩ := atPile.mp hi
  obtain ⟨tj,jz⟩ := atPile.mp hj
  have ei := ez.trans iz.symm
  have act := (o.other a.mesh he ex ey ti ei).1
  have diff : P i ≠ P j := by rw [ip,jp,o.right,o.last]; exact o.sep.pq_qs
  have sm := ((o.other a.mesh act (ei ▸ ex) (ei ▸ ey) tj (iz.trans jz.symm)).2 diff).1
  simp [ip,o.right,o.sep.2.1.symm,o.sep.2.2.symm] at sm

include d in
theorem start (hi : i ∈ pile r T Y) (ne : P i ≠ {p,s}) : w.active i := by
  obtain ⟨ti,iy⟩ := atPile.mp hi
  exact w.high (mem_union_right _ (atPile.mpr ⟨(d.keep ne).mp ti,iy⟩))

end Shift

#print axioms Shift.outside

end
end LECC.Splice

