import LECC_HOLE_CORDZONE

/-! # Reversing a path system without choosing a second colouring -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s : ℕ}
variable {p q : ℕ}
variable {X Y Z : V} {D' : Finset ℕ}


theorem Part.overlap (p : Part l r T O S i j) (q : Part l r T O D k m)
    (z : Mesh l r T O) (h : i ∈ D) : S ⊆ D := by
  apply p.line.spread (fun f => f ∈ D) h
  · exact fun _ _ _ v eq a => q.withLeft z a (p.sub v) eq
  intro e f u v eq a
  obtain ⟨_,ne⟩ := mem_sdiff.mp (p.inner u)
  obtain ⟨tf,nf⟩ := mem_sdiff.mp (p.inner v)
  exact q.withRight z a ne tf nf eq

theorem Part.reverse (p : Part l r T O S i j) (z : Mesh l r T O) :
    Part l r T O S j i := by
  obtain ⟨D,k,q⟩ := z.draw p.last
  have sub := q.overlap p z p.line.ends.2.1
  have eq := ((p.doors (sub q.line.ends.2.1)).mp q.last).resolve_right q.line.ends.2.2.symm
  subst k
  have same := Subset.antisymm sub (p.overlap q z q.line.ends.2.1)
  exact same ▸ q

abbrev Case (l : E → U) (r : E → V) (T : Finset E) (P : E → Finset ℕ)
    (X Y : V) (p q s : ℕ) := Diagram l r T P (pile r T X) (pile r T Y) p q s

abbrev Bad (l : E → U) (r : E → V) (T : Finset E) (P : E → Finset ℕ) (X Y : V) :=
  Stuck l r T P (pile r T X) (pile r T Y)

def Diagram.reverse (z : Diagram l r T P A B p q s) (o : Mesh l r T (A ∪ B)) :
    Diagram l r T P B A p q s :=
  ⟨z.j,z.i,z.e,z.n,z.m,z.k,z.S,z.H,z.D,z.def'.rev,z.abc.rev,
    by rw [union_comm]; exact z.line.reverse o,
    by rw [union_comm]; exact z.leg.reverse o,
    by rw [union_comm]; exact z.arm.reverse o,
    z.sep,z.main,z.aux',z.aux,z.last',z.first',z.last,z.first⟩

theorem Diagram.other (z : Case l r T P X Y p q s) (h : Mesh l r T (ports r T X Y))
    (se : z.active e) (ex : r e ≠ X) (ey : r e ≠ Y) (tf : f ∈ T) (eq : r e = r f) :
    z.active f ∧ (P e ≠ P f → s ∈ P e ∧ s ∈ P f) := by
  have ne : e ∉ ports r T X Y := fun h => ((memPorts.mp h).2.elim ex ey)
  have nf : f ∉ ports r T X Y := fun h =>
    (memPorts.mp h).2.elim (fun fx => ex (eq.trans fx)) (fun fy => ey (eq.trans fy))
  exact z.closeR h se ne tf nf eq

theorem Sep.pq_ps (h : Sep p q s) : ({p,q} : Finset ℕ) ≠ {p,s} := by
  intro eq
  have m : q ∈ ({p,s} : Finset ℕ) := by rw [← eq]; simp
  simp [h.1.symm,h.2.2] at m

theorem Sep.pq_qs (h : Sep p q s) : ({p,q} : Finset ℕ) ≠ {q,s} := by
  intro eq
  have m : p ∈ ({q,s} : Finset ℕ) := by rw [← eq]; simp
  simp [h.1,h.2.1] at m

theorem Sep.ps_qs (h : Sep p q s) : ({p,s} : Finset ℕ) ≠ {q,s} := by
  intro eq
  have m : p ∈ ({q,s} : Finset ℕ) := by rw [← eq]; simp
  simp [h.1,h.2.1] at m

#print axioms Diagram.reverse

end
end LECC.Splice

