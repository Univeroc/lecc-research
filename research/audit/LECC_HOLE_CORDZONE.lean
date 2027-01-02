import LECC_HOLE_CORDTWIST

/-! # Propagation inside the high-degree component -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c d : E → ℕ} {x y a b t : ℕ}
variable {A B : Finset E} {u v w s : ℕ}
variable {p q : ℕ}
variable {X Y Z : V} {D' : Finset ℕ}


theorem Part.withLeft (h : Mesh l r T O) (a : Part l r T O S i j)
    (se : e ∈ S) (tf : f ∈ T) (eq : l e = l f) : f ∈ S :=
  h.left.contains a.sub a.line.left se tf eq

theorem Part.withRight (h : Mesh l r T O) (a : Part l r T O S i j)
    (se : e ∈ S) (eo : e ∉ O) (tf : f ∈ T) (fo : f ∉ O) (eq : r e = r f) : f ∈ S := by
  have u : e ∈ S \ {i,j} := by rw [a.middle]; exact mem_sdiff.mpr ⟨se,eo⟩
  exact (mem_sdiff.mp (h.right.contains a.inner a.line.right u (mem_sdiff.mpr ⟨tf,fo⟩) eq)).1

namespace Diagram

variable (z : Diagram l r T P A B p q s)

def active (e : E) := e ∈ z.S ∨ e ∈ z.D ∨ e ∈ z.H

theorem activeIn (h : z.active e) : e ∈ T :=
  h.elim (fun a => z.line.sub a) (fun h => h.elim (fun a => z.arm.sub a) (fun a => z.leg.sub a))

theorem high (h : e ∈ A ∪ B) : z.active e := by
  rcases mem_union.mp h with a|b
  · rcases z.abc.mem.mp a with h|h|h
    · exact .inl (h.symm ▸ z.line.line.ends.1)
    · exact .inr (.inl (h.symm ▸ z.arm.line.ends.1))
    exact .inr (.inr (h.symm ▸ z.leg.line.ends.1))
  rcases z.def'.mem.mp b with h|h|h
  · exact .inl (h.symm ▸ z.line.line.ends.2.1)
  · exact .inr (.inl (h.symm ▸ z.arm.line.ends.2.1))
  exact .inr (.inr (h.symm ▸ z.leg.line.ends.2.1))

theorem closeL (h : Mesh l r T (A ∪ B)) (se : z.active e) (tf : f ∈ T) (eq : l e = l f) :
    z.active f := by
  rcases se with m|m|m
  · exact .inl (z.line.withLeft h m tf eq)
  · exact .inr (.inl (z.arm.withLeft h m tf eq))
  exact .inr (.inr (z.leg.withLeft h m tf eq))

theorem closeR (h : Mesh l r T (A ∪ B)) (se : z.active e) (eo : e ∉ A ∪ B)
    (tf : f ∈ T) (fo : f ∉ A ∪ B) (eq : r e = r f) :
    z.active f ∧ (P e ≠ P f → s ∈ P e ∧ s ∈ P f) := by
  rcases se with m|m|m
  · have v := z.line.withRight h m eo tf fo eq
    exact ⟨.inl v,fun ne => (ne ((z.main e m).trans (z.main f v).symm)).elim⟩
  · have v := z.arm.withRight h m eo tf fo eq
    exact ⟨.inr (.inl v),fun _ => ⟨z.aux e m,z.aux f v⟩⟩
  have v := z.leg.withRight h m eo tf fo eq
  exact ⟨.inr (.inr v),fun _ => ⟨z.aux' e m,z.aux' f v⟩⟩

include z

theorem copyA (he : e ∈ B) : ∃ f ∈ A, P f = P e := by
  rcases z.def'.mem.mp he with h|h|h
  · exact ⟨z.i,z.abc.first,by rw [h,z.left,z.right]⟩
  · exact ⟨z.n,z.abc.third,by rw [h,z.first',z.last]⟩
  exact ⟨z.k,z.abc.second,by rw [h,z.first,z.last']⟩

theorem copyB (he : e ∈ A) : ∃ f ∈ B, P f = P e := by
  rcases z.abc.mem.mp he with h|h|h
  · exact ⟨z.j,z.def'.first,by rw [h,z.left,z.right]⟩
  · exact ⟨z.e,z.def'.third,by rw [h,z.first,z.last']⟩
  exact ⟨z.m,z.def'.second,by rw [h,z.first',z.last]⟩

end Diagram

def ports (r : E → V) (T : Finset E) (X Y : V) := pile r T X ∪ pile r T Y

theorem memPorts : i ∈ ports r T X Y ↔ i ∈ T ∧ (r i = X ∨ r i = Y) := by
  rw [ports,mem_union,atPile,atPile]
  grind

theorem Part.ordinary (p : Part l r T (ports r T X Y) S i j)
    (h : e ∈ S \ {i,j}) : r e ≠ X ∧ r e ≠ Y := by
  obtain ⟨he,ne⟩ := mem_sdiff.mp (p.inner h)
  exact not_or.mp (fun eq => ne (memPorts.mpr ⟨he,eq⟩))

#print axioms Diagram.closeR

end
end LECC.Splice

