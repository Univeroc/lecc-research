import LECC_HOLE_PADSTARS

/-! # Padding preserves connectivity and permits a full centre -/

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
variable {H₀ : Finset V} {Q : U → Prop}
variable {J₀ : U → Finset ℕ} {c' : E → ℕ}
variable {L₀ : U → Finset ℕ}
variable {A' : Finset (U ⊕ U)}

namespace Pad

attribute [local instance 2100] sumChoice

theorem connected (z : Shape l r G) (sub : A' ⊆ (graph l G).image (left l))
    (h : A'.Nonempty)
    (closed : ∀ ⦃i j⦄, i ∈ graph l G → j ∈ graph l G → left l i ∈ A' →
      right r i = right r j → left l j ∈ A') : A' = (graph l G).image (left l) := by
  let A := (G.image l).filter (fun v => Sum.inl v ∈ A')
  have same (v) (ht : v ∈ tips l G) : Sum.inl v ∈ A' ↔ Sum.inr v ∈ A' :=
    ⟨fun a => closed ((new 0).mpr ht) ((new 1).mpr ht) a rfl,
      fun a => closed ((new 1).mpr ht) ((new 0).mpr ht) a rfl⟩
  rw [imgLeft] at sub ⊢
  have ne : A.Nonempty := by
    obtain ⟨v|v,hv⟩ := h
    · exact ⟨v,mem_filter.mpr ⟨inl_mem_disjSum.mp (sub hv),hv⟩⟩
    have ht := inr_mem_disjSum.mp (sub hv)
    exact ⟨v,mem_filter.mpr ⟨(tipMem.mp ht).1,(same v ht).mpr hv⟩⟩
  have eq := z.conn A (filter_subset ..) ne (by
    intro e f he hf ae ef
    have eq : right (U := U) r (.inl e) = right r (.inl f) := congrArg Sum.inl ef
    exact mem_filter.mpr ⟨inImage l hf,closed (old.mpr he) (old.mpr hf) (mem_filter.mp ae).2 eq⟩)
  have hit (v) (hv : v ∈ G.image l) : Sum.inl v ∈ A' :=
    (mem_filter.mp (show v ∈ A from eq.symm ▸ hv)).2
  apply Subset.antisymm sub
  rintro (u|u) hu
  · exact hit u (inl_mem_disjSum.mp hu)
  have ht := inr_mem_disjSum.mp hu
  exact (same _ ht).mp (hit _ (tipMem.mp ht).1)

theorem shape (z : Shape l r G) : Shape (left l) (right r) (graph l G) := by
  refine ⟨?_,?_,?_,fun _ => connected z⟩
  · rintro (v|v) hv <;> rw [imgLeft] at hv
    · exact .inr (full z (inl_mem_disjSum.mp hv))
    exact .inl (newLeft (inr_mem_disjSum.mp hv))
  · rintro (v|v) hv <;> rw [imgRight] at hv
    · rw [rightOld,z.right _ (inl_mem_disjSum.mp hv)]
    exact newRight r (inr_mem_disjSum.mp hv)
  rw [tipsEq z,card_image_of_injective _ Sum.inr_injective,z.three]

theorem center (z : Shape l r G) :
    ∃ u ∈ G.image l, ∃ M K, Band (left l) (right r) (graph l G) M K (.inl u) := by
  have sh := shape z
  obtain ⟨u|u,h⟩ := sh.centre
  · obtain ⟨M,d⟩ := sh.red h
    have hu := h.1
    rw [imgLeft,inl_mem_disjSum] at hu
    exact ⟨u,hu,M,d.band (oldCore z hu)⟩
  have hu := h.1
  rw [imgLeft,inr_mem_disjSum] at hu
  have bad := h.2 _ (singleton_subset_iff.mpr h.1) (mem_singleton_self _)
  have le := card_le_card (newNear r hu)
  rw [card_singleton] at le
  omega

end Pad

#print axioms Pad.center

end
end LECC.Splice

