import LECC_HOLE_ARMTWO

/-! # Filling full stars and keeping the colours required on short stars -/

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


theorem Reserve.fill (h : Reserve l r G N Q H₀) (w : Ink l r P (spare l G N) (held l G N) c)
    (keep : ∀ i ∈ held l G N, c i = a)
    (allow : ∀ e ∈ G, l e ∈ core l G → a ∈ J₀ (l e))
    (avoid : ∀ e ∈ G, l e ∈ core l G → a ∉ P e)
    (want : ∀ e ∈ G, l e ∈ tips l G → a ∈ P e → Q (l e))
    (inJ : ∀ e ∈ G, P e ⊆ J₀ (l e)) :
    Complete l r G (fun e => J₀ (l e)) := by
  have mem (i) (gi : i ∈ G) (ni : i ∉ N) : i ∈ spare l G N :=
    spareMem.mpr ⟨gi,.inl ni⟩
  have diff (i) (gi : i ∈ G) (ni : i ∉ N) : c i ≠ a := by
    intro eq
    have ai : a ∈ P i := eq ▸ w.listed (mem _ gi ni)
    rcases h.shape.tip_or (inImage l gi) with ht|hc
    · obtain ⟨j,hj,ji⟩ := h.tip ht (want _ gi ht ai)
      exact ni ((w.left (mem _ gi ni) (h.holdSub hj) ji.symm (eq.trans (keep j hj).symm)).symm ▸
        (heldMem.mp hj).1)
    exact avoid _ gi hc ai
  let d (i) := if i ∈ N then a else c i
  refine ⟨d,⟨?_,?_,?_⟩⟩
  · intro i gi
    by_cases ni : i ∈ N
    · rw [show d i = a from ite_eq_left ni]
      rcases h.shape.tip_or (inImage l gi) with ht|hc
      · have hi := heldMem.mpr ⟨ni,ht⟩
        exact inJ i gi (keep i hi ▸ w.listed (h.holdSub hi))
      exact allow i gi hc
    rw [show d i = c i from ite_eq_right ni]
    exact inJ i gi (w.listed (mem _ gi ni))
  · intro i j hi hj eq cc
    unfold d at cc
    split at cc <;> split at cc
    · exact h.one (by assumption) (by assumption) eq
    · exact (diff _ hj (by assumption) cc.symm).elim
    · exact (diff _ hi (by assumption) cc).elim
    exact w.left (mem _ hi (by assumption)) (mem _ hj (by assumption)) eq cc
  rw [sdiff_empty]
  have right := w.right
  rw [freeRest] at right
  intro i j hi hj eq cc
  unfold d at cc
  split at cc <;> split at cc
  · exact h.oneR (by assumption) (by assumption) eq
  · exact (diff _ hj (by assumption) cc.symm).elim
  · exact (diff _ hi (by assumption) cc).elim
  exact right (mem_sdiff.mpr ⟨hi,by assumption⟩) (mem_sdiff.mpr ⟨hj,by assumption⟩) eq cc

#print axioms Reserve.fill

end
end LECC.Splice

