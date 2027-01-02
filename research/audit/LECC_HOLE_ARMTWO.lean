import LECC_HOLE_ARMONE

/-! # Reinsert the common colour, allowing a new matching -/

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


theorem Shape.board (z : Shape l r G) (lab : Labels l G P) : Board l r G P :=
  ⟨fun _ h => (z.left _ h).elim (fun e => by omega) (fun e => by omega),
    z.right,z.three,lab⟩

theorem Reserve.trim (a' : Reserve l r G N Q {X,Y}) (xy : X ≠ Y)
    (notip : ∀ v ∈ tips l G, ¬Q v) : Trim l r G (G \ N) X Y := by
  refine ⟨sdiff_subset,?_,?_,a'.high (by simp),a'.high (by simp),xy⟩
  · intro v hv
    have h := pileSubCount l v a'.sub
    rw [a'.left _ hv] at h
    rcases a'.shape.tip_or hv with ht|hc
    · have nc : v ∉ core l G := fun vc => coreNotTip vc ht
      rw [ite_eq_right (not_or.mpr ⟨nc,notip v ht⟩),(tipMem.mp ht).2] at h
      omega
    rw [ite_eq_left (.inl hc),(coreMem.mp hc).2] at h
    omega
  intro v hv
  by_cases h : v = X ∨ v = Y
  · rw [ite_eq_left h,a'.highRight (by simpa using h : v ∈ ({X,Y} : Finset V)),a'.shape.right _ hv]
  rw [ite_eq_right h,a'.lowRight hv (by simpa using h)]

/-- The prescribed common colour has been filled. -/
def Complete (l : E → U) (r : E → V) (G : Finset E) (P : E → Finset ℕ) :=
  ∃ c, Ink l r P G ∅ c

theorem Reserve.twoHigh (a' : Reserve l r G N Q {X,Y}) (xy : X ≠ Y)
    (w : Labels l G P) (notip : ∀ v ∈ tips l G, ¬Q v)
    (vx : Varied P (pile r G X)) (vy : Varied P (pile r G Y))
    (empty : ∀ t, Miss P (pile r G X) t ∨ Miss P (pile r G Y) t)
    (allow : ∀ e ∈ G, l e ∈ core l G → a ∈ J₀ (l e))
    (avoid : ∀ e ∈ G, a ∉ P e) (inJ : ∀ e ∈ G, P e ⊆ J₀ (l e)) :
    Complete l r G (fun e => J₀ (l e)) := by
  have hb := a'.shape.board w
  have d := a'.trim xy notip
  obtain ⟨T,Z,W,g,c,ok⟩ := hb.reselect d (by rwa [d.full hb]) (by rwa [d.swap.full hb])
    (by rw [d.full hb,d.swap.full hb]; exact empty)
  have full (i) (hi : i ∈ G) (ni : i ∉ T) : l i ∈ core l G := by
    have li := inImage l hi
    rcases a'.shape.tip_or li with ht|hc
    · have same := eq_of_subset_of_card_le (pileSub l (l i) g.sub)
        (by rw [g.left _ li,(tipMem.mp ht).2])
      exact (ni (atPile.mp (show i ∈ pile l T (l i) by rw [same]; exact atPile.mpr ⟨hi,rfl⟩)).1).elim
    exact hc
  let f (i) := if i ∈ T then c i else a
  have outside (i) (hi : i ∈ T) : c i ≠ a := fun eq => avoid i (g.sub hi) (eq ▸ ok.listed hi)
  refine ⟨f,⟨?_,?_,?_⟩⟩
  · intro i gi
    by_cases ti : i ∈ T
    · exact (show f i = c i from ite_eq_left ti).symm ▸ inJ i gi (ok.listed ti)
    rw [show f i = a from ite_eq_right ti]
    exact allow i gi (full _ gi ti)
  · intro i j hi hj eq cc
    unfold f at cc
    split at cc <;> split at cc
    · exact ok.left (by assumption) (by assumption) eq cc
    · exact (outside _ (by assumption) cc).elim
    · exact (outside _ (by assumption) cc.symm).elim
    rename_i ni nj
    have cnt := card_sdiff_add_card_eq_card (pileSub l (l i) g.sub)
    rw [(coreMem.mp (full _ hi ni)).2,g.left _ (inImage l hi)] at cnt
    exact card_le_one.mp (by omega : (pile l G (l i) \ pile l T (l i)).card ≤ 1)
      i (mem_sdiff.mpr ⟨atPile.mpr ⟨hi,rfl⟩,fun h => ni (atPile.mp h).1⟩)
      j (mem_sdiff.mpr ⟨atPile.mpr ⟨hj,eq.symm⟩,fun h => nj (atPile.mp h).1⟩)
  rw [sdiff_empty]
  intro i j hi hj eq cc
  unfold f at cc
  split at cc <;> split at cc
  · exact ok.plain (by assumption) (by assumption) eq cc
  · exact (outside _ (by assumption) cc).elim
  · exact (outside _ (by assumption) cc.symm).elim
  exact g.missing hb hi (by assumption) hj (by assumption) eq

#print axioms Reserve.twoHigh

end
end LECC.Splice

