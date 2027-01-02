import LECC_HOLE_ARMZERO

/-! # One high vertex and one prescribed edge -/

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


theorem Reserve.oneHigh (a' : Reserve l r G N Q {X}) (w : Labels l G P)
    (eq : held l G N = {i}) (ha : a ∈ P i)
    (varied : Varied P (pile r G X)) (test : ∀ t ∈ P i, t ≠ a → Miss P (pile r G X) t) :
    ∃ c, Ink l r P (spare l G N) (held l G N) c ∧ c i = a := by
  have hx : X ∈ ({X} : Finset V) := by simp
  have px := a'.highRight hx
  have low (e) (he : e ∈ pile r G X) : e ∈ G \ N := (atPile.mp (px.symm ▸ he :
    e ∈ pile r (G \ N) X)).1
  have hi : i ∈ held l G N := by simp [eq]
  have ni := (heldMem.mp hi).1
  have off : i ∉ pile r G X := fun h => (mem_sdiff.mp (low _ h)).2 ni
  have same : spare l G N \ insert i (pile r G X) = (G \ N) \ pile r G X := by
    rw [← freeRest l G N,eq]
    ext e
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  have z : Mesh l r (spare l G N) (insert i (pile r G X)) := by
    refine ⟨insert_subset_iff.mpr ⟨a'.holdSub hi,?_⟩,a'.twice,?_⟩
    · intro e he
      exact spareMem.mpr ⟨(atPile.mp he).1,.inl (mem_sdiff.mp (low _ he)).2⟩
    rw [same]
    intro e he
    obtain ⟨ge,ne⟩ := mem_sdiff.mp he
    have ex : r e ≠ X := fun x => ne (atPile.mpr ⟨(mem_sdiff.mp ge).1,x⟩)
    have all : pile r ((G \ N) \ pile r G X) (r e) = pile r (G \ N) (r e) := by
      ext f
      simp only [atPile,mem_sdiff]
      grind
    rw [all,a'.lowRight (inImage r (mem_sdiff.mp ge).1) (by simp [ex])]
  obtain ⟨c,ok,ci,ct⟩ := z.tail (w.sub (filter_subset ..)) (a'.shape.right _ (a'.high hx))
    off ha varied test
  refine ⟨c,⟨ok.listed,ok.left,?_⟩,ci⟩
  rw [freeRest]
  have p := ok.right
  rw [same] at p
  have sub : pile r G X ⊆ G \ N := fun _ h => low _ h
  have sep : Apart r (pile r G X) ((G \ N) \ pile r G X) := by
    intro e f he hf ef
    obtain ⟨gf,nf⟩ := mem_sdiff.mp hf
    exact nf (atPile.mpr ⟨(mem_sdiff.mp gf).1,ef.symm.trans (atPile.mp he).2⟩)
  have all := Safe.add (show Safe r (pile r G X) c from fun _ _ u v _ => ct u v) p sep
  rwa [union_sdiff_of_subset sub] at all

#print axioms Reserve.oneHigh

end
end LECC.Splice

