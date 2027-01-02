import LECC_HOLE_CENTERHALL

/-! # The red star and the remaining pairs -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}


structure Red (l : E → U) (r : E → V) (G M : Finset E) (u : U) : Prop where
  shape : Shape l r G
  root : u ∈ G.image l
  sub : M ⊆ G
  right : ∀ v ∈ G.image r, (pile r M v).card = 1
  left : ∀ v ∈ G.image l, (pile l M v).card + (if v = u then 0 else 2) = (pile l G v).card

theorem seatCount (l : E → U) (G : Finset E) (u v : U) :
    (pile (owner u) (seats l G) v).card =
      (if v ∈ core l G then 1 else 0) + (if v = u then 2 else 0) := by
  have same : pile (owner u) (seats l G) v =
      ((core l G).filter (fun x => x = v)).disjSum
        ((univ : Finset (Fin 2)).filter fun _ => v = u) := by
    ext i
    cases i <;> simp only [atPile,seats,inl_mem_disjSum,inr_mem_disjSum,mem_filter,owner,
      Sum.elim_inl,Sum.elim_inr,id_eq,eq_comm]
  rw [same,card_disjSum]
  congr 1
  · by_cases vc : v ∈ core l G
    · have he : ((core l G).filter fun x => x = v) = {v} := by
        ext x
        rw [mem_filter,mem_singleton]
        grind
      rw [he,card_singleton,ite_eq_left vc]
    have he : ((core l G).filter fun x => x = v) = ∅ := by
      ext x
      rw [mem_filter]
      simp only [notMem_empty]
      grind
    rw [he,card_empty,ite_eq_right vc]
  by_cases vu : v = u <;> simp [vu]

theorem Shape.red (z : Shape l r G) (h : Centre l r G u) : ∃ M, Red l r G M u := by
  obtain ⟨f,inj,s⟩ := h.assign z
  have ff : Function.Injective f := fun i j eq => inj (congrArg r eq)
  let M := univ.image f
  have sub : M ⊆ G := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (s i).1
  have onto : univ.image (fun i => r (f i)) = G.image r := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact inImage r (s i).1
    rw [card_image_of_injective _ inj,card_univ,seatsCard z]
  refine ⟨M,z,h.1,sub,?_,?_⟩
  · intro v hv
    rw [← onto] at hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [card_eq_one]
    refine ⟨f i,?_⟩
    ext e
    rw [mem_singleton,atPile]
    constructor
    · rintro ⟨he,eq⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact congrArg f (inj eq)
    rintro rfl
    exact ⟨inImage f (mem_univ _),rfl⟩
  intro v hv
  have ct : (pile l M v).card = (pile (owner u) (seats l G) v).card := by
    symm
    apply card_bij (fun i hi => f ⟨i,(atPile.mp hi).1⟩)
    · intro i hi
      exact atPile.mpr ⟨inImage f (mem_univ _),((s _).2.trans (atPile.mp hi).2)⟩
    · exact fun _ _ _ _ eq => congrArg Subtype.val (ff eq)
    intro e he
    obtain ⟨em,eq⟩ := atPile.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp em
    exact ⟨i.val,atPile.mpr ⟨i.property,(s i).2.symm.trans eq⟩,rfl⟩
  rw [ct,seatCount]
  by_cases vc : v ∈ core l G
  · rw [ite_eq_left vc,(coreMem.mp vc).2]
    split <;> decide
  have vt := (z.tip_or hv).resolve_right vc
  rw [ite_eq_right vc,(tipMem.mp vt).2]
  split <;> decide

theorem Shape.pick (z : Shape l r G) : ∃ u M, Red l r G M u := by
  obtain ⟨u,h⟩ := z.centre
  exact ⟨u,z.red h⟩

#print axioms Shape.pick

end
end LECC.Splice

