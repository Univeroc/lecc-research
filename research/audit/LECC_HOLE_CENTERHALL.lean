import LECC_HOLE_CENTERCAP

/-! # Allocating one incident edge to each demand with a distinct right end -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}


abbrev Seat (U : Type) := U ⊕ Fin 2
def seats (l : E → U) (G : Finset E) : Finset (Seat U) :=
  (core l G).disjSum univ

def owner (u : U) : Seat U → U := Sum.elim id (fun _ => u)

theorem Centre.inside (h : Centre l r G u) (e : seats l G) :
    owner u e.val ∈ G.image l := by
  rcases e with ⟨x|i,he⟩
  · exact (coreMem.mp (inl_mem_disjSum.mp he)).1
  exact h.1

theorem Centre.demand (h : Centre l r G u) (z : Shape l r G)
    (S : Finset (seats l G)) :
    S.card ≤ (near l r G (S.image fun e => owner u e.val)).card := by
  let A := S.image (fun e => owner u e.val)
  let I := (univ : Finset (Fin 2)).filter (fun _ => u ∈ A)
  have sub : A ⊆ G.image l := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact h.inside e
  have le : S.card ≤ ((A ∩ core l G).disjSum I).card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ he => Subtype.ext he)
    rintro ⟨x|i,he⟩ hs
    · exact inl_mem_disjSum.mpr (mem_inter.mpr ⟨mem_image.mpr ⟨⟨.inl x,he⟩,hs,rfl⟩,
        inl_mem_disjSum.mp he⟩)
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨⟨.inr i,he⟩,hs,rfl⟩⟩)
  rw [card_disjSum] at le
  change S.card ≤ (near l r G A).card
  by_cases au : u ∈ A
  · have id : I.card = 2 := by simp [I,au]
    exact le.trans (by rw [id]; exact h.2 A sub au)
  have id : I.card = 0 := by simp [I,au]
  rcases A.eq_empty_or_nonempty with he|ne
  · rw [he,empty_inter,card_empty,id] at le
    omega
  have hh := z.expand sub ne
  omega

theorem Centre.assign (h : Centre l r G u) (z : Shape l r G) :
    ∃ f : seats l G → E, Function.Injective (fun e => r (f e)) ∧
      ∀ e, f e ∈ G ∧ l (f e) = owner u e.val := by
  let Q (e : seats l G) := near l r G {owner u e.val}
  have hall (S : Finset (seats l G)) : S.card ≤ (S.biUnion Q).card := by
    apply (h.demand z S).trans
    apply card_le_card
    intro v hv
    obtain ⟨i,gi,ai,eq⟩ := nearMem.mp hv
    obtain ⟨e,he,li⟩ := mem_image.mp ai
    exact mem_biUnion.mpr ⟨e,he,nearMem.mpr ⟨i,gi,mem_singleton.mpr li.symm,eq⟩⟩
  obtain ⟨g,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  have opt (e) : ∃ i ∈ G, l i = owner u e.val ∧ r i = g e := by
    obtain ⟨i,hi,li,ri⟩ := nearMem.mp (hit e)
    exact ⟨i,hi,mem_singleton.mp li,ri⟩
  choose f gf lf rf using opt
  exact ⟨f,fun i j eq => inj ((rf i).symm.trans (eq.trans (rf j))),fun e => ⟨gf e,lf e⟩⟩

theorem seatsCard (z : Shape l r G) : Fintype.card (seats l G) = (G.image r).card := by
  rw [Fintype.card_coe,seats,card_disjSum,card_univ,Fintype.card_fin,z.sizes.2.1]

#print axioms Centre.assign

end
end LECC.Splice

