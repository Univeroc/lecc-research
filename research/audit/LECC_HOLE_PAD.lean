import LECC_HOLE_SIGNALFILL
import Mathlib.Data.Finset.Prod

/-! # Attaching one parallel pair to each terminal -/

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

local instance (priority := 2100) sumChoice {α β : Type} : DecidableEq (α ⊕ β) :=
  fun x y => Classical.propDecidable (x = y)


abbrev Edge (E U : Type) := E ⊕ (U × Fin 3)

def left (l : E → U) : Edge E U → U ⊕ U
  | .inl e => .inl (l e)
  | .inr (v,h) => if h = 0 then .inl v else .inr v

def right (r : E → V) : Edge E U → V ⊕ U
  | .inl e => .inl (r e)
  | .inr (v,_) => .inr v

def graph (l : E → U) (G : Finset E) : Finset (Edge E U) :=
  G.disjSum ((tips l G) ×ˢ univ)

theorem old : (Sum.inl i : Edge E U) ∈ graph l G ↔ i ∈ G := inl_mem_disjSum

theorem new (b : Fin 3) : Sum.inr (u,b) ∈ graph l G ↔ u ∈ tips l G := by
  simp [graph]

theorem imgLeft : (graph l G).image (left l) = (G.image l).disjSum (tips l G) := by
  ext v
  rw [mem_image]
  constructor
  · rintro ⟨e|⟨u,b⟩,he,rfl⟩
    · exact inl_mem_disjSum.mpr (inImage l (old.mp he))
    have t := (new _).mp he
    by_cases h : b = 0
    · simp only [left,ite_eq_left h,inl_mem_disjSum]
      exact (tipMem.mp t).1
    simp only [left,ite_eq_right h,inr_mem_disjSum]
    exact t
  cases v with
  | inl v =>
    intro hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hv)
    exact ⟨.inl e,old.mpr he,rfl⟩
  | inr v =>
    intro hv
    exact ⟨.inr (v,1),(new _).mpr (inr_mem_disjSum.mp hv),rfl⟩

theorem imgRight : (graph l G).image (right (U := U) r) = (G.image r).disjSum (tips l G) := by
  ext v
  rw [mem_image]
  constructor
  · rintro ⟨e|⟨u,b⟩,he,rfl⟩
    · exact inl_mem_disjSum.mpr (inImage r (old.mp he))
    exact inr_mem_disjSum.mpr ((new _).mp he)
  cases v with
  | inl v =>
    intro hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hv)
    exact ⟨.inl e,old.mpr he,rfl⟩
  | inr v =>
    intro hv
    exact ⟨.inr (v,0),(new _).mpr (inr_mem_disjSum.mp hv),rfl⟩

theorem leftOld (u : U) :
    (pile (left l) (graph l G) (.inl u)).card =
    (pile l G u).card + (if u ∈ tips l G then 1 else 0) := by
  let W : Finset (U × Fin 3) := if u ∈ tips l G then {(u,0)} else ∅
  have eq : pile (left l) (graph l G) (.inl u) = (pile l G u).disjSum W := by
    ext e
    rcases e with e|⟨v,b⟩
    · simp [atPile,old,left]
    by_cases vu : v = u
    · subst v
      by_cases ut : u ∈ tips l G <;> by_cases bh : b = 0 <;> simp [atPile,new,left,W,ut,bh]
    by_cases bh : b = 0 <;> by_cases ut : u ∈ tips l G <;> simp [atPile,new,left,W,vu,bh,ut]
  rw [eq,card_disjSum]
  by_cases ht : u ∈ tips l G <;> simp [W,ht]

theorem rightOld (X : V) :
    (pile (right r) (graph l G) (.inl X)).card = (pile r G X).card := by
  have eq : pile (right r) (graph l G) (.inl X) =
      (pile r G X).disjSum (∅ : Finset (U × Fin 3)) := by
    ext e
    rcases e with e|⟨v,b⟩ <;> simp [atPile,old,right]
  rw [eq,card_disjSum,card_empty,Nat.add_zero]

end Pad

#print axioms Pad.leftOld

end
end LECC.Splice

