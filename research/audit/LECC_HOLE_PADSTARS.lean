import LECC_HOLE_PAD

/-! # All old left vertices are full, and the new terminals have a single neighbour -/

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

theorem newStar (ht : u ∈ tips l G) :
    pile (left l) (graph l G) (.inr u) = {.inr (u,1),.inr (u,2)} := by
  ext e
  rcases e with e|⟨v,b⟩
  · simp [atPile,old,left]
  have cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [atPile,new,left] <;> grind

theorem newLeft (ht : u ∈ tips l G) :
    (pile (left l) (graph l G) (.inr u)).card = 2 := by
  rw [newStar ht,card_pair]
  simp

theorem newRight (r : E → V) (ht : u ∈ tips l G) :
    (pile (right r) (graph l G) (.inr u)).card = 3 := by
  have same : pile (right r) (graph l G) (.inr u) =
      {.inr (u,0),.inr (u,1),.inr (u,2)} := by
    ext e
    rcases e with e|⟨v,b⟩
    · simp [atPile,old,right]
    have cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [atPile,new,right] <;> grind
  rw [same,card_insert_of_notMem (by simp),card_pair (by simp)]

theorem full (z : Shape l r G) (hu : u ∈ G.image l) :
    (pile (left l) (graph l G) (.inl u)).card = 3 := by
  rw [leftOld]
  rcases z.tip_or hu with ht|hc
  · rw [ite_eq_left ht,(tipMem.mp ht).2]
  rw [ite_eq_right (coreNotTip hc),(coreMem.mp hc).2]

theorem oldCore (z : Shape l r G) (hu : u ∈ G.image l) :
    Sum.inl u ∈ core (left l) (graph l G) :=
  coreMem.mpr ⟨by rw [imgLeft]; exact inl_mem_disjSum.mpr hu,full z hu⟩

theorem isTip (ht : u ∈ tips l G) : Sum.inr u ∈ tips (left l) (graph l G) :=
  tipMem.mpr ⟨by rw [imgLeft]; exact inr_mem_disjSum.mpr ht,newLeft ht⟩

theorem tipsEq (z : Shape l r G) :
    tips (left l) (graph l G) = (tips l G).image (Sum.inr : U → U ⊕ U) := by
  ext v
  cases v with
  | inl u =>
    constructor
    · intro ht
      have hv := (tipMem.mp ht).1
      rw [imgLeft,inl_mem_disjSum] at hv
      exact (coreNotTip (oldCore z hv) ht).elim
    simp
  | inr u =>
    simp only [mem_image,Sum.inr.injEq,exists_eq_right]
    exact ⟨fun h => inr_mem_disjSum.mp (by rw [← imgLeft]; exact (tipMem.mp h).1),isTip⟩

theorem newNear (r : E → V) (ht : u ∈ tips l G) :
    near (left l) (right r) (graph l G) {.inr u} ⊆ {.inr u} := by
  intro x hx
  obtain ⟨e,he,le,rfl⟩ := nearMem.mp hx
  have hit := atPile.mpr ⟨he,mem_singleton.mp le⟩
  rw [newStar ht,mem_insert,mem_singleton] at hit
  rcases hit with h|h <;> rw [h] <;> exact mem_singleton_self _

end Pad

#print axioms Pad.tipsEq

end
end LECC.Splice

