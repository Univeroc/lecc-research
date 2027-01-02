import LECC_HOLE_ARMPLAN

/-! # Keeping the matched edge of a terminal as an open end -/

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


def spare (l : E → U) (G N : Finset E) := G.filter fun e => e ∉ N ∨ l e ∈ tips l G

theorem spareMem : i ∈ spare l G N ↔ i ∈ G ∧ (i ∉ N ∨ l i ∈ tips l G) := mem_filter

def held (l : E → U) (G N : Finset E) := N.filter fun e => l e ∈ tips l G

theorem heldMem : i ∈ held l G N ↔ i ∈ N ∧ l i ∈ tips l G := mem_filter

structure Reserve (l : E → U) (r : E → V) (G N : Finset E)
    (Q : U → Prop) (H : Finset V) : Prop where
  shape : Shape l r G
  sub : N ⊆ G
  high : H ⊆ G.image r
  left : ∀ v ∈ G.image l, (pile l N v).card = if v ∈ core l G ∨ Q v then 1 else 0
  right : ∀ v ∈ G.image r, (pile r N v).card = if v ∈ H then 0 else 1

theorem Plan.reserve (d : Plan l r G N u Q H₀) : Reserve l r G N Q H₀ :=
  ⟨d.shape,d.sub,d.high,d.left,d.right⟩

namespace Reserve
variable (b' : Reserve l r G N Q H₀)
include b'

theorem asked (hi : i ∈ N) : l i ∈ core l G ∨ Q (l i) := by
  have c := card_pos.mpr (show (pile l N (l i)).Nonempty from ⟨i,atPile.mpr ⟨hi,rfl⟩⟩)
  rw [b'.left _ (inImage l (b'.sub hi))] at c
  split at c
  · assumption
  exact False.elim (Nat.lt_irrefl _ c)

theorem one (hi : i ∈ N) (hj : j ∈ N) (eq : l i = l j) : i = j := by
  have cnt := b'.left _ (inImage l (b'.sub hi))
  rw [ite_eq_left (b'.asked hi)] at cnt
  exact card_le_one.mp cnt.le _ (atPile.mpr ⟨hi,rfl⟩) _ (atPile.mpr ⟨hj,eq.symm⟩)

theorem oneR (hi : i ∈ N) (hj : j ∈ N) (eq : r i = r j) : i = j := by
  have cnt := b'.right _ (inImage r (b'.sub hi))
  have c : (pile r N (r i)).card ≤ 1 := by split at cnt <;> omega
  exact card_le_one.mp c _ (atPile.mpr ⟨hi,rfl⟩) _ (atPile.mpr ⟨hj,eq.symm⟩)

theorem off (hi : i ∈ N) : r i ∉ H₀ := by
  intro h
  have c := card_pos.mpr (show (pile r N (r i)).Nonempty from ⟨i,atPile.mpr ⟨hi,rfl⟩⟩)
  rw [b'.right _ (inImage r (b'.sub hi)),ite_eq_left h] at c
  exact Nat.lt_irrefl _ c

theorem tip (hv : v ∈ tips l G) (yes : Q v) : ∃ i ∈ held l G N, l i = v := by
  have cnt := b'.left v (tipMem.mp hv).1
  rw [ite_eq_left (.inr yes)] at cnt
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pile l N v).card by omega)
  obtain ⟨ni,eq⟩ := atPile.mp hi
  exact ⟨i,heldMem.mpr ⟨ni,eq.symm ▸ hv⟩,eq⟩

theorem holdSub : held l G N ⊆ spare l G N := by
  intro i hi
  obtain ⟨ni,ti⟩ := heldMem.mp hi
  exact spareMem.mpr ⟨b'.sub ni,.inr ti⟩

theorem twice : Twins l (spare l G N) := by
  intro i hi
  have hv := inImage l (spareMem.mp hi).1
  rcases b'.shape.tip_or hv with ht|hc
  · have same : pile l (spare l G N) (l i) = pile l G (l i) := by
      apply Subset.antisymm (pileSub _ _ (filter_subset ..))
      intro e he
      obtain ⟨ge,eq⟩ := atPile.mp he
      exact atPile.mpr ⟨spareMem.mpr ⟨ge,.inr (eq.symm ▸ ht)⟩,eq⟩
    rw [same,(tipMem.mp ht).2]
  have same : pile l (spare l G N) (l i) = pile l (G \ N) (l i) := by
    ext e
    simp only [atPile,spareMem,mem_sdiff]
    have n := coreNotTip hc
    grind
  have cnt := pileSubCount l (l i) b'.sub
  rw [b'.left _ hv,ite_eq_left (.inl hc),(coreMem.mp hc).2,← same] at cnt
  omega

end Reserve

theorem freeRest (l : E → U) (G N : Finset E) :
    spare l G N \ held l G N = G \ N := by
  ext e
  simp only [mem_sdiff,spareMem,heldMem]
  grind

#print axioms Reserve.twice

end
end LECC.Splice

