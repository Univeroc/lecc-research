import LECC_U3_DIFF_PREPARE

/-!
# A failed extension forces a common long intersection
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {p j : Row n → Col n} {q b : Row n} {c z : Col n}
    {L : Lists n} {x : Word n} {α : Word n} {θ : Row n → ℕ}

namespace Prepare
variable (a : Prepare q p L x b c j θ α)

include a

theorem full_q : n < (a.B (q,c)).card := by
  rw [a.at_q,a.h.size]
  omega

theorem outside (bad : ¬ Extends L x) (out : z ∉ special q p L x) :
    Residue L x (b,z) = Residue L x (b,p b) := by
  apply eq_of_subset_of_card_le _ ((a.h.exactD a.sel.mb).le.trans (a.h.sizeD x _))
  intro κ hit
  by_contra no
  obtain ⟨u,plan,top⟩ := a.sel.shape.single out
  have mem := a.sel.shape.outside b (.inr (.inr rfl)) z out
  have fit : plan.Fine a.B := plan.blocked a.margin (.inl a.bonus)
  have whereκ : κ ∈ a.B (b,z) := by
    rw [a.original a.sel.shape.br (a.same_z out)]
    exact hit
  have diff : z ≠ c := fun eq => out (eq.symm ▸ a.sel.special)
  exact bad (a.finish no (plan.demand fit a.full_q mem top whereκ (.inl diff)))

theorem force (bad : ¬ Extends L x) (out : z ∉ special q p L x)
    {κ : ℕ} (hit : κ ∈ L (b,c)) (no : κ ∉ Residue L x (b,p b)) :
    κ ∈ L (q,c) ∧ Residue L x (q,z) = (L (q,c)).erase κ := by
  obtain ⟨u,plan,bc,qz⟩ := a.sel.shape.double out
  have fit : plan.Fine a.B := plan.blocked a.margin (.inl a.bonus)
  have whereκ : κ ∈ a.B (b,c) := by rw [a.at_b]; exact hit
  have hz := a.sel.shape.outside q (.inr (.inl rfl)) z out
  have mq : κ ∈ L (q,c) := by
    by_contra miss
    have away : κ ∉ a.B (q,c) := by rw [a.at_q]; exact miss
    exact bad (a.finish no (plan.demand fit a.full_q a.sel.shape.bc bc whereκ (.inr away)))
  refine ⟨mq,eq_of_subset_of_card_le ?_ ?_⟩
  · intro φ inD
    by_contra away
    have whereφ : φ ∈ a.B (q,z) := by
      rw [a.original a.sel.shape.qr (a.same_z out)]
      exact inD
    have free : φ ∉ (a.B (q,c)).erase κ := by rw [a.at_q]; exact away
    exact bad (a.finish no (plan.defend_demand fit a.full_q a.sel.shape.bc bc whereκ
      hz qz whereφ free))
  rw [card_erase_of_mem mq,a.h.size]
  exact a.h.sizeD x _

#print axioms outside
#print axioms force
end Prepare

def Core (L : Lists n) (b : Row n) (W : Finset ℕ) : Prop :=
  W.card = n ∧ ∀ i, W ⊆ L (b,i)

namespace Almost
variable (h : Almost q p L)
include h

theorem many (clear : Clear L x) (bad : ¬ Extends L x) :
    1 < (active q p L x).card := by
  by_contra! le
  by_cases one : (active q p L x).card = 1
  · obtain ⟨b,eq⟩ := card_eq_one.mp one
    exact bad (h.singleton clear eq)
  exact bad (h.none clear (card_eq_zero.mp (by omega)))

omit h in
theorem empty_column (p : Row n → Col n) (q : Row n) (L : Lists n) (x : Word n) :
    ∃ z, z ∉ special q p L x := by
  have le : (special q p L x).card ≤ n :=
    card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  by_contra! all
  have eq := eq_univ_of_forall all
  rw [eq,card_univ,Fintype.card_fin] at le
  omega

theorem spare_column (many : 1 < (active q p L x).card) (b : Row n) :
    ∃ c ∈ special q p L x, c ≠ p b := by
  have big : 1 < (special q p L x).card := by
    unfold special
    rw [card_image_of_injOn (h.inj x)]
    exact many
  exact exists_mem_ne big (p b)

theorem spare_row (many : 1 < (active q p L x).card)
    (c : Col n) : ∃ b ∈ active q p L x, c ≠ p b := by
  obtain ⟨v,mv,ne⟩ := exists_mem_ne (show 1 < (special q p L x).card by
    unfold special
    rw [card_image_of_injOn (h.inj x)]
    exact many) c
  obtain ⟨b,mb,rfl⟩ := mem_image.mp mv
  exact ⟨b,mb,ne.symm⟩

theorem both (bad : ¬ Extends L x) (out : z ∉ special q p L x)
    (mb : b ∈ active q p L x) (mc : c ∈ special q p L x) (diff : c ≠ p b) :
    Residue L x (b,z) = Residue L x (b,p b) ∧
    (Residue L x (q,z)).card = n ∧
    Residue L x (q,z) ⊆ L (q,c) ∧ Residue L x (b,p b) ⊆ L (b,c) := by
  obtain ⟨j,θ,α,a⟩ := h.prepare mb mc diff
  have more : (Residue L x (b,p b)).card < (L (b,c)).card := by
    rw [h.exactD mb,h.size]
    omega
  obtain ⟨κ,hit,no⟩ := exists_mem_notMem_of_card_lt_card more
  obtain ⟨whereκ,eq⟩ := a.force bad out hit no
  refine ⟨a.outside bad out,?_,?_,?_⟩
  · rw [eq,card_erase_of_mem whereκ,h.size]
    rfl
  · rw [eq]; exact erase_subset _ _
  have sub : (L (b,c)).erase κ ⊆ Residue L x (b,p b) := by
    intro φ m
    obtain ⟨ne,mem⟩ := mem_erase.mp m
    by_contra away
    obtain ⟨whereφ,eqφ⟩ := a.force bad out mem away
    have yes : φ ∈ Residue L x (q,z) := by
      rw [eq]
      exact mem_erase.mpr ⟨ne,whereφ⟩
    exact notMem_erase _ _ (eqφ ▸ yes)
  have eqb : (L (b,c)).erase κ = Residue L x (b,p b) := by
    apply eq_of_subset_of_card_le sub
    rw [h.exactD mb,card_erase_of_mem hit,h.size]
    exact le_rfl
  rw [← eqb]
  exact erase_subset _ _


theorem same_q (bad : ¬ Extends L x) (many : 1 < (active q p L x).card)
    (out : z ∉ special q p L x) {i} (off : i ∉ special q p L x) :
    Residue L x (q,i) = Residue L x (q,z) := by
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < (active q p L x).card by omega)
  obtain ⟨c,mc,diff⟩ := h.spare_column many b
  obtain ⟨j,θ,α,a⟩ := h.prepare mb mc diff
  have more : (Residue L x (b,p b)).card < (L (b,c)).card := by
    rw [h.exactD mb,h.size]
    omega
  obtain ⟨κ,hit,no⟩ := exists_mem_notMem_of_card_lt_card more
  exact (a.force bad off hit no).2.trans (a.force bad out hit no).2.symm

theorem core_q (bad : ¬ Extends L x) (many : 1 < (active q p L x).card)
    (out : z ∉ special q p L x) :
    Core L q (Residue L x (q,z)) := by
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < (active q p L x).card by omega)
  obtain ⟨c,mc,diff⟩ := h.spare_column many b
  refine ⟨(h.both bad out mb mc diff).2.1,?_⟩
  intro i
  by_cases mi : i ∈ special q p L x
  · obtain ⟨r,mr,ne⟩ := h.spare_row many i
    exact (h.both bad out mr mi ne).2.2.1
  rw [← h.same_q bad many out mi]
  exact erase_subset _ _

theorem core_b (bad : ¬ Extends L x) (many : 1 < (active q p L x).card)
    (out : z ∉ special q p L x) (mb : b ∈ active q p L x) :
    Core L b (Residue L x (b,z)) ∧ Residue L x (b,p b) = Residue L x (b,z) := by
  obtain ⟨c,mc,diff⟩ := h.spare_column many b
  have eq := (h.both bad out mb mc diff).1
  rw [eq]
  refine ⟨⟨h.exactD mb,?_⟩,rfl⟩
  intro i
  by_cases mi : i ∈ special q p L x
  · by_cases ne : i = p b
    · rw [ne]
      exact erase_subset _ _
    exact (h.both bad out mb mi ne).2.2.2
  rw [← (h.both bad mi mb mc diff).1]
  exact erase_subset _ _

/-- For every column i there is a row with a common n-element core.
Both coordinates i and z of its fault word agree with the given query. -/
theorem pair (bad : ¬ Extends L x) (many : 1 < (active q p L x).card)
    (out : z ∉ special q p L x) (i : Col n) :
    ∃ r, Core L r (Residue L x (r,z)) ∧
      Residue L x (r,i) = Residue L x (r,z) := by
  by_cases mi : i ∈ special q p L x
  · obtain ⟨b,mb,rfl⟩ := mem_image.mp mi
    exact ⟨b,h.core_b bad many out mb⟩
  exact ⟨q,h.core_q bad many out,h.same_q bad many out mi⟩

#print axioms both
#print axioms core_b
#print axioms core_q
#print axioms pair
end Almost
end U3DiffPrivate
end
