import PaletteBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Connected sets inside graphs of line degree at most two -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

def Closed (g : E → Sym2 V) (H P : Finset E) : Prop :=
  ∀ i ∈ P, ∀ j ∈ H, Adj g i j → j ∈ P

def Linked (g : E → Sym2 V) (P : Finset E) : Prop :=
  ∀ X ⊆ P, X.Nonempty → Closed g P X → P ⊆ X

structure Part (g : E → Sym2 V) (H P : Finset E) : Prop where
  sub : P ⊆ H
  closed : Closed g H P
  linked : Linked g P

theorem partAt (hi : i ∈ H) : ∃ P, i ∈ P ∧ Part g H P := by
  let P := H.filter fun j => ∀ Y, i ∈ Y → Closed g H Y → j ∈ Y
  have ip : i ∈ P := mem_filter.mpr ⟨hi,fun Y h _ => h⟩
  have pc : Closed g H P := by
    intro x hx y hy xy
    exact mem_filter.mpr ⟨hy,fun Y it c => c _ ((mem_filter.mp hx).2 Y it c) _ hy xy⟩
  refine ⟨P,ip,filter_subset ..,pc,?_⟩
  intro X sub non cl j hj
  have ix : i ∈ X := by
    by_contra no
    have c : Closed g H (P \ X) := by
      intro x hx y hy xy
      obtain ⟨xp,nx⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨pc x xp y hy xy,fun yx => nx (cl y yx x xp (rev xy))⟩
    obtain ⟨z,hz⟩ := non
    exact (mem_sdiff.mp ((mem_filter.mp (sub hz)).2 _ (mem_sdiff.mpr ⟨ip,no⟩) c)).2 hz
  exact (mem_filter.mp hj).2 X ix fun x hx y hy xy =>
    cl x hx y (pc x (sub hx) y hy xy) xy

theorem Part.eq (p : Part g H P) (q : Part g H Q) (ip : i ∈ P) (iq : i ∈ Q) :
    P = Q := by
  have imp {A B} (x : Part g H A) (y : Part g H B) (ia : i ∈ A) (ib : i ∈ B) :
      A ⊆ B := by
    have h : A ⊆ A ∩ B := x.linked _ inter_subset_left ⟨i,mem_inter.mpr ⟨ia,ib⟩⟩
      fun j hj z hz jz => mem_inter.mpr ⟨hz,y.closed _ (mem_inter.mp hj).2 _ (x.sub hz) jz⟩
    exact h.trans inter_subset_right
  exact Subset.antisymm (imp p q ip iq) (imp q p iq ip)

def TreeBound (g : E → Sym2 V) (P : Finset E) : Prop :=
  2 * P.card ≤ 2 + ∑ i ∈ P, (nb g P i).card

theorem TreeBound.add (tree : TreeBound g P) (hi : i ∈ P) (nj : j ∉ P)
    (ij : Adj g i j) : TreeBound g (insert j P) := by
  have inc (x) (_ : x ∈ P) : (nb g P x).card + (if i = x then 1 else 0) ≤
      (nb g (insert j P) x).card := by
    have sub : nb g P x ⊆ nb g (insert j P) x := by
      intro z hz
      obtain ⟨zp,xz⟩ := mem_nb.mp hz
      exact mem_nb.mpr ⟨mem_insert_of_mem zp,xz⟩
    split
    next h =>
      subst x
      exact card_lt_card ⟨sub,fun back =>
        nj (mem_nb.mp (back (mem_nb.mpr ⟨mem_insert_self ..,ij⟩))).1⟩
    exact (Nat.add_zero _).le.trans (card_le_card sub)
  have gain := sum_le_sum inc
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi] at gain
  have pos : 0 < (nb g (insert j P) j).card :=
    card_pos.mpr ⟨i,mem_nb.mpr ⟨mem_insert_of_mem hi,rev ij⟩⟩
  unfold TreeBound at tree ⊢
  rw [card_insert_of_notMem nj,sum_insert nj]
  omega

theorem Linked.tree (con : Linked g P) : TreeBound g P := by
  by_cases ne : P.Nonempty
  · obtain ⟨i,hi⟩ := ne
    let V := P.powerset.filter fun X => i ∈ X ∧ TreeBound g X
    have h : {i} ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
      mem_singleton_self _,by simp [TreeBound]⟩
    obtain ⟨X,hx,max⟩ := exists_max_image V Finset.card ⟨_,h⟩
    obtain ⟨xp,ix,tree⟩ := mem_filter.mp hx
    rw [mem_powerset] at xp
    have cl : Closed g P X := by
      intro y hy z hz yz
      by_contra nz
      have v : insert z X ∈ V := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz xp),
        mem_insert_of_mem ix,tree.add hy nz yz⟩
      have le := max _ v
      rw [card_insert_of_notMem nz] at le
      omega
    exact Subset.antisymm xp (con _ xp ⟨i,ix⟩ cl) ▸ tree
  simp [TreeBound,not_nonempty_iff_eq_empty.mp ne]

theorem TreeBound.cost (tree : TreeBound g P) (w : E → ℕ)
    (bd : ∀ i ∈ P, (nb g P i).card + w i ≤ 2) : ∑ i ∈ P, w i ≤ 2 := by
  have s := sum_le_sum bd
  rw [sum_add_distrib,sum_const,smul_eq_mul] at s
  unfold TreeBound at tree
  omega

#print axioms partAt
#print axioms Linked.tree
#print axioms TreeBound.cost

end
end LECC.OmitRows
