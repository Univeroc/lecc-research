import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Finite
import DIRECT_HALL_FINISH
namespace LECC.TwinLayout
open Finset
open scoped Classical
theorem localHall {I Z : Type} [Fintype I] [DecidableEq Z] (A : I → Finset Z)
    (m : ℕ) (pos : 0 < m) (wide : ∀ i, m ≤ (A i).card)
    (thin : ∀ z, (univ.filter fun i => z ∈ A i).card ≤ m)
    (s : Finset I) : s.card ≤ (s.biUnion A).card := by
  let t := s.biUnion A
  have eq (i : I) (hi : i ∈ s) : t.filter (fun z => z ∈ A i) = A i := by
    ext z
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    s.card * m = ∑ _i ∈ s, m := by simp
    _ ≤ ∑ i ∈ s, ∑ z ∈ t, if z ∈ A i then 1 else (0 : ℕ) := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,eq i hi]
      simpa using wide i
    _ = ∑ z ∈ t, ∑ i ∈ s, if z ∈ A i then 1 else (0 : ℕ) := sum_comm
    _ ≤ ∑ _z ∈ t, m := by
      apply sum_le_sum
      intro z _
      rw [← sum_filter]
      simpa using (card_le_card (filter_subset_filter (fun i => z ∈ A i) (subset_univ s))).trans (thin z)
    _ = t.card * m := by simp
#print axioms localHall
open General TwinJoin
theorem localFinish {V E I : Type} [Fintype E] [Fintype I]
    (g : E → Sym2 V) (L : E → Finset ℕ) (P : E → Prop)
    (ind : ∀ e f, P e → P f → ¬ Adj g e f)
    (d : Rest P → Bool) (color : ∀ x y : Rest P, Adj g x.val y.val → d x ≠ d y)
    (k : ℕ) (size : ∀ e, P e → k < (L e).card)
    (slots : I → Finset (E × Fin k)) (val : I → E → ℕ)
    (m : ℕ) (pos : 0 < m) (wide : ∀ i, m ≤ (slots i).card) (thin : ∀ z, (univ.filter fun i => z ∈ slots i).card ≤ m)
    (used : ∀ i z, z ∈ slots i → P z.1)
    (cover : ∀ c, PrefixOK g L P c → ∀ Q b, Forced g L P c Q b →
      ∀ x : Rest Q, ¬ (D g L Q b x).Nonempty →
      ∃ i, ∀ z ∈ slots i, c z.1 = val i z.1) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  exact hallFinish g L P ind d color k size slots val (localHall slots m pos wide thin) used cover
#print axioms localFinish
end LECC.TwinLayout
