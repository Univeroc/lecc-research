import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import LECC_PIN_PORT
open Finset
open scoped Classical
/- through and splitRows are adapted from LECC_STAR_SCREEN_PANEL.lean, lines 17-139.
   Lean 4.35 spellings and an independent namespace. -/
namespace LECC.SWStarK

section Decomposition
variable {R C J : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] [DecidableEq J]


/-- A regular bipartite multigraph admits a perfect matching through
    any prescribed edge. M counts parallel edges. -/
theorem through (M : R → C → ℕ) (s : ℕ) (pos : 0 < s)
    (size : Fintype.card R = Fintype.card C)
    (row : ∀ i, ∑ c, M i c = s) (col : ∀ c, ∑ i, M i c = s)
    (d : R) (z : C) (edge : 0 < M d z) :
    ∃ f : R → C, Function.Bijective f ∧ f d = z ∧ ∀ i, 0 < M i (f i) := by
  let A (i : R) : Finset C := if i = d then {z} else univ.filter (fun c => 0 < M i c)
  have hall (S : Finset R) : S.card ≤ (S.biUnion A).card := by
    let N := S.biUnion A
    have bound : (∑ i ∈ S, ∑ c ∈ N, M i c) ≤ N.card * s := by
      rw [sum_comm]
      refine le_trans (sum_le_sum fun c _ => ?_) (le_of_eq (sum_const_nat fun _ _ => rfl))
      exact (sum_le_sum_of_subset (f := fun i => M i c) (subset_univ S)).trans_eq (col c)
    have full (i : R) (hi : i ∈ S) (hne : i ≠ d) : ∑ c ∈ N, M i c = s := by
      rw [← row i]
      apply sum_subset (subset_univ _)
      intro c hc hno
      by_contra h
      apply hno
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      simp only [A,ite_eq_right hne]
      exact mem_filter.mpr ⟨hc,Nat.pos_of_ne_zero h⟩
    change S.card ≤ N.card
    by_contra h
    have bad : N.card < S.card := lt_of_not_ge h
    by_cases hd : d ∈ S
    · have hz : z ∈ N := mem_biUnion.mpr ⟨d,hd,by simp [A]⟩
      have keep : 0 < ∑ c ∈ N, M d c :=
        edge.trans_le (single_le_sum (fun c _ => Nat.zero_le (M d c)) hz)
      have eq : (∑ i ∈ S.erase d, ∑ c ∈ N, M i c) = (S.erase d).card * s :=
        sum_const_nat fun i hi => full i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      rw [← sum_erase_add S _ hd,eq,card_erase_of_mem hd] at bound
      have hle := Nat.mul_le_mul_right s (show N.card ≤ S.card - 1 by omega)
      omega
    · have eq : (∑ i ∈ S, ∑ c ∈ N, M i c) = S.card * s :=
        sum_const_nat fun i hi => full i hi (fun h => hd (h ▸ hi))
      rw [eq] at bound
      exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right bad pos)) bound
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have he : f d = z := by simpa only [A,ite_eq_left rfl,mem_singleton] using ha d
  refine ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,size⟩,he,?_⟩
  intro i
  by_cases hi : i = d
  · rwa [hi,he]
  · have := ha i
    simp only [A,ite_eq_right hi] at this
    exact (mem_filter.mp this).2

/-- The copy of the prescribed dummy row removed in each column is
    fixed in advance. Each real row has the specified multiplicities. -/
theorem splitRows (size : Fintype.card R = Fintype.card C)
    (d : R) (z : J → C) (S : Finset J) (M : R → C → ℕ)
    (row : ∀ i, ∑ c, M i c = S.card) (col : ∀ c, ∑ i, M i c = S.card)
    (dummy : ∀ c, M d c = ∑ j ∈ S, if z j = c then 1 else 0) :
    ∃ f : J → R → C, (∀ j ∈ S, Function.Bijective (f j) ∧ f j d = z j) ∧
      ∀ i c, M i c = ∑ j ∈ S, if f j i = c then 1 else 0 := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨fun j _ => z j,by simp,?_⟩
    intro i c
    simp only [sum_empty]
    have eq := row i
    rw [card_empty] at eq
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp eq c (mem_univ _)
  | @insert a S ha ih =>
    simp only [card_insert_of_notMem ha] at row col
    have edge : 0 < M d (z a) := by
      rw [dummy,sum_insert ha,ite_eq_left rfl]
      omega
    obtain ⟨g,hg,hfix,hpos⟩ :=
      through M (S.card+1) (Nat.succ_pos _) size row col d _ edge
    let W (i : R) (c : C) := if g i = c then (1:ℕ) else 0
    let B (i : R) (c : C) := M i c - W i c
    have sub (i : R) (c : C) : M i c = W i c + B i c := by
      refine (Nat.add_sub_of_le ?_).symm
      simp only [W]
      split
      · rename_i h
        subst c
        exact hpos i
      · exact Nat.zero_le _
    have rows (i : R) : ∑ c, B i c = S.card := by
      have eq := row i
      simp_rw [sub i] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ c, W i c = 1 := by simp [W]
      omega
    have cols (c : C) : ∑ i, B i c = S.card := by
      have eq := col c
      simp_rw [fun i => sub i c] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ i, W i c = 1 := by
        obtain ⟨j,rfl⟩ := hg.2 c
        simp [W, hg.1.eq_iff]
      omega
    have chosen (c : C) : B d c = ∑ j ∈ S, if z j = c then 1 else 0 := by
      have eq := dummy c
      rw [sub,sum_insert ha] at eq
      simp only [W,hfix] at eq
      exact Nat.add_left_cancel eq
    obtain ⟨f,hf,heq⟩ := ih B rows cols chosen
    let x (j : J) := if j = a then g else f j
    refine ⟨x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa only [x,ite_eq_left rfl] using And.intro hg hfix
      · have ne : j ≠ a := fun h => ha (h ▸ hj)
        simpa only [x,ite_eq_right ne] using hf j hj
    · intro i c
      rw [sub,heq,sum_insert ha,show x a = g by simp [x]]
      refine congrArg (W i c + ·) (sum_congr rfl ?_)
      intro j hj
      have ne : j ≠ a := fun h => ha (h ▸ hj)
      simp only [x,ite_eq_right ne]
end Decomposition
#print axioms through
#print axioms splitRows
end LECC.SWStarK
