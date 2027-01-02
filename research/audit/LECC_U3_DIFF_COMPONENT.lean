import LECC_U3_DIFF_ROWS

/-!
# Shrink an embedded rectangle whenever each row component is small
Two rows are adjacent when some pair of lists in the same column intersects.
Components are defined by absence of any internal or external separating cut.
-/
noncomputable section
namespace U3DiffPrivate
open Finset
open scoped Classical
namespace Profile

variable {n : ℕ} {L : Lists n} {B D N : Finset (Row n)}

def Split (L : Lists n) (N : Finset (Row n)) :=
  ∃ B D, B.Nonempty ∧ D.Nonempty ∧ Disjoint B D ∧
    B ∪ D = N ∧ Apart L B D

def Component (L : Lists n) (N : Finset (Row n)) :=
  N.Nonempty ∧ Apart L N Nᶜ ∧ ¬ Split L N

def Small (L : Lists n) :=
  ∀ N, Component L N → 15*(N.card-1) < 2*(n+1)

theorem Apart.reverse (h : Apart L B D) : Apart L D B :=
  fun r mr b mb i => (h b mb r mr i).symm

theorem Apart.inherit (out : Apart L N Nᶜ)
    (both : B ∪ D = N) (inside : Apart L B D) : Apart L B Bᶜ := by
  intro b mb r mr i
  by_cases hit : r ∈ D
  · exact inside _ mb _ hit i
  have bN := show b ∈ N by rw [← both]; exact mem_union.mpr (.inl mb)
  have rN : r ∈ Nᶜ := by
    apply mem_compl.mpr
    rw [← both]
    intro m
    exact (mem_union.mp m).elim (mem_compl.mp mr) hit
  exact out _ bN _ rN i

theorem smaller_left (left : B.Nonempty) (disj : Disjoint B D) (eq : B ∪ D = N) :
    D ⊂ N := by
  obtain ⟨b,mb⟩ := left
  rw [← eq]
  exact ⟨subset_union_right,fun rev =>
    disjoint_left.mp disj mb (rev (mem_union.mpr (.inl mb)))⟩

theorem Small.blocks (h : Small L) (size : Normalize.lengths L) (k : 8 ≤ n+1)
    (out : Apart L N Nᶜ) : Blocks L N := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases good : 15*(N.card-1) < 2*(n+1)
    · exact Demand.leaf size k good
    have ne : N.Nonempty := card_pos.mp (by omega)
    have split : Split L N := by
      by_contra none
      exact good (h N ⟨ne,out,none⟩)
    obtain ⟨B,D,left,right,disj,eq,inside⟩ := split
    have rev := (union_comm D B).trans eq
    have b := ih _ (smaller_left right disj.symm rev) (out.inherit eq inside)
    have d := ih _ (smaller_left left disj eq) (out.inherit rev inside.reverse)
    rw [← eq]
    exact .merge b d disj inside

theorem Small.full (h : Small L) (size : Normalize.lengths L) (k : 8 ≤ n+1) :
    Blocks L univ := by
  apply h.blocks size k
  intro b mb r mr
  exact (mem_compl.mp mr (mem_univ _)).elim

theorem Small.uniform (h : Small L) (size : Normalize.lengths L) (k : 8 ≤ n+1) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (U3DiffOverlap.Rectangle.names F y).card → Extends L y :=
  (h.full size k).uniform

theorem triples (size : Normalize.lengths L) (k : 16 ≤ n+1) (three : B.card = 3) :
    ∃ E m, Local L B E m := Demand.localRule size (by omega) (by omega)

theorem triple_components (size : Normalize.lengths L) (k : 16 ≤ n+1)
    (small : ∀ B, Component L B → B.card ≤ 3) : Blocks L univ := by
  have h : Small L := by
    intro B comp
    have le := small B comp
    omega
  exact h.full size (by omega)

variable {G V : Type} [Fintype G] {g : G → Sym2 V} {s : G → ℕ}

theorem Small.embedded (h : Small L) (size : Normalize.lengths L) (k : 8 ≤ n+1)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e :=
  (h.full size k).embedded (by omega) H ord bd nl smaller A sz inc

/-- A true component (connected, with no interaction across its boundary)
survives in every smallest bad instance and every choice of the k-sublists. -/
theorem large_component (size : Normalize.lengths L) (k : 8 ≤ n+1)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t))
    (bad : ¬ ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e) :
    ∃ B, Component L B ∧ 2*(n+1) ≤ 15*(B.card-1) := by
  have no : ¬ Small L := fun h =>
    bad (h.embedded size k H ord bd nl smaller A sz inc)
  unfold Small at no
  push Not at no
  exact no

#print axioms Small.blocks
#print axioms Small.uniform
#print axioms triples
#print axioms triple_components
#print axioms Small.embedded
#print axioms large_component

end Profile
end U3DiffPrivate
end
