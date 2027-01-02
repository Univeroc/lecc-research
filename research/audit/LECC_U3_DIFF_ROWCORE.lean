import LECC_U3_DIFF_PARTIAL

/-! Joint component criterion and strict reduction. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

open U3DiffOverlap.Rectangle
variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L D : Lists n}
    {b : Row n} {i : Col n} {M N H : Finset (Row n)} {y : Row n → Word n}
    {E : Col n → Finset ℕ}

variable {B : Finset (Row n)}

def All (L : Lists n) := ∀ B, Component L B → Mixed.Config L B ∨ Fixed L B

theorem All.pack (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L)
    (ne : N.Nonempty) (out : Apart L N Nᶜ) : ∃ E m, Local L N E m := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases split : Split L N
    · obtain ⟨B,D,left,right,disj,eq,inside⟩ := split
      have rev := (union_comm D B).trans eq
      obtain ⟨E,m,l⟩ := ih _ (smaller_left right disj.symm rev) left (out.inherit eq inside)
      obtain ⟨F,p,r⟩ := ih _ (smaller_left left disj eq) right (out.inherit rev inside.reverse)
      rw [← eq]
      exact ⟨_,_,l.join r disj inside⟩
    rcases ok _ ⟨ne,out,split⟩ with mix|fixed
    · exact mix.rule hn size
    exact localRule hn size fixed

theorem All.full (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L) :
    ∃ E m, Local L univ E m := by
  refine ok.pack hn size ⟨⟨0,by omega⟩,mem_univ _⟩ ?_
  intro b mb r mr
  exact (mem_compl.mp mr (mem_univ _)).elim

theorem All.uniform (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (names F y).card → Extends L y := by
  obtain ⟨E,m,h⟩ := ok.full hn size
  exact h.uniform


def Changes (L : Lists n) (B : Finset (Row n)) :=
  ∃ b ∈ B, ∃ d ∈ B, b ≠ d ∧ ∃ i j,
    L (b,i) ∩ L (d,i) ≠ L (b,j) ∩ L (d,j)

variable {G V : Type} [Fintype G] {g : G → Sym2 V} {s : G → ℕ}

theorem All.embedded (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e := by
  obtain ⟨E,m,rule⟩ := ok.full hn size
  have le := rule.size
  rw [card_univ,Fintype.card_fin] at le
  exact rule.seed.embedded le rule.width (by omega) H ord bd nl smaller A sz inc

theorem hard_component (k : 16 ≤ n+1) (size : Normalize.lengths L)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t))
    (bad : ¬ ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e) :
    ∃ B, Mixed.Hard L B ∧ Changes L B := by
  have no : ¬ All L := fun h =>
    bad (h.embedded (by omega) size H ord bd nl smaller A sz inc)
  unfold All at no
  push Not at no
  obtain ⟨B,comp,fail⟩ := no
  refine ⟨B,Mixed.forced k comp fail.1,?_⟩
  have change : ¬ Fixed L B := fail.2
  unfold Fixed at change
  push Not at change
  exact change

#print axioms All.pack
#print axioms All.uniform
#print axioms All.embedded
#print axioms hard_component


end U3DiffPrivate.RowCore
end
