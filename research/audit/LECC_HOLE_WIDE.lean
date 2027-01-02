import LECC_HOLE_DEEP

/-! # List restrictions that remain in force far from the starting defects -/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s c d p q : E → ℕ} {B : Finset (V × ℕ)} {k a b r : ℕ}
  {A R S T U W X F : Finset E} {i j e f z : E}

variable {P : E → Finset ℕ}

theorem constrainedRow (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k)
    (hr : r < k) (a : ℕ) (allow : ∀ i, P i ⊆ L i)
    (off : ∀ i, s i ≠ r → k-1 ≤ ((P i).erase a).card)
    (no : ¬∃ T A, DeepScreen g P P a (rowSet s r) T A) :
    Sol g L := by
  let U := {i // s i ≠ r}
  let row (i : U) := if s i.val = k - 1 then r else s i.val
  have small (i : U) : row i < k - 1 := by
    have := i.property
    have := bd i.val
    unfold row
    split <;> omega
  have good : Proper (fun i : U => g i.val) row := by
    intro i j ij eq
    have ni := i.property
    have nj := j.property
    apply ok i j ⟨fun h => ij.1 (Subtype.ext h),ij.2⟩
    unfold row at eq
    split at eq <;> split at eq <;> omega
  have some (i : U) : ∃ Q : Finset ℕ, Q ⊆ (P i.val).erase a ∧ Q.card = k-1 :=
    exists_subset_card_eq (off _ i.property)
  choose Q sub n using some
  obtain ⟨d,pr,fit⟩ := low V U (fun i => g i.val) (fun i => nl i.val) row good small Q n
  have use (i : U) := mem_erase.mp (sub i (fit i))
  let p (i : E) := if h : s i ≠ r then d ⟨i,h⟩ else a
  have hp : Proper g p := by
    intro i j ij
    unfold p
    split <;> split
    · exact pr _ _ ⟨fun h => ij.1 (congrArg Subtype.val h),ij.2⟩
    · exact (use _).1
    · exact (use _).1.symm
    exact False.elim (ok _ _ ij (by grind))
  have mark (i) (hi : i ∈ faults P p) : s i = r ∧ p i = a := by
    by_cases h : s i ≠ r
    · exact False.elim (memFaults.mp hi (by
        simp only [p,dite_eq_left h]
        exact (use ⟨i,h⟩).2))
    exact ⟨not_not.mp h,dite_eq_right h⟩
  by_contra bad
  have badP : ¬Sol g P := fun ⟨z,w,t⟩ => bad ⟨z,w,fun i => allow _ (t i)⟩
  obtain ⟨T,c,K⟩ := chooseBest hp (fun i hi => (mark i hi).2)
  apply no
  refine ⟨T,_,K.deepScreen (fun i hi => (mark i hi).2) badP
    (fun i hi => mem_filter.mpr ⟨mem_univ _,(mark i (K.sub hi)).1⟩) ?_⟩
  intro i hi j ij
  apply K.fit
  intro hj
  exact hp _ _ ij ((mark _ (K.sub hi)).2.trans (mark _ (K.sub hj)).2.symm)

def restrictRow (L : E → Finset ℕ) (s : E → ℕ) (r a : ℕ) (q : E → ℕ) (i : E) :=
  if s i = r ∨ a ∈ L i then L i else (L i).erase (q i)

theorem wideRow (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) (q : E → ℕ)
    (no : ¬∃ T A, DeepScreen g (restrictRow L s r a q)
      (restrictRow L s r a q) a (rowSet s r) T A) : Sol g L := by
  refine constrainedRow low nl ok bd hr a ?_ ?_ no
  · intro i
    unfold restrictRow
    split
    · exact Subset.rfl
    exact erase_subset ..
  intro i off
  have co (x : ℕ) : k-1 ≤ ((L i).erase x).card := by
    by_cases hi : x ∈ L i
    · rw [card_erase_of_mem hi,sz]
    rw [erase_eq_of_notMem hi,sz]
    omega
  by_cases m : a ∈ L i
  · rw [restrictRow,ite_eq_left (Or.inr m)]
    exact co _
  rw [restrictRow,ite_eq_right (not_or.mpr ⟨off,m⟩),
    erase_eq_of_notMem (fun h => m (mem_erase.mp h).2)]
  exact co _

theorem threeWideRow (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < 3) (sz : ∀ i, (L i).card = 3)
    (hr : r < 3) (a : ℕ) (q : E → ℕ)
    (no : ¬∃ T A, DeepScreen g (restrictRow L s r a q)
      (restrictRow L s r a q) a (rowSet s r) T A) : Sol g L :=
  wideRow (LECC.PaletteBlocks.smallDegree _ (by decide)) nl ok bd sz hr a q no

#print axioms constrainedRow
#print axioms wideRow
#print axioms threeWideRow

end
end LECC.Hole.Junction
