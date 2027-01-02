import LECC_ROOT_UNIQUE
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/- Transfer at a segment between vertices recorded in round one.
   I includes the next segment edge j and any unanchored side branches.
   This imports the finite Hall argument, not a graph-level hypothesis. -/
namespace LECC.CycleSegment
open Finset LECC.Single
open scoped Classical
variable {I C : Type} [DecidableEq I] [DecidableEq C]

section Local
variable {P : Finset C} {D : I → Finset C} {b x y : I → C}
    {j : I} {u v : C}

def plus (D : I → Finset C) (j : I) (z : C) (i : I) :=
  if i = j then insert z (D i) else D i

theorem extend_row (h : MatchAt D u x) (j : I) (z : C) :
    MatchAt (plus D j z) u x := by
  refine ⟨h.1,fun i => ⟨?_,(h.2 i).2⟩⟩
  by_cases eq : i = j
  · exact (by simp [plus,eq,(h.2 j).1])
  · simpa [plus,eq] using (h.2 i).1

/-- In the forward direction the extra option is unreachable from
    the prefix. In the reverse direction it was in the menu already. -/
def Gate (P : Finset C) (D : I → Finset C) (b : I → C) (j : I) : Prop :=
  b j ∈ D j ∨ ∀ c ∈ P, ∀ w, MatchAt (plus D j (b j)) c w → w j ≠ b j

theorem safe_plus (s : ∀ c ∈ P, Sealed D b c) (gate : Gate P D b j) :
    ∀ c ∈ P, Sealed (plus D j (b j)) b c := by
  intro c hc w hw
  apply s c hc w
  refine ⟨hw.1,fun i => ⟨?_,(hw.2 i).2⟩⟩
  have hi := (hw.2 i).1
  by_cases eq : i = j
  · subst i
    have step : w j = b j ∨ w j ∈ D j := by simpa [plus] using hi
    rcases step with same|ok
    · rcases gate with yes|no
      · rwa [same]
      · exact (no c hc w hw same).elim
    · exact ok
  · simpa [plus,eq] using hi

/-- A branch colour can be copied to the comparison solution if its
    only possible blockers, at this joint, actually do not use it. -/
def Blocked (j : I) (b x : I → C) (right : C) : Prop :=
  ∀ i, i ≠ j → (∀ t, x i ≠ b t) → x i = right

theorem joint [Finite I]
    (s : ∀ c ∈ P, Sealed D b c) (gate : Gate P D b j)
    (inj : Function.Injective b) (old : ∀ i, i ≠ j → b i ∈ D i)
    (hu : u ∈ P) (hv : v ∈ P)
    (hx : MatchAt D u x) (hy : MatchAt D v y)
    {right : C} (bx : Blocked j b x right) (by' : Blocked j b y right) :
    u = v ∧ ∀ i, i ≠ j → x i = y i := by
  haveI : Nonempty I := ⟨j⟩
  have hb (i : I) : b i ∈ plus D j (b j) i := by
    by_cases eq : i = j
    · simp [plus,eq]
    · simpa [plus,eq] using old i eq
  have se := safe_plus s gate
  have x' := extend_row hx j (b j)
  have y' := extend_row hy j (b j)
  have eq := incoming y' inj hb (se v hv) (se u hu)
  subst v
  refine ⟨rfl,?_⟩
  intro i ne
  by_contra diff
  have a := bx i ne (outside x' y' inj hb (se u hu) diff)
  have d := by' i ne (outside y' x' inj hb (se u hu) (Ne.symm diff))
  exact diff (a.trans d.symm)
end Local

section Scan
variable {n : ℕ} {p : ℕ → Prop}

def Step (n : ℕ) (p : ℕ → Prop) : Prop :=
  ∀ i, i < n → p i → p (i+1)

def Change (n : ℕ) (p : ℕ → Prop) (i : ℕ) : Prop :=
  i < n ∧ ¬p i ∧ p (i+1)

theorem forward (h : Step n p) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n)
    (start : p i) : p j := by
  induction j, ij using Nat.le_induction with
  | base => exact start
  | succ t _ ih => exact h _ jn (ih (by omega))

theorem uniqueChange (h : Step n p) {i j : ℕ}
    (xi : Change n p i) (xj : Change n p j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (xj.2.1 (forward h lt (Nat.le_of_lt xj.1) xi.2.2)).elim
  · exact eq
  · exact (xi.2.1 (forward h gt (Nat.le_of_lt xi.1) xj.2.2)).elim

/-- E i says the i-th edge agrees between two left witnesses.
    F i includes agreement on every branch at joint i. -/
theorem readSegment {E F : ℕ → Prop}
    (first : E 0) (last : E n)
    (left : ∀ i, i < n → ¬ p (i+1) → E i ∧ F i)
    (right : ∀ i, i < n → p i → E (i+1) ∧ F i)
    (recorded : ∀ i, Change n p i → E i ∧ E (i+1) ∧ F i) :
    (∀ i, i ≤ n → E i) ∧ (∀ i, i < n → F i) := by
  constructor
  · intro i hi
    by_cases le : i = 0
    · rwa [le]
    by_cases ri : i = n
    · rwa [ri]
    have ilt : i < n := by omega
    by_cases q : p (i+1)
    · by_cases r : p i
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero le
        by_cases prev : p j
        · exact (right j (by omega) prev).1
        · exact (recorded j ⟨by omega,prev,r⟩).2.1
      · exact (recorded i ⟨ilt,r,q⟩).1
    · exact (left i ilt q).1
  · intro i hi
    by_cases q : p (i+1)
    · by_cases r : p i
      · exact (right i hi r).2
      · exact (recorded i ⟨hi,r,q⟩).2.2
    · exact (left i hi q).2

theorem cap2 {b q μ : ℕ} (deg : b ≤ 2 * μ) (segs : q ≤ b + μ) :
    b + q ≤ 5 * μ := by omega

theorem capMany {b q μ p : ℕ} (deg : b + 2 ≤ 2 * μ + p)
    (segs : q + 1 = μ + b + p) :
    b + q + 5 ≤ 5 * μ + 3 * p := by omega
end Scan

section Rows
variable {S U V : Type} [Fintype S] [Fintype U] [Fintype V]

/-- The second record may depend on the first. No path-length
    factor occurs once a unique joint is selected from the first record. -/
theorem twoRounds (A : S → U) (B : S → V)
    (readback : ∀ s t, A s = A t → B s = B t → s = t)
    {k b q : ℕ}
    (one : Fintype.card U ≤ (k-1) ^ (k*b))
    (two : Fintype.card V ≤ (k-1) ^ (k*q)) :
    Fintype.card S ≤ (k-1) ^ (k*(b+q)) := by
  let m := fun s => (A s,B s)
  have inj : Function.Injective m := by
    intro s t e
    exact readback s t (congrArg Prod.fst e) (congrArg Prod.snd e)
  have le := Fintype.card_le_of_injective m inj
  rw [Fintype.card_prod] at le
  rw [Nat.mul_add,Nat.pow_add]
  exact le.trans (Nat.mul_le_mul one two)
end Rows

end LECC.CycleSegment

#print axioms LECC.CycleSegment.safe_plus
#print axioms LECC.CycleSegment.joint
#print axioms LECC.CycleSegment.forward
#print axioms LECC.CycleSegment.uniqueChange
#print axioms LECC.CycleSegment.readSegment
#print axioms LECC.CycleSegment.cap2
#print axioms LECC.CycleSegment.capMany
#print axioms LECC.CycleSegment.twoRounds
