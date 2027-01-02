import LECC_HOLE_FIFTY

/-! # The cost of changing a contact of a chain of even cycles

A slice records the colours on three edges. The entry may be the vacancy
in a damaged chain. All undamaged vertices use palette 1, 2, 3.
-/

open Finset
namespace LECC.Hole.Barrier

structure Slice where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq

def bitAt (t x : ℕ) : ℕ := if x = t then 1 else 0

def Slice.weight (p : Slice) (t : ℕ) :=
  bitAt t p.a + bitAt t p.b + bitAt t p.c

def GoodStar (x y z : ℕ) :=
  x ∈ ({1, 2, 3} : Finset ℕ) ∧ y ∈ ({1, 2, 3} : Finset ℕ) ∧
  z ∈ ({1, 2, 3} : Finset ℕ) ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

theorem starSum {t x y z : ℕ} (hc : t ∈ ({1, 2, 3} : Finset ℕ))
    (p : GoodStar x y z) : bitAt t x + bitAt t y + bitAt t z = 1 := by
  simp only [GoodStar,mem_insert,mem_singleton] at hc p
  unfold bitAt
  grind

def Square (x : ℕ) (q : Slice) :=
  ∃ u v w r, GoodStar x r u ∧ GoodStar q.a u v ∧ GoodStar q.b v w ∧ GoodStar q.c w r

def Hexagon (p q : Slice) :=
  ∃ u v w r s h, GoodStar p.a h u ∧ GoodStar q.a u v ∧ GoodStar p.b v w ∧
    GoodStar q.b w r ∧ GoodStar p.c r s ∧ GoodStar q.c s h

theorem square {t x : ℕ} {q : Slice} (hc : t ∈ ({1, 2, 3} : Finset ℕ))
    (H : Square x q) : q.weight t % 2 = bitAt t x % 2 := by
  obtain ⟨u,v,w,r,h₁,h₂,h₃,h₄⟩ := H
  have a := starSum hc h₁
  have b := starSum hc h₂
  have c := starSum hc h₃
  have d := starSum hc h₄
  unfold Slice.weight
  omega

theorem hexagon {t : ℕ} {p q : Slice} (hc : t ∈ ({1, 2, 3} : Finset ℕ))
    (H : Hexagon p q) : q.weight t % 2 = p.weight t % 2 := by
  obtain ⟨u,v,w,r,s,h,h₁,h₂,h₃,h₄,h₅,h₆⟩ := H
  have a := starSum hc h₁
  have b := starSum hc h₂
  have c := starSum hc h₃
  have d := starSum hc h₄
  have e := starSum hc h₅
  have f := starSum hc h₆
  unfold Slice.weight
  omega

structure Trace where
  entry : ℕ
  layers : ℕ → Slice

structure Intact (m : ℕ) (p : Trace) : Prop where
  start : Square p.entry (p.layers 0)
  extend : ∀ n, n < m → Hexagon (p.layers n) (p.layers (n+1))

variable {t m n : ℕ} {p q : Trace}

theorem Intact.parity (H : Intact m p) (hc : t ∈ ({1, 2, 3} : Finset ℕ))
    (hn : n ≤ m) : (p.layers n).weight t % 2 = bitAt t p.entry % 2 := by
  induction n with
  | zero => exact square hc H.start
  | succ n ih => exact (hexagon hc (H.extend n hn)).trans (ih (by omega))

theorem every (H : Intact m p) (J : Intact m q) (d : p.entry ≠ q.entry)
    (hn : n ≤ m) : p.layers n ≠ q.layers n := by
  obtain ⟨_,_,_,_,a,_⟩ := H.start
  have one := H.parity a.1 hn
  have zero := J.parity a.1 hn
  intro same
  rw [same] at one
  have clash := one.symm.trans zero
  simp [bitAt,Ne.symm d] at clash

/-- Record one changed exterior edge per changed layer, with no reuse. -/
structure LayerMap {E : Type} (m : ℕ) (D : Finset E) (p q : Trace) : Prop where
  first : Intact m p
  last : Intact m q
  witness : ∃ f : ℕ → E,
    (∀ i, i ≤ m → p.layers i ≠ q.layers i → f i ∈ D) ∧
    Set.InjOn f ↑(range (m+1))

variable {E : Type} {D : Finset E} {P Q : ℕ → Trace}

theorem LayerMap.large (R : LayerMap m D p q) (ne : p.entry ≠ q.entry) :
    m+1 ≤ D.card := by
  obtain ⟨f,ch,inj⟩ := R.witness
  rw [← card_range (m+1)]
  exact card_le_card_of_injOn f
    (fun i h => ch i (mem_range.mp h |> Nat.le_of_lt_succ)
      (every R.first R.last ne (mem_range.mp h |> Nat.le_of_lt_succ))) inj

/-- Charge the entry and only the slices *before* the last cycle.
A vacancy on an edge joining two final cycles damages neither prefix. -/
def Prefix [DecidableEq E] (m : ℕ) (D : Finset E) (p q : Trace) : Prop :=
  p.entry ≠ q.entry → ∃ e ∈ D,
    ∀ h, m = h+1 → LayerMap h (D.erase e) p q

theorem Prefix.cost [DecidableEq E] (R : Prefix m D p q) (ne : p.entry ≠ q.entry) :
    m+1 ≤ D.card := by
  obtain ⟨e,he,tail⟩ := R ne
  cases m with
  | zero => exact card_pos.mpr ⟨e,he⟩
  | succ n =>
    have bound := (tail n rfl).large ne
    have size := card_erase_add_one he
    omega

theorem acrossPrefix [DecidableEq E] {x : ℕ → ℕ}
    (fit : Fill x (fun i => (P i).entry ≠ (Q i).entry))
    (one : ∃ j, ∀ i, i ≠ j → Prefix m D (P i) (Q i)) :
    m+1 ≤ D.card := by
  obtain ⟨i,j,hi,hj,ne⟩ := two fit
  obtain ⟨b,hb⟩ := one
  by_cases e : i = b
  · exact (hb j (fun h => ne (e.trans h.symm))).cost hj
  · exact (hb i e).cost hi

theorem stayPrefix [DecidableEq E] (all : ∀ i, Prefix m D (P i) (Q i))
    (small : D.card ≤ m) : ∀ i, (P i).entry = (Q i).entry := by
  intro i
  by_contra fail
  exact Nat.not_le_of_lt (Nat.lt_succ_self m) (le_trans ((all i).cost fail) small)

#print axioms Prefix.cost
#print axioms acrossPrefix
#print axioms stayPrefix
#print axioms starSum
#print axioms every

end LECC.Hole.Barrier
