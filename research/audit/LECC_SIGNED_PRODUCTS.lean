import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
open Finset MvPolynomial
noncomputable section
namespace LECC.Products
open scoped Classical
abbrev F := ZMod 3
variable {I : Type}
abbrev P (I : Type) := MvPolynomial I F
def sumX (A : Finset I) : P I := ∑ i ∈ A, X i
def atOne (i : I) (j : I) : F := if j = i then 1 else 0

variable {A B C D : Finset I}
theorem value (A : Finset I) (i : I) :
    eval (atOne i) (sumX A) = if i ∈ A then 1 else 0 := by
  simp [sumX, map_sum, atOne]

theorem two (A : Finset I) (i j : I) :
    eval (fun s => atOne i s + atOne j s) (sumX A) =
      (if i ∈ A then 1 else 0) + (if j ∈ A then 1 else 0) := by
  simp [sumX, map_sum, sum_add_distrib, atOne]

theorem productNonzero (ha : A.Nonempty) (hb : B.Nonempty) :
    sumX A * sumX B ≠ 0 := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  intro h
  have x := congrArg (eval (fun s => atOne i s + atOne j s)) h
  rw [map_mul, two, two, map_zero, ite_eq_left hi, ite_eq_left hj] at x
  split at x <;> split at x <;> exact absurd x (by decide)

theorem noIntersection (h : sumX A * sumX B = -(sumX C * sumX D))
    (i : I) (u : i ∈ A) (v : i ∈ B) : False := by
  have x := congrArg (eval (atOne i)) h
  rw [map_neg, map_mul, map_mul, value, value, value, value, ite_eq_left u, ite_eq_left v] at x
  split at x <;> split at x <;> exact absurd x (by decide)

theorem noOpposite (ha : A.Nonempty) (hb : B.Nonempty)
    (h : sumX A * sumX B = -(sumX C * sumX D)) : False := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have g : sumX C * sumX D = -(sumX A * sumX B) := by rw [h,neg_neg]
  have ni : i ∉ B := fun t => noIntersection h i hi t
  have nj : j ∉ A := fun t => noIntersection h j t hj
  have x := congrArg (eval (fun s => atOne i s + atOne j s)) h
  rw [map_neg, map_mul, map_mul, two, two, two, two,
       ite_eq_left hi, ite_eq_left hj, ite_eq_right ni, ite_eq_right nj] at x
  have p := noIntersection g i
  have q := noIntersection g j
  by_cases ic : i ∈ C <;> by_cases jc : j ∈ C <;>
    by_cases id' : i ∈ D <;> by_cases jd : j ∈ D <;>
    first | exact p ic id' | exact q jc jd |
      (simp [ic,jc,id',jd] at x
       all_goals exact absurd x (by decide))

theorem square (hab : B.card ≤ A.card) (hac : C.card ≤ A.card)
    (h : sumX A * sumX A = sumX B * sumX C) : A = B ∧ A = C := by
  have sub (i : I) (hi : i ∈ A) : i ∈ B ∧ i ∈ C := by
    have x := congrArg (eval (atOne i)) h
    rw [map_mul, map_mul, value, value, value, ite_eq_left hi] at x
    by_cases ib : i ∈ B <;> by_cases ic : i ∈ C <;> simp_all
  exact ⟨eq_of_subset_of_card_le (fun {i} hi => (sub i hi).1) hab,
         eq_of_subset_of_card_le (fun {i} hi => (sub i hi).2) hac⟩

theorem cancel (ha : A.Nonempty)
    (h : sumX A * sumX B = sumX A * sumX C) : B = C := by
  obtain ⟨i,hi⟩ := ha
  have z := congrArg (eval (atOne i)) h
  rw [map_mul, map_mul, value, value, value, ite_eq_left hi, one_mul, one_mul] at z
  ext j
  by_cases aj : j ∈ A
  · have x := congrArg (eval (atOne j)) h
    rw [map_mul, map_mul, value, value, value, ite_eq_left aj, one_mul, one_mul] at x
    by_cases jb : j ∈ B <;> by_cases jc : j ∈ C <;> simp_all
  · have x := congrArg (eval (fun s => atOne i s + atOne j s)) h
    rw [map_mul, map_mul, two, two, two, ite_eq_left hi, ite_eq_right aj, add_zero,
        one_mul, one_mul, z] at x
    have y := add_left_cancel x
    by_cases jb : j ∈ B <;> by_cases jc : j ∈ C <;> simp_all


/- A quadratic certificate may add and scale equations or infer a new equality
of lists by cancelling one factor or recognizing a square.  The indices are
actual edge identifiers, and generators are evaluated on the true name sums. -/
variable {E : Type}
abbrev Form (E I : Type) := (E → Finset I) → P I
def monomial (i j : E) : Form E I := fun L => sumX (L i) * sumX (L j)

inductive Derives (initial : Set (Form E I)) : Form E I → Prop where
  | base (f) : f ∈ initial → Derives initial f
  | linear (f g) (r : F) : Derives initial f → Derives initial g →
      Derives initial (fun L => f L + MvPolynomial.C r * g L)
  | remove (i j k u : E) :
      Derives initial (fun L => monomial i j L - monomial i k L) →
      Derives initial (fun L => monomial u j L - monomial u k L)
  | splitSq (i j k u : E) :
      Derives initial (fun L => monomial i i L - monomial j k L) →
      Derives initial (fun L => monomial u i L - monomial u j L)

variable {initial : Set (Form E I)} {L : E → Finset I}
theorem Derives.sound {f : Form E I} (d : Derives initial f)
    (size : ∀ i, (L i).card = 3) (start : ∀ g ∈ initial, g L = 0) : f L = 0 := by
  have ne (i) : (L i).Nonempty := card_pos.mp (by rw [size]; decide)
  induction d with
  | base f h => exact start _ h
  | linear f g r _ _ ih ik =>
    change f L + MvPolynomial.C r * g L = 0
    rw [ih,ik,mul_zero,add_zero]
  | remove i j k u _ ih =>
    have eq : L j = L k := cancel (ne i) (sub_eq_zero.mp ih)
    simp only [monomial,eq,sub_self]
  | splitSq i j k u _ ih =>
    have eq := square (A := L i) (B := L j) (C := L k)
      (by rw [size,size]) (by rw [size,size]) (sub_eq_zero.mp ih)
    simp only [monomial,eq.1,sub_self]

theorem impossible {i j : E} (d : Derives initial (monomial i j))
    (size : ∀ i, (L i).card = 3) (start : ∀ g ∈ initial, g L = 0) : False := by
  have ne (a) : (L a).Nonempty := card_pos.mp (by rw [size]; decide)
  exact productNonzero (ne i) (ne j) (d.sound size start)

theorem incompatible {i j k u : E}
    (d : Derives initial (fun L => monomial i j L + monomial k u L))
    (size : ∀ i, (L i).card = 3) (start : ∀ g ∈ initial, g L = 0) : False := by
  have ne (a) : (L a).Nonempty := card_pos.mp (by rw [size]; decide)
  exact noOpposite (C := L k) (D := L u) (ne i) (ne j)
      (eq_neg_of_add_eq_zero_left (d.sound size start))

#print axioms Derives.sound
#print axioms impossible
#print axioms incompatible

#print axioms value
#print axioms two
#print axioms productNonzero
#print axioms noIntersection
#print axioms noOpposite
#print axioms square
#print axioms cancel
end LECC.Products
end
