import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Exact quantitative interfaces in LECC_SIX_PORT_LIFT.md.
These lemmas do not assert existence of the graph or of a list coloring. -/
namespace LECC.Expansion

open Finset

-- S is the shore with fewer anchors. Each vertex of S is assigned to
-- an anchor on S, or to a crossing edge of its route out of S.
theorem transfer {V A E : Type} [DecidableEq V]
    (S : Finset V) (small : Finset A) (cut : Finset E)
    (a : A → Finset V) (b : E → Finset V) (B : ℕ)
    (ha : ∀ i ∈ small, (a i).card ≤ B)
    (hb : ∀ i ∈ cut, (b i).card ≤ B)
    (cover : ∀ v ∈ S, (∃ i ∈ small, v ∈ a i) ∨ (∃ i ∈ cut, v ∈ b i))
    (base : small.card ≤ 1000 * cut.card) :
    S.card ≤ 1001 * B * cut.card := by
  have sub : S ⊆ small.biUnion a ∪ cut.biUnion b := by
    intro v hv
    simp only [mem_union, mem_biUnion]
    exact cover v hv
  have ca := card_biUnion_le_card_mul small a B ha
  have cb := card_biUnion_le_card_mul cut b B hb
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ (1000 * cut.card) * B + cut.card * B :=
      Nat.add_le_add (ca.trans (Nat.mul_le_mul_right _ base)) cb
    _ = _ := by ring

-- v and u count all and selected vertices. m counts supported internal
-- edges in U. A=1/eta, P=1/rho. D=k*u-2*m.  All variables are integers.
theorem odd_margin (k A P v u m D : ℤ)
    (hk : 3 ≤ k) (ha : 1 ≤ A) (hp : 1 ≤ P)
    (hv : u ≤ v)
    (hd : D = k * u - 2 * m)
    (strict : k + 2 ≤ D)
    (cut : min u (v-u) ≤ A * D)
    (outside : 2*v ≤ P * (D + k * (v-u))) :
    2 * m * (A * P * k^3) ≤ k * (u-1) * (A * P * k^3 - 1) := by
  have dk : 0 ≤ D := by omega
  have kn : 0 ≤ k := by omega
  have an : 0 ≤ A := by omega
  have pn : 0 ≤ P := by omega
  have pk : 1 ≤ P*k := by nlinarith
  have ak : 1 ≤ A*k := by nlinarith
  have big : u ≤ A * P * k * D := by
    by_cases lo : u ≤ v-u
    · rw [min_eq_left lo] at cut
      have z := mul_le_mul_of_nonneg_right pk (mul_nonneg an dk)
      nlinarith only [cut,z]
    · rw [min_eq_right (by omega : v-u ≤ u)] at cut
      by_cases z : P*D ≥ v
      · have y := mul_le_mul_of_nonneg_right ak (mul_nonneg pn dk)
        nlinarith only [y,z,hv]
      · have y := mul_le_mul_of_nonneg_left cut (show 0 ≤ P*k by omega)
        nlinarith only [y,z,hv,outside]
  have kd : D ≤ k * (D-k) := by nlinarith [mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ D-k-2 by omega)]
  have y := mul_le_mul_of_nonneg_left kd (mul_nonneg (mul_nonneg an pn) kn)
  have bound : u-1 ≤ A * P * k^2 * (D-k) := by nlinarith only [big,y]
  have z := mul_le_mul_of_nonneg_left bound kn
  rw [hd] at z
  nlinarith only [z]

-- An integral version of the matching reserve argument.
-- x'= (1/k - p/L)/(1 - 1/L), with 0 <= p <= 1.  Each row
-- below compares numerators after multiplication by k*L.  An
-- unconstrained vertex has degree at most k-1; a saturated vertex
-- is covered in every component of the prescribed law.
theorem reserve (k L d m u : ℤ) (hk : 3 ≤ k) (hl : k ≤ L)
    (low : d ≤ k-1)
    (odd : 2*m*L ≤ k*(u-1)*(L-1)) :
    0 ≤ L-k ∧ d*L ≤ k*(L-1) ∧ k*L-k = k*(L-1) ∧
    2*m*L ≤ k*(L-1)*(u-1) := by
  refine ⟨by omega, ?_, by ring, ?_⟩
  · have h := mul_le_mul_of_nonneg_right low (show 0 ≤ L by omega)
    nlinarith
  · nlinarith only [odd]

-- Lower bound in the amplification step for a fixed mother.
-- W=number of mother vertices, m=number of mother edges, t=replication.
theorem packing_bound (k t W m b : ℕ) (bad : k*t ≤ b) :
    k*t*W + 4*t*k*m + t*k^2*m*(2*k+26) ≤
      b * (W + 4*m + k*m*(2*k+26)) := by
  calc
    _ = k*t * (W + 4*m + k*m*(2*k+26)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ bad

#print axioms reserve
#print axioms packing_bound
#print axioms transfer
#print axioms odd_margin

end LECC.Expansion
