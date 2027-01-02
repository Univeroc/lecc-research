import LECC_SEED_LOCAL
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
/-!
# Simultaneous transfer of all support equations
The column of the old matrix indexed by i is replaced by a finite block J i.
Hypotheses about distinct blocks and each diagonal block are listed separately.
-/
namespace LECC.SeedPoles
open Finset
abbrev R := ZMod 3
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]

abbrev Block (J : I → Type) := (i : I) → J i → (j : I) → J j → R
abbrev Vec (J : I → Type) := (i : I) → J i → R

variable {A : I → I → R} {B : Block J} {s : Vec J}

def Kills (B : Block J) (s : Vec J) :=
  ∀ i x, ∑ j, ∑ y, B i x j y * s j y = 0

def agg (s : Vec J) (i : I) : R := ∑ x, s i x

structure Blocks (A : I → I → R) (B : Block J) : Prop where
  count : ∀ i, (Fintype.card (J i) : R) = 1
  cross : ∀ i j, i ≠ j → ∀ x y, B i x j y = A i j
  diag : ∀ i y, ∑ x, B i x i y = A i i

omit [Fintype I] in
theorem Blocks.total (h : Blocks A B) (i j : I) (y : J j) :
    ∑ x, B i x j y = A i j := by
  by_cases e : i = j
  · subst j; exact h.diag i y
  simp only [h.cross i j e,sum_const,card_univ,nsmul_eq_mul,h.count,one_mul]

theorem compress (h : Blocks A B) (eq : Kills B s) (i : I) :
    ∑ j, A i j * agg s j = 0 := by
  have hs : ∑ x, ∑ j, ∑ y, B i x j y * s j y = 0 := by simp only [eq i,sum_const_zero]
  rw [sum_comm] at hs
  refine Eq.trans (sum_congr rfl ?_) hs
  intro j _
  rw [sum_comm]
  simp only [agg,mul_sum,← sum_mul,h.total]

variable [DecidableEq I]

def delta (i j : I) : R := if j = i then 1 else 0

def HasRow (A : I → I → R) (v : I → R) :=
  ∃ w : I → R, ∀ j, ∑ i, w i * A i j = v j

omit [DecidableEq I] in
theorem evaluateRow {v : I → R} (row : HasRow A v) (h : Blocks A B) (eq : Kills B s) :
    ∑ j, v j * agg s j = 0 := by
  obtain ⟨w,hw⟩ := row
  simp only [← hw,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,compress h eq,mul_zero,sum_const_zero]

theorem evaluateUnit (i : I) : ∑ j, delta i j * agg s j = agg s i := by
  simp [delta,ite_mul]

theorem blockedUnit {i : I} (row : HasRow A (delta i)) (h : Blocks A B)
    (eq : Kills B s) : agg s i = 0 := by
  have he := evaluateRow row h eq
  rwa [evaluateUnit] at he

theorem blockedPair {i k : I} (row : HasRow A (fun j => delta i j + delta k j))
    (h : Blocks A B) (eq : Kills B s) : agg s i + agg s k = 0 := by
  have he := evaluateRow row h eq
  simpa only [add_mul,sum_add_distrib,evaluateUnit] using he

variable [∀ i, DecidableEq (J i)]

def Pin (A : I → I → R) (B : Block J) (i : I) (p : J i) :=
  ∃ g : R, g ≠ 0 ∧ ∀ y, B i p i y = A i i + (if y = p then 0 else g)

private theorem cancel3 : ∀ x y : R, x ≠ 0 → x*y = 0 → y = 0 := by
  decide +kernel

omit [DecidableEq I] in
theorem equalAtPin {i : I} {p : J i} (pin : Pin A B i p)
    (h : Blocks A B) (eq : Kills B s) : agg s i = s i p := by
  obtain ⟨g,nz,diag⟩ := pin
  have hr : ∑ j, (∑ y, B i p j y * s j y) - ∑ j, A i j * agg s j = 0 := by
    rw [eq i p,compress h eq,sub_self]
  rw [← sum_sub_distrib,sum_eq_single i] at hr
  · have aux : ∀ y, B i p i y * s i y =
        A i i * s i y + (g * s i y - (if y = p then g * s i y else 0)) := by
      intro y
      rw [diag,add_mul]
      by_cases e : y = p <;> simp [e]
    simp only [aux,agg,sum_add_distrib,sum_sub_distrib,Fintype.sum_ite_eq',
      ← mul_sum,add_sub_cancel_left] at hr
    rw [← mul_sub] at hr
    exact sub_eq_zero.mp (cancel3 _ _ nz hr)
  · intro j _ ne
    simp only [h.cross i j ne.symm,agg,mul_sum,sub_self]
  · exact fun bad => (bad (mem_univ i)).elim

def col (L : (i : I) → J i → Finset ℕ) (c : ℕ) : Vec J :=
  fun i x => if c ∈ L i x then 1 else 0

omit [∀ i, DecidableEq (J i)] in
theorem excludeUnit {i : I} (row : HasRow A (delta i)) (h : Blocks A B)
    {L : (i : I) → J i → Finset ℕ} (w : ∃ c, agg (col L c) i ≠ 0) :
    ¬ ∀ c, Kills B (col L c) := by
  intro bad
  obtain ⟨c,hc⟩ := w
  exact hc (blockedUnit row h (bad c))

theorem excludePair {i k : I} (row : HasRow A (fun j => delta i j + delta k j))
    (h : Blocks A B) {p : J i} {q : J k} (pi : Pin A B i p) (pk : Pin A B k q)
    {L : (i : I) → J i → Finset ℕ} (w : (L i p).Nonempty) :
    ¬ ∀ c, Kills B (col L c) := by
  intro bad
  obtain ⟨c,hc⟩ := w
  have he := blockedPair row h (bad c)
  rw [equalAtPin pi h (bad c),equalAtPin pk h (bad c)] at he
  have h1 : (1 : R) ≠ 0 := by decide +kernel
  have h2 : (1 : R) + 1 ≠ 0 := by decide +kernel
  by_cases hcc : c ∈ L k q
  · exact h2 (by simpa only [col,ite_eq_left hcc,ite_eq_left hc] using he)
  · exact h1 (by simpa only [col,ite_eq_right hcc,ite_eq_left hc,add_zero] using he)

#print axioms Blocks.total
#print axioms compress
#print axioms evaluateRow
#print axioms evaluateUnit
#print axioms blockedUnit
#print axioms blockedPair
#print axioms equalAtPin
#print axioms excludeUnit
#print axioms excludePair
end LECC.SeedPoles
