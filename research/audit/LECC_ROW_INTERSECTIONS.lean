import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
Encoding by colour cuts on the original incidence relation.
After contracting the links of weight one in each certificate, the rest
of its links must be insertible in a forest order. We allow the contracted
links to be kept as loops with unit gain. The theorem constructs a single
scalar labelling on each list for arbitrary nonzero incidence weights.
-/
namespace LECC.RowIntersections
open Finset
open scoped Classical
variable {I N V E C K : Type} [Field K]

inductive Built (a b : I → N) (g : I → K) : Finset I → Prop
| nil : Built a b g ∅
| left {s : Finset I} {i : I} (old : Built a b g s) (ne : a i ≠ b i)
    (fresh : ∀ j ∈ s, a j ≠ a i ∧ b j ≠ a i) :
    Built a b g (insert i s)
| right {s : Finset I} {i : I} (old : Built a b g s) (ne : a i ≠ b i)
    (fresh : ∀ j ∈ s, a j ≠ b i ∧ b j ≠ b i) :
    Built a b g (insert i s)
| unitLink {s : Finset I} {i : I} (old : Built a b g s)
    (eq : a i = b i) (one : g i = 1) : Built a b g (insert i s)

theorem propagate {a b : I → N} {g : I → K} {s : Finset I}
    (tree : Built a b g s) (nz : ∀ i ∈ s, g i ≠ 0) :
    ∃ x : N → K, (∀ n, x n ≠ 0) ∧ ∀ i ∈ s, x (a i) = g i * x (b i) := by
  induction tree with
  | nil => exact ⟨fun _ => 1, fun _ => one_ne_zero, by simp⟩
  | @left s i _ ne fresh ih =>
    obtain ⟨x, pos, eq⟩ := ih (fun j h => nz j (mem_insert_of_mem h))
    refine ⟨fun n => if n = a i then g i * x (b i) else x n, ?_, ?_⟩
    · intro n
      dsimp only
      split
      · exact mul_ne_zero (nz i (mem_insert_self ..)) (pos _)
      · exact pos _
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simp [ne.symm]
      · simp [(fresh j h).1, (fresh j h).2, eq j h]
  | @right s i _ ne fresh ih =>
    obtain ⟨x, pos, eq⟩ := ih (fun j h => nz j (mem_insert_of_mem h))
    have hi := nz i (mem_insert_self ..)
    refine ⟨fun n => if n = b i then x (a i) / g i else x n, ?_, ?_⟩
    · intro n
      dsimp only
      split
      · exact div_ne_zero (pos _) hi
      · exact pos _
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · simp [ne, mul_div_cancel₀ _ hi]
      · simp [(fresh j h).1, (fresh j h).2, eq j h]
  | @unitLink s i _ eq one ih =>
    obtain ⟨x, pos, hold⟩ := ih (fun j h => nz j (mem_insert_of_mem h))
    refine ⟨x, pos, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · simp [eq, one]
    · exact hold j h

#print axioms propagate


variable (inc : V → E → Prop) (L : E → Finset C) (Z : V → E → K)

def Aligned (y : E → C → K) : Prop :=
  ∀ v e f, inc v e → inc v f → e ≠ f →
  ∀ c ∈ L e, c ∈ L f → ∀ d ∈ L e, d ∈ L f →
    (y e c - y e d) * Z v f = (y f c - y f d) * Z v e

def Cut (N : Type) (e : E) (c d : C) : Prop :=
  ∃ (h : C → K) (use : E → Prop) (a : E → N) (b : V → E → N) (s : Finset (V × E)),
    h c ≠ h d ∧ use e ∧
    Built (fun i => a i.2) (fun i => b i.1 i.2) (fun i => Z i.1 i.2) s ∧
    (∀ i ∈ s, inc i.1 i.2) ∧
    ∀ v p q, inc v p → inc v q → p ≠ q →
      ∀ t ∈ L p, t ∈ L q → ∀ u ∈ L p, u ∈ L q → h t ≠ h u →
      (use p ↔ use q) ∧ (use p → (v,p) ∈ s ∧ (v,q) ∈ s ∧ b v p = b v q)

variable {inc L Z}

theorem oneCut {e : E} {c d : C}
    (nz : ∀ v p, inc v p → Z v p ≠ 0) (cut : Cut inc L Z N e c d) :
    ∃ y, Aligned inc L Z y ∧ y e c ≠ y e d := by
  obtain ⟨h, use, a, b, s, hcd, he, built, valid, share⟩ := cut
  obtain ⟨x, pos, step⟩ := propagate built (fun i hi => nz _ _ (valid i hi))
  let D (p : E) := if use p then x (a p) else 0
  refine ⟨fun p t => D p * h t, ?_, ?_⟩
  · intro v p q hp hq ne t htp htq u hup huq
    dsimp only
    by_cases same : h t = h u
    · simp [same]
    obtain ⟨iffu, link⟩ := share v p q hp hq ne t htp htq u hup huq same
    by_cases act : use p
    · obtain ⟨ip, iq, agree⟩ := link act
      have A : D p = Z v p * x (b v p) := by
        simp only [D, if_pos act]
        exact step (v,p) ip
      have B : D q = Z v q * x (b v q) := by
        simp only [D, if_pos (iffu.mp act)]
        exact step (v,q) iq
      rw [A, B, agree]
      ring
    · simp [D, act, mt iffu.mpr act]
  · dsimp only
    exact mul_left_cancel₀ (by simpa [D, he] using pos (a e) : D e ≠ 0) |>.mt hcd

def gap (y : E → C → K) (i : E × C × C) := y i.1 i.2.1 - y i.1 i.2.2

theorem combine [Infinite K] (s : Finset (E × C × C))
    (sep : ∀ i ∈ s, ∃ y, Aligned inc L Z y ∧ gap y i ≠ 0) :
    ∃ y, Aligned inc L Z y ∧ ∀ i ∈ s, gap y i ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by simp [Aligned], by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w, aw, wi⟩ := sep i (mem_insert_self ..)
    obtain ⟨y, ay, ys⟩ := ih (fun j hj => sep j (mem_insert_of_mem hj))
    obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset
      ((insert i s).image (fun j => -gap y j / gap w j))
    refine ⟨fun e c => y e c + t * w e c, ?_, ?_⟩
    · intro v p q hp hq ne c cp cq d dp dq
      dsimp only
      have A := ay v p q hp hq ne c cp cq d dp dq
      have B := aw v p q hp hq ne c cp cq d dp dq
      calc
        _ = (y p c - y p d) * Z v q + t * ((w p c - w p d) * Z v q) := by ring
        _ = _ := by rw [A, B]; ring
    · intro j hj
      have form : gap (fun e c => y e c + t * w e c) j = gap y j + t * gap w j := by
        unfold gap
        ring
      rw [form]
      intro bad
      by_cases zero : gap w j = 0
      · rcases mem_insert.mp hj with rfl | h
        · exact wi zero
        · exact ys j h (by simpa [zero] using bad)
      · apply ht
        refine mem_image.mpr ⟨j, hj, ?_⟩
        exact ((eq_div_iff zero).mpr (eq_neg_of_add_eq_zero_left
          (by rw [add_comm]; exact bad))).symm

#print axioms oneCut
#print axioms combine

theorem scalarLabels [Infinite K] [Fintype E] [Fintype C]
    (nz : ∀ v p, inc v p → Z v p ≠ 0)
    (cuts : ∀ e, ∀ c ∈ L e, ∀ d ∈ L e, c ≠ d → Cut inc L Z N e c d) :
    ∃ y, Aligned inc L Z y ∧ ∀ e, Set.InjOn (y e) (L e : Set C) := by
  let ok (i : E × C × C) := i.2.1 ∈ L i.1 ∧ i.2.2 ∈ L i.1 ∧ i.2.1 ≠ i.2.2
  let s := univ.filter ok
  have sep : ∀ i ∈ s, ∃ y, Aligned inc L Z y ∧ gap y i ≠ 0 := by
    intro i hi
    obtain ⟨hc, hd, ne⟩ := (mem_filter.mp hi).2
    obtain ⟨y, ay, hy⟩ := oneCut nz (cuts _ _ hc _ hd ne)
    exact ⟨y, ay, sub_ne_zero.mpr hy⟩
  obtain ⟨y, ay, good⟩ := combine s sep
  refine ⟨y, ay, ?_⟩
  intro e c hc d hd eq
  by_contra ne
  exact good (e,c,d) (mem_filter.mpr ⟨mem_univ _, hc, hd, ne⟩) (sub_eq_zero.mpr eq)

theorem factors [Infinite K] [Fintype E] [Fintype C]
    (nz : ∀ v p, inc v p → Z v p ≠ 0)
    (cuts : ∀ e, ∀ c ∈ L e, ∀ d ∈ L e, c ≠ d → Cut inc L Z N e c d) :
    ∃ y : E → C → K, (∀ e, Set.InjOn (y e) (L e : Set C)) ∧
      ∀ v e f, inc v e → inc v f → e ≠ f →
      ∃ q : K, ∀ c ∈ L e, c ∈ L f → y e c / Z v e - y f c / Z v f + q = 0 := by
  obtain ⟨y, ay, inj⟩ := scalarLabels nz cuts
  refine ⟨y, inj, ?_⟩
  intro v e f he hf ne
  by_cases common : ∃ d ∈ L e, d ∈ L f
  · obtain ⟨d, de, df⟩ := common
    refine ⟨-(y e d / Z v e - y f d / Z v f), ?_⟩
    intro c ce cf
    have H : (y e c - y e d) / Z v e = (y f c - y f d) / Z v f :=
      (div_eq_div_iff (nz v e he) (nz v f hf)).mpr (ay v e f he hf ne c ce cf d de df)
    rw [sub_div, sub_div] at H
    calc
      _ = (y e c / Z v e - y e d / Z v e) - (y f c / Z v f - y f d / Z v f) := by ring
      _ = 0 := sub_eq_zero.mpr H
  · exact ⟨0, fun c ce cf => False.elim (common ⟨c, ce, cf⟩)⟩

#print axioms scalarLabels
#print axioms factors

end LECC.RowIntersections

namespace LECC.RowIntersections
section Paths

variable {R : Type} (bar : R → R)

/-- The output is the ordered pair of old and new ranks at the *far* end.
The first edge contributes a complement. Further edges have an internal
degree-two swap before crossing the new edge. -/
def far (a b : R) : ℕ → R × R
  | 0 => (bar a, bar b)
  | n + 1 => (bar (far a b n).2, bar (far a b n).1)

theorem far_two (inv : Function.Involutive bar) (a b : R) (n : ℕ) :
    far bar a b (n+2) = far bar a b n := by
  rw [far, far]
  exact Prod.ext (inv _) (inv _)

theorem far_even_interior (inv : Function.Involutive bar) (a b : R) (m : ℕ) :
    far bar a b (2*m) = (bar a, bar b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, far_two bar inv]
    exact ih

theorem far_odd_interior (inv : Function.Involutive bar) (a b : R) (m : ℕ) :
    far bar a b (2*m+1) = (b, a) := by
  rw [far, far_even_interior bar inv]
  exact Prod.ext (inv b) (inv a)

theorem along (a b : R) (p : ℕ → R × R) (n : ℕ) (first : p 0 = (bar a, bar b))
    (interior : ∀ j < n, p (j+1) = (bar (p j).2, bar (p j).1)) :
    p n = far bar a b n := by
  induction n with
  | zero => exact first
  | succ n ih =>
    rw [interior n (Nat.lt_succ_self n),
      ih (fun j hj => interior j (Nat.lt_succ_of_lt hj)), far]

theorem theta_one_even (inv : Function.Involutive bar) (a b c : R)
    (close : (bar a = b ∨ bar a = bar b ∨ bar a = bar c))
    (ac : a ≠ c) (ab : a ≠ b) : b = bar a := by
  rcases close with h | h | h
  · exact h.symm
  · exact False.elim (ab (inv.injective h))
  · exact False.elim (ac (inv.injective h))

end Paths
#print axioms far_even_interior
#print axioms far_odd_interior
#print axioms along
#print axioms theta_one_even
end LECC.RowIntersections



namespace LECC.RowIntersections
open Finset
open scoped Classical
variable {E : Type}

noncomputable def charge (base : Finset E → ℕ) (U I : Finset E) : ℕ :=
  base I + if ∃ e ∈ I, e ∈ U then 1 else 0

noncomputable def cost (base : Finset E → ℕ) (U : Finset E) (P : Finset (Finset E)) : ℕ :=
  ∑ I ∈ P, charge base U I

def singles (U : Finset E) (p : E) (I : Finset E) : Prop :=
  ∀ e ∈ I, e ∈ U → e = p

theorem cost_change (base : Finset E → ℕ) {U B : Finset E} {p : E}
    {P : Finset (Finset E)}
    (inU : p ∈ U) (inP : B ∈ P) (hit : p ∈ B)
    (uniq : ∀ I ∈ P, p ∈ I → I = B) :
    cost base U P = cost base (U.erase p) P + if singles U p B then 1 else 0 := by
  have rest : ∑ I ∈ P.erase B, charge base U I =
      ∑ I ∈ P.erase B, charge base (U.erase p) I := by
    apply sum_congr rfl
    intro I hI
    obtain ⟨ne, h⟩ := mem_erase.mp hI
    have eq : (∃ e ∈ I, e ∈ U) ↔ (∃ e ∈ I, e ∈ U.erase p) := by
      constructor
      · rintro ⟨e, he, hu⟩
        refine ⟨e, he, mem_erase.mpr ⟨?_, hu⟩⟩
        rintro rfl
        exact ne (uniq I h he)
      · rintro ⟨e, he, hu⟩
        exact ⟨e, he, (mem_erase.mp hu).2⟩
    simp only [charge, eq]
  have before : ∃ e ∈ B, e ∈ U := ⟨p, hit, inU⟩
  unfold cost
  rw [← sum_erase_add _ _ inP, ← sum_erase_add P (charge base (U.erase p)) inP, rest]
  by_cases s : singles U p B
  · have after : ¬∃ e ∈ B, e ∈ U.erase p := by
      rintro ⟨e, he, hu⟩
      exact (mem_erase.mp hu).1 (s e he (mem_erase.mp hu).2)
    simp only [charge, if_pos before, if_neg after, if_pos s]
    omega
  · have after : ∃ e ∈ B, e ∈ U.erase p := by
      by_contra bad
      exact s (fun e he hu => by
        by_contra ne
        exact bad ⟨e, he, mem_erase.mpr ⟨ne, hu⟩⟩)
    simp only [charge, if_pos before, if_pos after, if_neg s, Nat.add_zero]

theorem optimal_split (base : Finset E → ℕ) {U : Finset E} {p : E}
    (inU : p ∈ U) (parts : Finset (Finset (Finset E))) (hne : parts.Nonempty)
    (partition : ∀ P ∈ parts, ∃ B ∈ P, p ∈ B ∧ ∀ I ∈ P, p ∈ I → I = B) :
    parts.inf' hne (cost base U) = parts.inf' hne (cost base (U.erase p)) + 1 ↔
    ∃ P ∈ parts, cost base U P = parts.inf' hne (cost base U) ∧
        ∃ B ∈ P, p ∈ B ∧ singles U p B := by
  constructor
  · intro eq
    obtain ⟨P, hp, hmin⟩ := Finset.exists_mem_eq_inf' hne (cost base (U.erase p))
    obtain ⟨B, hb, hit, uniq⟩ := partition P hp
    have hle := Finset.inf'_le (cost base U) hp
    have change := cost_change base inU hb hit uniq
    by_cases hs : singles U p B
    · rw [if_pos hs] at change
      exact ⟨P, hp, by omega, B, hb, hit, hs⟩
    · rw [if_neg hs] at change
      omega
  · rintro ⟨P, hp, hmin, B, hb, hit, hs⟩
    obtain ⟨C, hc, _, uniq⟩ := partition P hp
    have ch := cost_change base inU hb hit (fun I hi hi' => (uniq I hi hi').trans
      (uniq B hb hit).symm)
    rw [if_pos hs] at ch
    have lower := Finset.inf'_le (cost base (U.erase p)) hp
    obtain ⟨Q, hq, hm⟩ := Finset.exists_mem_eq_inf' hne (cost base (U.erase p))
    obtain ⟨A, ha, ha', uniq'⟩ := partition Q hq
    have hle := Finset.inf'_le (cost base U) hq
    have change := cost_change base inU ha ha' uniq'
    split at change <;> omega

#print axioms cost_change
#print axioms optimal_split
end LECC.RowIntersections

