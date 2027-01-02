import LECC_U3_DIFF_NORMALIZE
import Mathlib.Tactic.Linarith

/-!
# Incidence and partial matching facts for nearly full rectangles
-/
noncomputable section
namespace U3DiffPrivate
open Finset
open scoped Classical
namespace Profile
namespace Demand

variable {n d k t e : ℕ}

theorem reserve_math (wide : 15*d < 2*k) (big : 2 ≤ t) (cap : t ≤ 3*d)
    (omitCols : e < t) :
    5*d*(t-1-e) + t*d < (k-e)*(t-1) := by
  let h := t-1
  have eq1 : h+1=t := by unfold h; omega
  have eq2 : k-e+e=k := by omega
  have eq3 : h-e+e=h := by unfold h; omega
  have le : h ≤ 5*d := by omega
  have low : 7*d+1 ≤ k := by omega
  have pos : 1 ≤ h := by omega
  change 5*d*(h-e) + t*d < (k-e)*h
  nlinarith only [congrArg (fun u => u*d) eq1,congrArg (fun u => u*h) eq2,
    congrArg (fun u => 5*d*u) eq3,Nat.mul_le_mul_left e le,
    Nat.mul_le_mul_right h low,Nat.mul_le_mul_left d pos,pos]

theorem complete_math (wide : 15*d < 2*k) (positive : 1 ≤ d)
    (big : 3*d < t) (omitCols : e ≤ d) :
    5*d*(t-e-1) < (k-e)*(t-d-1) := by
  have eq1 : t-e-1+e+1=t := by omega
  have eq2 : t-d-1+d+1=t := by omega
  have eq3 : k-e+e=k := by omega
  have le : 2*d ≤ t-d-1 := by omega
  have step : 5*d ≤ k-e := by omega
  have inc := Nat.mul_le_mul_left d (show 15*d+1 ≤ 2*k by omega)
  have good : 0 ≤ (t-d-1-2*d)*(k-e-5*d) := Nat.zero_le _
  have eq4 : t-d-1-2*d+2*d=t-d-1 := by omega
  have eq5 : k-e-5*d+5*d=k-e := by omega
  nlinarith only [congrArg (fun u => 5*d*u) eq1,congrArg (fun u => 5*d*u) eq2,
    congrArg (fun u => 2*d*u) eq3,inc,good,positive,Nat.zero_le (d*e),
    congrArg (fun u => u*(k-e)) eq4,congrArg (fun u => (t-d-1-2*d)*u) eq5,
    congrArg (fun u => u*(5*d)) eq4]

theorem sdr {α β : Type} [DecidableEq α] [DecidableEq β] [Inhabited β]
    (S : Finset α) (V : α → Finset β) (hall : ∀ J ⊆ S, J.card ≤ (J.biUnion V).card) :
    ∃ f : α → β, Set.InjOn f ↑S ∧ ∀ j ∈ S, f j ∈ V j := by
  have small : Dual.Scarce (fun _ : α => (∅ : Finset β)) S := by
    intro T _
    have eq : S.biUnion (fun _ : α => (∅ : Finset β)) = ∅ := by ext; simp
    rw [eq,empty_sdiff,card_empty]
    exact Nat.zero_le _
  obtain ⟨f,inj,fit,_⟩ := Dual.realize small (fun _ _ => empty_subset _) hall
  exact ⟨f,inj,fit⟩

abbrev Table (n : ℕ) := Col n → Finset ℕ

structure Paint (n : ℕ) where
  dom : Finset (Col n)
  val : Word n

def Valid (V : Table n) (w : Paint n) : Prop :=
  Set.InjOn w.val ↑w.dom ∧ ∀ i ∈ w.dom, w.val i ∈ V i

def ink (w : Paint n) := w.dom.image w.val

def used (w : Paint n) (i : Col n) : Finset ℕ :=
  if i ∈ w.dom then {w.val i} else ∅

def places (V : Table n) (a : ℕ) := univ.filter (fun i => a ∈ V i)

def unused (V F : Table n) := fun i => V i \ F i

variable {V F : Table n} {S J : Finset (Col n)} {a : ℕ}

theorem partial_sdr (limit : t ≤ n+1)
    (room : ∀ J : Finset (Col n), J.card ≤ (J.biUnion V).card + (n+1-t)) :
    ∃ w : Paint n, Valid V w ∧ w.dom.card = t := by
  let T (i) := (V i).disjSum (range (n+1-t))
  have hall (J : Finset (Col n)) (_ : J ⊆ univ) : J.card ≤ (J.biUnion T).card := by
    rcases J.eq_empty_or_nonempty with rfl|⟨j,mj⟩
    · simp
    have sub : (J.biUnion V).disjSum (range (n+1-t)) ⊆ J.biUnion T := by
      intro z mz
      rcases z with a|u
      · obtain ⟨i,mi,fit⟩ := mem_biUnion.mp (inl_mem_disjSum.mp mz)
        exact mem_biUnion.mpr ⟨i,mi,inl_mem_disjSum.mpr fit⟩
      exact mem_biUnion.mpr ⟨j,mj,inr_mem_disjSum.mpr (inr_mem_disjSum.mp mz)⟩
    have le := card_le_card sub
    rw [card_disjSum,card_range] at le
    exact (room J).trans le
  obtain ⟨f,inj,fit⟩ := sdr univ T hall
  let D := univ.filter (fun i => ∃ a, f i = Sum.inl a)
  let u : Word n := fun i => Sum.elim id id (f i)
  have left (i) (mi : i ∈ D) : f i = .inl (u i) := by
    obtain ⟨a,eq⟩ := (mem_filter.mp mi).2
    simp [u,eq]
  have bound : Dᶜ.card ≤ n+1-t := by
    have sub : Dᶜ.image f ⊆ (∅ : Finset ℕ).disjSum (range (n+1-t)) := by
      intro z mz
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
      have good := fit i (mem_univ _)
      cases eq : f i with
      | inl a => exact (mem_compl.mp mi (mem_filter.mpr ⟨mem_univ _,a,eq⟩)).elim
      | inr a =>
        rw [eq] at good
        exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp good)
    have injf : Function.Injective f := fun _ _ => inj (mem_univ _) (mem_univ _)
    have le := card_le_card sub
    rw [card_image_of_injective _ injf,card_disjSum,card_empty,card_range] at le
    omega
  rw [card_compl,Fintype.card_fin] at bound
  obtain ⟨I,sub,eq⟩ := exists_subset_card_eq (show t ≤ D.card by omega)
  refine ⟨⟨I,u⟩,⟨?_,?_⟩,eq⟩
  · intro i mi j mj same
    apply inj (mem_univ _) (mem_univ _)
    change u i = u j at same
    rw [left i (sub mi),left j (sub mj),same]
  intro i mi
  have good := fit i (mem_univ _)
  rw [left i (sub mi)] at good
  exact inl_mem_disjSum.mp good

#print axioms reserve_math
#print axioms complete_math
#print axioms partial_sdr


/-- The high frequency set H, the remaining lists, and k-|H|. -/
def high (V : Table n) (d : ℕ) :=
  (univ.biUnion V).filter (fun a => 5*d < (places V a).card)

def low (V : Table n) (d : ℕ) := fun i => V i \ high V d

def gap (V : Table n) (d : ℕ) := n+1-(high V d).card

def target (V : Table n) (d : ℕ) :=
  if gap V d ≤ 3*d then gap V d else 0

def large (V : Table n) := ∀ i, n ≤ (V i).card

theorem low_size (size : large V) (d : ℕ) (i : Col n) :
    gap V d - 1 ≤ (low V d i).card := by
  have cap := card_le_card_sdiff_add_card (s := V i) (t := high V d)
  have lower := size i
  unfold gap low
  omega

theorem incidence (V : Table n) (J : Finset (Col n)) :
    ∑ i ∈ J, (V i).card =
      ∑ a ∈ J.biUnion V, (J.filter (fun i => a ∈ V i)).card := by
  let A := J.biUnion V
  have same (i) (mi : i ∈ J) : V i = A.filter (fun a => a ∈ V i) := by
    ext a
    exact ⟨fun inside => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mi,inside⟩,inside⟩,
      fun inside => (mem_filter.mp inside).2⟩
  calc
    _ = ∑ i ∈ J, (A.filter (fun a => a ∈ V i)).card :=
      sum_congr rfl (fun i mi => congrArg card (same i mi))
    _ = _ := by
      simp_rw [card_eq_sum_ones,sum_filter]
      exact sum_comm

theorem low_count (V F : Table n) (d : ℕ) (J : Finset (Col n)) :
    ∑ i ∈ J, (unused (low V d) F i).card ≤ 5*d*(J.biUnion (unused (low V d) F)).card := by
  let U := unused (low V d) F
  have cap (a) (ma : a ∈ J.biUnion U) : (J.filter (fun i => a ∈ U i)).card ≤ 5*d := by
    have sub : J.filter (fun i => a ∈ U i) ⊆ places V a := by
      intro i mi
      have fit := (mem_filter.mp mi).2
      exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_sdiff.mp fit).1).1⟩
    obtain ⟨i,_,fit⟩ := mem_biUnion.mp ma
    obtain ⟨inside,out⟩ := mem_sdiff.mp (mem_sdiff.mp fit).1
    have small : (places V a).card ≤ 5*d := le_of_not_gt (fun more =>
      out (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,inside⟩,more⟩))
    exact (card_le_card sub).trans small
  rw [incidence]
  simpa [Nat.mul_comm] using (sum_le_sum cap)

theorem uniform_sum {t : ℕ} (J : Finset (Col n)) (h : ∀ i ∈ J, t ≤ (V i).card) :
    J.card*t ≤ ∑ i ∈ J, (V i).card := by
  simpa using (sum_le_sum h)

theorem reserve (wide : 15*d < 2*(n+1)) (size : large V)
    (big : 2 ≤ gap V d) (cap : gap V d ≤ 3*d)
    (limit : ∑ i, (F i).card ≤ gap V d * d) :
    ∃ w : Paint n, Valid (unused (low V d) F) w ∧ w.dom.card = gap V d := by
  let t := gap V d
  let U := unused (low V d) F
  have tk : t ≤ n+1 := Nat.sub_le _ _
  apply partial_sdr tk
  intro J
  by_contra! less
  let e := n+1 - J.card
  have jk : J.card ≤ n+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  change (J.biUnion U).card + (n+1-t) < J.card at less
  have more : e < t := by unfold e; omega
  have sub : (J.biUnion U).card ≤ t-1-e := by unfold e; omega
  have lower := uniform_sum J (V := low V d) (fun i _ => low_size size d i)
  have upper : ∑ i ∈ J, (low V d i).card ≤ ∑ i ∈ J, ((U i).card + (F i).card) :=
    sum_le_sum (fun i _ => card_le_card_sdiff_add_card)
  rw [sum_add_distrib] at upper
  have ub := (low_count V F d J).trans (Nat.mul_le_mul_left _ sub)
  have fb := (sum_le_sum_of_subset_of_nonneg (f := fun i => (F i).card)
    (subset_univ J) (fun _ _ _ => Nat.zero_le _)).trans limit
  have math := reserve_math wide big cap more
  have eq : n+1-e = J.card := by unfold e; omega
  rw [eq] at math
  exact not_lt_of_ge (lower.trans (upper.trans (Nat.add_le_add ub fb))) math

#print axioms low_count
#print axioms reserve

end Demand
end Profile
end U3DiffPrivate
end
