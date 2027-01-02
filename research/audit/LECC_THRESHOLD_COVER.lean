import LECC_THRESHOLD_SPLIT
import LECC_THRESHOLD_ROUND
import Mathlib.Data.Fintype.BigOperators

/-!
D is a finite set of star prefixes, including the empty and final prefixes.
For each endpoint one slot precedes the edge, another slot follows it.
The chart records the oriented edge occurrences in each prefix.
-/
namespace LECC.Threshold.Slots
open Finset
open scoped Classical
noncomputable section
variable {E D : Type} {S : Slots E D}

def flipEnd (i : E × Bool) : E × Bool := (i.1, !i.2)

@[simp] theorem flip_flip (i : E × Bool) : flipEnd (flipEnd i) = i := by
  simp [flipEnd]

def front (S : Slots E D) (i : E × Bool) : D := if i.2 then S.L i.1 else S.R i.1

def back (S : Slots E D) (i : E × Bool) : D := if i.2 then S.L' i.1 else S.R' i.1

structure Chart (S : Slots E D) where
  seq : D → List (E × Bool)
  empty : ∀ d, S.start d → seq d = []
  extend : ∀ i, seq (S.back i) = seq (S.front i) ++ [i]
  prior : ∀ d, S.start d ∨ ∃ i, S.back i = d
  inj : Function.Injective S.front

namespace Chart
variable (C : S.Chart)

def left (i : E × Bool) := C.seq (S.front i)

def right (i : E × Bool) := (C.left (flipEnd i)).map flipEnd

theorem chain (d : D) : Chain C.left (C.seq d) := by
  rcases C.prior d with h | ⟨i,rfl⟩
  · rw [C.empty _ h]
    exact .nil
  · rw [C.extend i]
    exact .snoc i (chain (S.front i)) rfl
termination_by (C.seq d).length
decreasing_by subst d; rw [C.extend]; simp

theorem good : Good C.left := fun i => C.chain (S.front i)

theorem other : Good C.right := by
  have rev (l : List (E × Bool)) (h : Chain C.left l) :
      Chain C.right (l.map flipEnd) := by
    induction h with
    | nil => exact .nil
    | @snoc l i _ hi ih =>
      rw [List.map_append,List.map_singleton]
      exact .snoc (flipEnd i) ih (by simp [right,hi])
  exact fun i => rev _ (C.good (flipEnd i))

end Chart

namespace Chart
variable (C : S.Chart)

include C in
theorem inj_back : Function.Injective S.back := by
  intro i j h
  have eq := congrArg (fun d => (C.seq d).reverse) h
  simp [C.extend] at eq
  exact eq.1

include C in
theorem telescopes [Fintype E] : S.Telescopes := by
  intro H h0
  let U := (univ : Finset (E × Bool)).image S.front
  let V := (univ : Finset (E × Bool)).image S.back
  have old : ∑ d ∈ U ∩ V, H d ^ 2 = ∑ d ∈ U, H d ^ 2 := by
    refine sum_subset inter_subset_left (fun d hd no => ?_)
    rcases C.prior d with h | ⟨i,rfl⟩
    · simp [h0 d h]
    · exact (no (mem_inter.mpr ⟨hd,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)).elim
  have le : ∑ d ∈ U ∩ V, H d ^ 2 ≤ ∑ d ∈ V, H d ^ 2 :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
  rw [old] at le
  unfold U V at le
  rw [sum_image C.inj.injOn, sum_image C.inj_back.injOn, Fintype.sum_prod_type,
    Fintype.sum_prod_type] at le
  simp only [Fintype.sum_bool, front, back, Bool.false_eq_true, ite_false, ite_true] at le
  simp only [term, energy, sum_add_distrib, sum_sub_distrib] at le ⊢
  linarith

def H (X : E × Bool → Prop) (d : D) : ℤ := (count X (C.seq d) : ℕ)

def J (X : E × Bool → Prop) (d : D) : ℤ := (count X ((C.seq d).map flipEnd) : ℕ)

theorem H_add (X : E × Bool → Prop) (i : E × Bool) :
    C.H X (S.back i) = C.H X (S.front i) + if X i then 1 else 0 := by
  by_cases h : X i <;> simp [H, count, C.extend, h]

theorem J_add (X : E × Bool → Prop) (i : E × Bool) :
    C.J X (S.back i) = C.J X (S.front i) + if X (flipEnd i) then 1 else 0 := by
  by_cases h : X (flipEnd i) <;> simp [J, count, C.extend, h]

end Chart

def Decides (a p q i : ℚ) : Prop :=
  (i = 1 ∧ p+q+1 ≤ a) ∨ (i = 0 ∧ a ≤ p+q)

theorem decides {P : Prop} {a p q : ℤ} (iff : P ↔ p + q < a) :
    Decides a p q ((if P then (1 : ℤ) else 0) : ℤ) := by
  by_cases h : P
  · have hi : p+q+1 ≤ a := by have := iff.mp h; omega
    exact Or.inl ⟨by simp [h], by exact_mod_cast hi⟩
  · have hi : a ≤ p+q := not_lt.mp (mt iff.mpr h)
    exact Or.inr ⟨by simp [h], by exact_mod_cast hi⟩

set_option maxHeartbeats 1600000 in
theorem square {a p q r s i j : ℚ} (hi : Decides a p s i) (hj : Decides a q r j) :
    energy (p-r) (q-s) (p+i-(r+j)) (q+j-(s+i)) ≤ 0 ∧
    (0 ≤ energy (p-r) (q-s) (p+i-(r+j)) (q+j-(s+i)) →
      Step a ((p+r)/2) ((q+s)/2) ((p+i+(r+j))/2) ((q+j+(s+i))/2)) := by
  unfold Step Gate energy
  rcases hi with ⟨rfl,h1⟩ | ⟨rfl,h1⟩ <;> rcases hj with ⟨rfl,h2⟩ | ⟨rfl,h2⟩ <;>
    constructor
  all_goals first
    | linarith
    | (intro h
       refine ⟨by ring, by linarith, by linarith, fun h3 => ?_, fun h3 => ?_⟩ <;> linarith)

def Pair (S : Slots E D) (A : E → ℤ) (H J : D → ℤ) : Prop :=
  (∀ d, S.start d → H d = 0 ∧ J d = 0) ∧ ∀ e,
    ∃ i j : ℤ, Decides (A e) (H (S.L e)) (J (S.R e)) i ∧
    Decides (A e) (H (S.R e)) (J (S.L e)) j ∧
    H (S.L' e) = H (S.L e) + i ∧ H (S.R' e) = H (S.R e) + j ∧
    J (S.L' e) = J (S.L e) + j ∧ J (S.R' e) = J (S.R e) + i

variable [Fintype E]

theorem Chart.pair (C : S.Chart) (A : E → ℤ) (hA : ∀ e, 0 ≤ A e) :
    ∃ H J, S.Pair A H J := by
  obtain ⟨X,hX⟩ := joint C.left C.right C.good C.other (fun i => (A i.1).toNat)
  have hit (e : E) (b : Bool) : X (e,b) ↔
      C.H X (S.front (e,b)) + C.J X (S.front (e,!b)) < A e := by
    have src := hX (e,b)
    change X (e,b) ↔ count X (C.seq (S.front (e,b))) +
      count X ((C.seq (S.front (e,!b))).map flipEnd) < (A e).toNat at src
    rw [src]
    unfold H J
    have := hA e
    omega
  refine ⟨C.H X,C.J X,fun d hd => ?_,fun e => ?_⟩
  · simp [H,J,C.empty _ hd,count]
  · refine ⟨if X (e,true) then 1 else 0, if X (e,false) then 1 else 0,
        decides (hit e true),decides (hit e false),?_,?_,?_,?_⟩
    · exact C.H_add X (e,true)
    · exact C.H_add X (e,false)
    · exact C.J_add X (e,true)
    · exact C.J_add X (e,false)

theorem Pair.half {A : E → ℤ} {H J : D → ℤ} (pair : S.Pair A H J)
    (tel : S.Telescopes) : S.Solves A (fun d => ((H d : ℚ) + (J d : ℚ))/2) := by
  let F := fun d => (H d : ℚ) - (J d : ℚ)
  let M := fun d => ((H d : ℚ) + (J d : ℚ))/2
  have test (e : E) : S.term F e ≤ 0 ∧
      (0 ≤ S.term F e → Step (A e) (M (S.L e)) (M (S.R e)) (M (S.L' e)) (M (S.R' e))) := by
    obtain ⟨i,j,hi,hj,hl,hr,hl',hr'⟩ := pair.2 e
    unfold term F M
    rw [hl,hr,hl',hr']
    push_cast
    exact square hi hj
  have bound := tel F (fun d hd => by simp [F, (pair.1 d hd).1,(pair.1 d hd).2])
  refine ⟨fun d hd => by simp [(pair.1 d hd).1,(pair.1 d hd).2], fun e => (test e).2 ?_⟩
  by_contra! no
  have strict : ∑ f, S.term F f < ∑ _f : E, (0 : ℚ) :=
    sum_lt_sum (fun f _ => (test f).1) ⟨e,mem_univ _,no⟩
  rw [sum_const_zero] at strict
  exact (not_lt_of_ge bound) strict

theorem Chart.exact [Fintype D] (C : S.Chart) (A : E → ℤ) (hA : ∀ e, 0 ≤ A e) :
    (∃ N, S.Integral A N) ↔ ∀ i, ∃ P, S.Solves A P ∧ Away (P i) := by
  obtain ⟨H,J,h⟩ := C.pair A hA
  exact criterion C.telescopes ⟨_,h.half C.telescopes⟩

#print axioms Chart.telescopes
#print axioms Chart.pair
#print axioms Pair.half
#print axioms Chart.exact

end
end LECC.Threshold.Slots
