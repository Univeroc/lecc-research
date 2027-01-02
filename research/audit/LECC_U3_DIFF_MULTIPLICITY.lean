import LECC_U3_DIFF_COLUMNS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.EquivFin

/-!
Decompose a finite bipartite multigraph given by multiplicities.
The number of places at each left vertex is d; right vertices have at most d.
A specified first matching may be kept when it covers every full right vertex.
-/

noncomputable section
namespace U3DiffPrivate.RowCore.Matrix
open Finset U3DiffOverlap.Columns
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {d : ℕ}
    {M : A → B → ℕ}

theorem support_matching (M : A → B → ℕ) (pos : 0 < d)
    (left : ∀ a, d ≤ ∑ b, M a b) (right : ∀ b, ∑ a, M a b ≤ d) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, 0 < M a (f a) := by
  let P (a : A) := univ.filter (fun b => 0 < M a b)
  have good (S : Finset A) : S.card ≤ (S.biUnion P).card := by
    let T := S.biUnion P
    have full (a : A) (ha : a ∈ S) : d ≤ ∑ b ∈ T, M a b := by
      refine (left a).trans_eq (sum_subset (subset_univ T) ?_).symm
      intro b mb miss
      by_contra bad
      exact miss (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mb,Nat.pos_of_ne_zero bad⟩⟩)
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      S.card * d = ∑ _ ∈ S, d := by simp
      _ ≤ ∑ a ∈ S, ∑ b ∈ T, M a b := sum_le_sum full
      _ = ∑ b ∈ T, ∑ a ∈ S, M a b := sum_comm
      _ ≤ ∑ _ ∈ T, d :=
        sum_le_sum (fun b _ => (sum_le_sum_of_subset (subset_univ S)).trans (right b))
      _ = T.card * d := by simp
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp good
  exact ⟨f,inj,fun a => (mem_filter.mp (ok a)).2⟩

structure Fits (M : A → B → ℕ) (d : ℕ) : Prop where
  left : ∀ a, ∑ b, M a b = d
  right : ∀ b, ∑ a, M a b ≤ d

structure First (M : A → B → ℕ) (d : ℕ) (f : A → B) : Prop where
  inj : Function.Injective f
  valid : ∀ a, 0 < M a (f a)
  cover : ∀ b, ∑ a, M a b = d → ∃ a, f a = b

theorem Fits.first (h : Fits M d) (pos : 0 < d) : ∃ f, First M d f := by
  obtain ⟨f,inj,ok⟩ := support_matching M pos (fun a => (h.left a).ge) h.right
  let T := univ.filter (fun b => ∑ a, M a b = d)
  let R (b : T) (a : A) := M a b
  have bound (a : A) : ∑ b, R b a ≤ d := by
    rw [← h.left a]
    have ut : (univ : Finset T).image (fun b => b.val) ⊆ (univ : Finset B) := subset_univ _
    have r := sum_le_sum_of_subset (f := M a) ut
    rw [sum_image (Subtype.val_injective.injOn)] at r
    exact r
  obtain ⟨g,jg,og⟩ := support_matching R pos
    (fun b => (mem_filter.mp b.property).2.ge) bound
  let P (a : A) := univ.filter (fun b => 0 < M a b)
  obtain ⟨w,iw,mw,cw⟩ := combine P (fun b : T => b.val) Subtype.val_injective
    f inj (fun a => mem_filter.mpr ⟨mem_univ _,ok a⟩)
    g jg (fun b => mem_filter.mpr ⟨mem_univ _,og b⟩)
  exact ⟨w,iw,fun a => (mem_filter.mp (mw a)).2,
    fun b hb => cw ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩⟩

def step (M : A → B → ℕ) (f : A → B) (a : A) (b : B) : ℕ :=
  M a b - if f a = b then 1 else 0

theorem First.step_fit {f : A → B} (h : Fits M (d+1)) (first : First M (d+1) f) :
    Fits (step M f) d := by
  have le (a b) : (if f a = b then 1 else 0) ≤ M a b := by
    split
    next eq => subst b; exact first.valid a
    exact Nat.zero_le _
  constructor
  · intro a
    unfold step
    rw [sum_tsub_distrib _ (fun b _ => le a b),h.left]
    simp
  · intro b
    unfold step
    rw [sum_tsub_distrib _ (fun a _ => le a b)]
    rcases (h.right b).eq_or_lt with eq|lt
    · obtain ⟨c,hc⟩ := first.cover b eq
      have one : 1 ≤ ∑ a, if f a = b then 1 else 0 := by
        have sm := single_le_sum (f := fun a => if f a = b then 1 else (0 : ℕ))
          (fun _ _ => Nat.zero_le _) (mem_univ c)
        rw [ite_eq_left hc] at sm
        exact sm
      omega
    omega

def count (F : Fin d → A → B) (a : A) (b : B) : ℕ :=
  ∑ j, if F j a = b then 1 else 0

structure Board (M : A → B → ℕ) (F : Fin d → A → B) : Prop where
  inj : ∀ j, Function.Injective (F j)
  exact_count : ∀ a b, count F a b = M a b

omit [Fintype B] in
theorem First.lift {f : A → B} {F : Fin d → A → B} (first : First M (d+1) f)
    (ok : Board (step M f) F) : Board M (Fin.cons f F : Fin (d+1) → A → B) := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => simpa using first.inj
    | succ j => simpa using ok.inj j
  · intro a b
    rw [count,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change (if f a = b then 1 else 0) + count F a b = M a b
    rw [ok.exact_count,step]
    split
    next eq => subst b; have := first.valid a; omega
    omega

theorem Fits.decompose (h : Fits M d) : ∃ F : Fin d → A → B, Board M F := by
  induction d generalizing M with
  | zero =>
    refine ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩
    intro a b
    have s := single_le_sum (f := M a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    rw [h.left] at s
    simp [count,Nat.eq_zero_of_le_zero s]
  | succ d ih =>
    obtain ⟨f,hf⟩ := h.first (Nat.succ_pos _)
    obtain ⟨F,ok⟩ := ih (hf.step_fit h)
    exact ⟨_,hf.lift ok⟩

theorem First.decompose {f : A → B} (h : Fits M (d+1)) (hh : First M (d+1) f) :
    ∃ F : Fin (d+1) → A → B, Board M F ∧ F 0 = f := by
  obtain ⟨F,ok⟩ := (hh.step_fit h).decompose
  exact ⟨_,hh.lift ok,by simp⟩

omit [Fintype A] [Fintype B] in
theorem Board.freq {F : Fin d → A → B} (h : Board M F) (a : A) (b : B) :
    (univ.filter (fun j => F j a = b)).card = M a b := by
  rw [← h.exact_count,count,← sum_filter]
  simp

omit [Fintype A] [Fintype B] in
theorem Board.hit {F : Fin d → A → B} (h : Board M F) (j : Fin d) (a : A) :
    0 < M a (F j a) := by
  rw [← h.freq]
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

#print axioms Fits.decompose
#print axioms First.decompose

end U3DiffPrivate.RowCore.Matrix
end
