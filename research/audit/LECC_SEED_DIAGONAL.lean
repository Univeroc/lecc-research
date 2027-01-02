import LECC_SEED_ROWS
/-!
# Contracting the local transfers into one diagonal block
-/
namespace LECC.SeedPoles
open Finset
open LECC.K33Moments (pick)
variable {n b : Nat}

def sig (f : Exp n) := ∑ x, f x

theorem law_four : Law one sig l4 0 pick := by
  have h : (sig : Exp 4 → Int) = sum4 := by
    funext f
    simp [sig, sum4, Fin.sum_univ_succ, add_assoc]
  rw [h]
  exact law_one

theorem law_seven : Law serial sig l7 0 pick := by
  have h : (sig : Exp 7 → Int) = sum7 := by
    funext f
    simp [sig, sum7, Fin.sum_univ_succ, add_assoc]
  rw [h]
  exact law_serial

theorem law_ten : Law fork sig l10 0 pick := by
  have h : (sig : Exp 10 → Int) = sum10 := by
    funext f
    simp [sig, sum10, Fin.sum_univ_succ, add_assoc]
  rw [h]
  exact law_fork

variable {block : Star → Exp n → Int} {lam : Fin n → Int} {z : Fin n}

def localMatrix (block : Star → Exp n → Int) (b : Nat) (p : Fin (b+1)) (i j : Fin n) : R :=
  (K block pick b p.val (b-p.val) (some i) (some j) : R)

theorem localEntries (h : Law block sig lam z pick) (hb : b=1 ∨ b=2)
    (p : Fin (b+1)) (j : Fin n) :
    (∑ i, localMatrix block b p i j) = (lam j : R) ∧
    localMatrix block b p z j = if j=z ∨ p.val < b then 1 else 0 := by
  have he : p.val+(b-p.val)=b := by omega
  obtain ⟨_,_,_,total,special⟩ := h b p.val (b-p.val) hb (by omega) (by omega) j
  simp only [he, true_and, ite_true] at total special
  constructor
  · unfold localMatrix
    rw [← Int.cast_sum]
    have hmod := ZMod.intCast_mod (sig (fun i =>
        K block pick b p.val (b-p.val) (some i) (some j))) 3
    exact hmod.symm.trans (congrArg (Int.cast : Int → R) total)
  · simp only [localMatrix,special,apply_ite (Int.cast : Int → R), Int.cast_zero,Int.cast_one]

def contraction (block : Star → Exp n → Int) (g : Fin (b+1) → R) (i j : Fin n) : R :=
  ∑ p, g p * localMatrix block b p i j

theorem contracted (h : Law block sig lam z pick) (hb : b=1 ∨ b=2)
    (g : Fin (b+1) → R) (zero : ∑ p, g p = 0) (j : Fin n) :
    (∑ i, contraction block g i j) = 0 ∧
    contraction block g z j = (if j = z then 0 else -g (Fin.last b)) := by
  constructor
  · unfold contraction
    rw [sum_comm]
    simp only [← mul_sum, fun p => (localEntries h hb p j).1, ← sum_mul, zero, zero_mul]
  · unfold contraction
    simp only [fun p => (localEntries h hb p j).2]
    by_cases e : j=z
    · simp [e,zero]
    · have ht (p : Fin (b+1)) :
          g p * (if j = z ∨ p.val < b then 1 else 0) =
          g p - (if p = Fin.last b then g p else 0) := by
        by_cases l : p.val < b
        · have ne : p ≠ Fin.last b := by intro eq; rw [eq,Fin.val_last] at l; omega
          simp [ne,l]
        · simp [Fin.eq_last_of_not_lt l, e]
      simp only [ht,sum_sub_distrib,zero,Fintype.sum_ite_eq',zero_sub,ite_eq_right e]


/-- One entire diagonal block, with the gain usable at its designated end. -/
inductive Diagonal : ∀ n, (Fin n → Fin n → R) → Fin n → R → Prop
  | single : Diagonal 1 (fun _ _ => 0) 0 1
  | linked {n b : Nat} {block : Star → Exp n → Int} {lam : Fin n → Int} {z : Fin n}
      (h : Law block sig lam z pick) (hb : b=1 ∨ b=2) (len : (n : R) = 1)
      (g : Fin (b+1) → R) (zero : ∑ p, g p = 0) :
      Diagonal n (contraction block g) z (-g (Fin.last b))

theorem Diagonal.properties {M : Fin n → Fin n → R} {d : R} (h : Diagonal n M z d) :
    (n : R) = 1 ∧ ∀ j, (∑ i, M i j) = 0 ∧ M z j = if j = z then 0 else d := by
  cases h with
  | single =>
    simp only [Nat.cast_one,true_and,sum_const_zero]
    intro j
    rw [Subsingleton.elim j 0]
    simp
  | linked h hb len g zero => exact ⟨len,contracted h hb g zero⟩

variable {I : Type} {N : I → ℕ} {A : I → I → R}
  {B : Block (fun i => Fin (N i))} {Z : (i : I) → Fin (N i)} {gain : I → R}

structure Transfer (A : I → I → R) (B : Block (fun i => Fin (N i)))
    (Z : (i : I) → Fin (N i)) (gain : I → R) : Prop where
  zero : ∀ i, A i i = 0
  cross : ∀ i j, i ≠ j → ∀ x y, B i x j y = A i j
  linked : ∀ i, Diagonal (N i) (fun x y => B i x i y) (Z i) (gain i)

theorem Transfer.blocks (h : Transfer A B Z gain) : Blocks A B := by
  refine ⟨?_,h.cross,?_⟩
  · intro i
    rw [Fintype.card_fin]
    exact (h.linked i).properties.1
  · intro i j
    rw [h.zero]
    exact ((h.linked i).properties.2 j).1

theorem Transfer.pin (h : Transfer A B Z gain) {i : I} (ne : gain i ≠ 0) :
    Pin A B i (Z i) := by
  refine ⟨gain i,ne,?_⟩
  intro j
  rw [h.zero,zero_add]
  exact ((h.linked i).properties.2 j).2

variable [Fintype I] [DecidableEq I]

theorem Transfer.pair (h : Transfer A B Z gain) {i k : I}
    (row : HasRow A (fun j => delta i j + delta k j))
    (hi : gain i ≠ 0) (hk : gain k ≠ 0)
    {L : (i : I) → Fin (N i) → Finset ℕ} (w : (L i (Z i)).Nonempty) :
    ¬ ∀ c, Kills B (col L c) :=
  excludePair row h.blocks (h.pin hi) (h.pin hk) w

#print axioms Diagonal.properties
#print axioms Transfer.blocks
#print axioms Transfer.pin
#print axioms Transfer.pair

#print axioms law_four
#print axioms law_seven
#print axioms law_ten
#print axioms localEntries
#print axioms contracted
end LECC.SeedPoles