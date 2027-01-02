import LECC_SIGNED_LOCAL
import GeneralListEdgeColoringSpec

/-!
# Three-list colouring from the signed sum with deleted matching edges

A two-edge star allows a difference of any two quadratics, with the
ordinary pair reservation as a special case. Its leading coefficients
need not agree. The weights and the local tests are explicit.
-/

open LECC.General LECC.Signed Finset MvPolynomial
open scoped Classical
namespace LECC.SignedStars
noncomputable section

variable {V F R E : Type}

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.val (p : Quad) (x : ℕ) : ℤ := p.a * (x : ℤ)^2 + p.b * x + p.c

def Quad.poly (p : Quad) (i : F) : MvPolynomial F ℤ :=
  C p.a * X i ^ 2 + C p.b * X i + C p.c

def pairQuad (a b : ℕ) : Quad := ⟨1,-((a : ℤ) + b),0⟩

inductive Star (F : Type) where
  | full (i j k : F)
  | port (i j : F) (p q : Quad)

def Star.val (s : Star F) (x : F → ℕ) : ℤ :=
  match s with
  | .full i j k => ((x i : ℤ) - x j) * ((x j : ℤ) - x k) * ((x i : ℤ) - x k)
  | .port i j p q => p.val (x i) - q.val (x j)

def Star.poly (s : Star F) : MvPolynomial F ℤ :=
  match s with
  | .full i j k => (X i - X j) * (X j - X k) * (X i - X k)
  | .port i j p q => p.poly i - q.poly j

theorem evalStar (s : Star F) (x : F → ℕ) :
    eval (fun e => (x e : ℤ)) s.poly = s.val x := by
  cases s <;> simp [Star.poly, Star.val, Quad.poly, Quad.val]

def Star.arity (s : Star F) : ℕ :=
  match s with
  | .full .. => 3
  | .port .. => 2

def six {α : Type} (a b c d e f : α) (j : Fin 6) : α :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def D (i j : F) := Finsupp.single i (2 : ℕ) + Finsupp.single j 1

def Star.exp (s : Star F) : Fin 6 → F →₀ ℕ :=
  match s with
  | .full i j k => six (D i j) (D j k) (D k i) (D i k) (D j i) (D k j)
  | .port i j .. => six (Finsupp.single i 2) (Finsupp.single j 2) 0 0 0 0

def Star.wt (s : Star F) : Fin 6 → ℤ :=
  match s with
  | .full .. => six 1 1 1 (-1) (-1) (-1)
  | .port _ _ p q => six p.a (-q.a) 0 0 0 0

theorem localDeg (s : Star F) (m : Fin 6) : (s.exp m).degree ≤ s.arity := by
  have cases6 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
    revert m
    decide
  cases s <;> rcases cases6 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Star.exp,Star.arity,six,D]

private theorem monD (i j : F) (x : ℤ) :
    monomial (D i j) x = C x * X i ^ 2 * X j := by
  rw [X_pow_eq_monomial]
  change _ = C x * monomial (Finsupp.single i 2) 1 * monomial (Finsupp.single j 1) 1
  rw [C_mul_monomial,monomial_mul_monomial,mul_one,mul_one]
  rfl

private theorem mon2 (i : F) (x : ℤ) :
    monomial (Finsupp.single i 2) x = C x * X i ^ 2 := by
  rw [X_pow_eq_monomial,C_mul_monomial,mul_one]

theorem fullLeading (i j k : F) :
    part (Star.full i j k).exp (Star.full i j k).wt = (Star.full i j k).poly := by
  unfold part
  rw [Fin.sum_univ_six]
  simp [Star.exp,Star.wt,six,monD,Star.poly]
  ring

theorem portLeading (i j : F) (p q : Quad) :
    part (Star.port i j p q).exp (Star.port i j p q).wt =
      C p.a * X i ^ 2 - C q.a * X j ^ 2 := by
  unfold part
  rw [Fin.sum_univ_six]
  simp [Star.exp,Star.wt,six,mon2]
  ring

private theorem linearDeg (p : Quad) (i : F) :
    (C p.b * X i + C p.c : MvPolynomial F ℤ).totalDegree ≤ 1 := by
  apply le_trans (totalDegree_add _ _)
  apply max_le
  · apply le_trans (totalDegree_mul _ _)
    rw [totalDegree_C, totalDegree_X]
  · rw [totalDegree_C]; decide

theorem lowStar (s : Star F) :
    (s.poly - part s.exp s.wt).totalDegree < s.arity := by
  cases s with
  | full i j k => rw [fullLeading,sub_self,totalDegree_zero]; exact Nat.zero_lt_succ _
  | port i j p q =>
    rw [portLeading]
    change ((p.poly i - q.poly j) - _).totalDegree < 2
    rw [show p.poly i - q.poly j - (C p.a * X i ^ 2 - C q.a * X j ^ 2) =
      (C p.b * X i + C p.c) - (C q.b * X j + C q.c) by unfold Quad.poly; ring]
    exact Nat.lt_succ_of_le ((totalDegree_sub _ _).trans (max_le (linearDeg p i) (linearDeg q j)))

def target [Finite F] : F →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 2)

def signedSum [Fintype V] [Finite F] (s : V → Star F) : ℤ :=
  score (fun v => (s v).exp) (fun v => (s v).wt) target

theorem chooseStars [Fintype V] [Fintype F] (s : V → Star F)
    (A : F → Finset ℕ) (ha : ∀ e, 3 ≤ (A e).card)
    (count : ∑ v, (s v).arity = Fintype.card F * 2)
    (nz : signedSum s ≠ 0) :
    ∃ x : F → ℕ, (∀ e, x e ∈ A e) ∧ ∀ v, (s v).val x ≠ 0 := by
  let L (e : F) := (A e).image (fun a : ℕ => (a : ℤ))
  have big (e : F) : (target : F →₀ ℕ) e < (L e).card := by
    change 2 < ((A e).image (fun a : ℕ => (a : ℤ))).card
    rw [card_image_of_injective _ Nat.cast_injective]
    exact ha e
  have tot : ∑ v, (s v).arity = (target : F →₀ ℕ).degree := by
    rw [count,Finsupp.degree_eq_sum]
    change _ = ∑ _ : F, (2 : ℕ)
    simp
  obtain ⟨f,hf,hn⟩ := nonzeroProduct
    (fun v => (s v).exp) (fun v => (s v).wt) target
    (fun v => (s v).arity) (fun v => (s v).poly) tot
    (fun v => localDeg (s v)) (fun v => lowStar (s v)) nz L big
  have chooseNat (e : F) : ∃ z ∈ A e, (z : ℤ) = f e := mem_image.mp (hf e)
  choose x hx he using chooseNat
  refine ⟨x,hx,fun v => ?_⟩
  have heq : (fun e => (x e : ℤ)) = f := funext he
  rw [← evalStar,heq]
  exact hn v

#print axioms chooseStars

end
end LECC.SignedStars
