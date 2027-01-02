import LECC_BOUNDARY_PRODUCT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two independent three-port certificates

The four possible leading pieces are constants, zero-sum linear forms,
zero-sum combinations of X^2+YZ and its cyclic images, and the alternating
determinant. We exhibit a coefficient in the box using exact rational identities.
-/
noncomputable section
namespace LECC.Boundary.Three
open Finsupp MvPolynomial Finset LECC.General
open scoped Classical

abbrev Ix := Fin 3
abbrev P := Poly Ix
def idx (i j k : ℕ) : Exps Ix :=
  single 0 i + single 1 j + single 2 k

theorem idx_eq {i j k l m n : ℕ} : idx i j k = idx l m n ↔ i = l ∧ j = m ∧ k = n := by
  constructor
  · intro h
    have e0 := DFunLike.congr_fun h (0 : Ix)
    have e1 := DFunLike.congr_fun h (1 : Ix)
    have e2 := DFunLike.congr_fun h (2 : Ix)
    simp [idx] at e0 e1 e2
    exact ⟨e0,e1,e2⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem idx_degree (i j k : ℕ) : (idx i j k).degree = i + j + k := by
  simp [idx, degree_single]

theorem idx_bound {i j k : ℕ} (h : i < 3 ∧ j < 3 ∧ k < 3) (s : Ix) :
    idx i j k s < 3 := by
  fin_cases s <;> simp [idx,h.1,h.2.1,h.2.2]

def term (i j k : ℕ) (a : ℚ) : P := monomial (idx i j k) a

theorem term_mul (i j k l m n : ℕ) (a b : ℚ) :
    term i j k a * term l m n b = term (i+l) (j+m) (k+n) (a*b) := by
  unfold term
  rw [monomial_mul_monomial]
  congr 2
  simp only [idx,single_add]
  ac_rfl

theorem term_coeff (i j k l m n : ℕ) (a : ℚ) :
    (term i j k a).coeff (idx l m n) = if i=l ∧ j=m ∧ k=n then a else 0 := by
  simp only [term,coeff_monomial,idx_eq]

theorem term_bound (i j k : ℕ) (a : ℚ) : (term i j k a).totalDegree ≤ i+j+k := by
  rw [← idx_degree]
  exact totalDegree_monomial_le (idx i j k) a

def scalar (s : ℚ) := term 0 0 0 s
def lin (a b : ℚ) := term 1 0 0 a + term 0 1 0 b + term 0 0 1 (-a-b)
def quad (a b : ℚ) := term 2 0 0 a + term 0 2 0 b + term 0 0 2 (-a-b) +
    term 0 1 1 a + term 1 0 1 b + term 1 1 0 (-a-b)
def det (s : ℚ) := term 0 1 2 s + term 0 2 1 (-s) + term 1 0 2 (-s) +
    term 1 2 0 s + term 2 0 1 s + term 2 1 0 (-s)

theorem scalar_bound (s : ℚ) : (scalar s).totalDegree ≤ 0 :=
  term_bound 0 0 0 s

theorem lin_bound (a b : ℚ) : (lin a b).totalDegree ≤ 1 := by
  unfold lin
  repeat' first | exact term_bound _ _ _ _ | apply (totalDegree_add _ _).trans; apply max_le

theorem quad_bound (a b : ℚ) : (quad a b).totalDegree ≤ 2 := by
  unfold quad
  repeat' first | exact term_bound _ _ _ _ | apply (totalDegree_add _ _).trans; apply max_le

theorem det_bound (s : ℚ) : (det s).totalDegree ≤ 3 := by
  unfold det
  repeat' first | exact term_bound _ _ _ _ | apply (totalDegree_add _ _).trans; apply max_le

def Hit (A : P) (n : ℕ) := ∃ t : Exps Ix, t.degree = n ∧ (∀ i, t i < 3) ∧ A.coeff t ≠ 0

theorem miss {A : P} {n : ℕ} (bad : ¬ Hit A n) (i j k : ℕ)
    (h : i+j+k = n ∧ i < 3 ∧ j < 3 ∧ k < 3) :
    A.coeff (idx i j k) = 0 := by
  by_contra nz
  exact bad ⟨idx i j k,(idx_degree i j k).trans h.1,idx_bound h.2,nz⟩

theorem noPair {a b c d : ℚ} (ab : a ≠ 0 ∨ b ≠ 0) (cd : c ≠ 0 ∨ d ≠ 0)
    (ac : a*c = 0) (bd : b*d = 0) (cross : a*d+b*c = 0) : False := by
  rcases ab with ha|hb
  · obtain rfl := (mul_eq_zero.mp ac).resolve_left ha
    have hd := cd.resolve_left (by simp)
    simp [ha,hd] at cross
  obtain rfl := (mul_eq_zero.mp bd).resolve_left hb
  have hc := cd.resolve_right (by simp)
  simp [hb,hc] at cross

theorem hit00 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Hit (scalar a * scalar c) 0 := by
  by_contra h
  have h1 := miss h 0 0 0 (by decide)
  simp [scalar,term_mul,term_coeff,-mul_eq_zero] at h1
  exact mul_ne_zero ha hc (by linarith only [h1])

theorem hit10 {a b c : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0) :
    Hit (lin a b * scalar c) 1 := by
  by_contra h
  have h1 := miss h 1 0 0 (by decide)
  have h2 := miss h 0 1 0 (by decide)
  simp [lin,scalar,add_mul,term_mul,term_coeff,-mul_eq_zero] at h1 h2
  rcases hab with ha|hb
  · exact mul_ne_zero ha hc (by linarith only [h1,h2])
  exact mul_ne_zero hb hc (by linarith only [h1,h2])

theorem hit11 {a b c d : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    Hit (lin a b * lin c d) 2 := by
  by_contra h
  have h1 := miss h 2 0 0 (by decide)
  have h2 := miss h 0 2 0 (by decide)
  have h3 := miss h 1 1 0 (by decide)
  simp [lin,mul_add,add_mul,term_mul,term_coeff,-mul_eq_zero] at h1 h2 h3
  exact noPair hab hcd (by linarith only [h1,h2,h3]) (by linarith only [h1,h2,h3])
    (by linarith only [h1,h2,h3])

theorem hit20 {a b c : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0) :
    Hit (quad a b * scalar c) 2 := by
  by_contra h
  have h1 := miss h 2 0 0 (by decide)
  have h2 := miss h 0 2 0 (by decide)
  simp [quad,scalar,add_mul,term_mul,term_coeff,-mul_eq_zero] at h1 h2
  rcases hab with ha|hb
  · exact mul_ne_zero ha hc (by linarith only [h1,h2])
  exact mul_ne_zero hb hc (by linarith only [h1,h2])

theorem hit21 {a b c d : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    Hit (quad a b * lin c d) 3 := by
  by_contra h
  have h1 := miss h 0 1 2 (by decide)
  have h2 := miss h 0 2 1 (by decide)
  have h3 := miss h 2 0 1 (by decide)
  have h4 := miss h 2 1 0 (by decide)
  simp [quad,lin,mul_add,add_mul,term_mul,term_coeff] at h1 h2 h3 h4
  exact noPair hab hcd (by linarith only [h1,h2,h3,h4]) (by linarith only [h1,h2,h3,h4])
    (by linarith only [h1,h2,h3,h4])

theorem hit22 {a b c d : ℚ} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    Hit (quad a b * quad c d) 4 := by
  by_contra h
  have h1 := miss h 0 2 2 (by decide)
  have h2 := miss h 2 0 2 (by decide)
  have h3 := miss h 2 1 1 (by decide)
  simp [quad,mul_add,add_mul,term_mul,term_coeff] at h1 h2 h3
  exact noPair hab hcd (by linarith only [h1,h2,h3]) (by linarith only [h1,h2,h3])
    (by linarith only [h1,h2,h3])

theorem hit30 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Hit (det a * scalar c) 3 := by
  by_contra h
  have h1 := miss h 0 1 2 (by decide)
  simp [det,scalar,add_mul,term_mul,term_coeff,-mul_eq_zero] at h1
  exact mul_ne_zero ha hc (by linarith only [h1])

theorem hit31 {a c d : ℚ} (ha : a ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    Hit (det a * lin c d) 4 := by
  by_contra h
  have h1 := miss h 0 2 2 (by decide)
  have h2 := miss h 1 1 2 (by decide)
  simp [det,lin,mul_add,add_mul,term_mul,term_coeff] at h1 h2
  rcases hcd with hc|hd
  · exact mul_ne_zero ha hc (by linarith only [h1,h2])
  exact mul_ne_zero ha hd (by linarith only [h1,h2])

theorem hit32 {a c d : ℚ} (ha : a ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0) :
    Hit (det a * quad c d) 5 := by
  by_contra h
  have h1 := miss h 1 2 2 (by decide)
  have h2 := miss h 2 1 2 (by decide)
  simp [det,quad,mul_add,add_mul,term_mul,term_coeff] at h1 h2
  rcases hcd with hc|hd
  · exact mul_ne_zero ha hc (by linarith only [h1,h2])
  exact mul_ne_zero ha hd (by linarith only [h1,h2])

theorem hit33 {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Hit (det a * det c) 6 := by
  by_contra h
  have h1 := miss h 2 2 2 (by decide)
  simp [det,mul_add,add_mul,term_mul,term_coeff] at h1
  exact mul_ne_zero ha hc (by linarith only [h1])


inductive Piece where
  | con (a : ℚ) (ha : a ≠ 0)
  | line (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0)
  | square (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0)
  | cube (a : ℚ) (ha : a ≠ 0)

def Piece.pol : Piece → P
  | .con a _ => scalar a
  | .line a b _ => lin a b
  | .square a b _ => quad a b
  | .cube a _ => det a

def Piece.level : Piece → ℕ
  | .con _ _ => 0
  | .line _ _ _ => 1
  | .square _ _ _ => 2
  | .cube _ _ => 3

theorem Piece.bound (A : Piece) : A.pol.totalDegree ≤ A.level := by
  cases A with
  | con a _ => exact scalar_bound a
  | line a b _ => exact lin_bound a b
  | square a b _ => exact quad_bound a b
  | cube a _ => exact det_bound a

theorem Piece.alive (A B : Piece) : Hit (A.pol * B.pol) (A.level+B.level) := by
  cases A <;> cases B
  · exact hit00 (by assumption) (by assumption)
  · rw [mul_comm,add_comm]
    exact hit10 (by assumption) (by assumption)
  · rw [mul_comm,add_comm]
    exact hit20 (by assumption) (by assumption)
  · rw [mul_comm,add_comm]
    exact hit30 (by assumption) (by assumption)
  · exact hit10 (by assumption) (by assumption)
  · exact hit11 (by assumption) (by assumption)
  · rw [mul_comm,add_comm]
    exact hit21 (by assumption) (by assumption)
  · rw [mul_comm,add_comm]
    exact hit31 (by assumption) (by assumption)
  · exact hit20 (by assumption) (by assumption)
  · exact hit21 (by assumption) (by assumption)
  · exact hit22 (by assumption) (by assumption)
  · rw [mul_comm,add_comm]
    exact hit32 (by assumption) (by assumption)
  · exact hit30 (by assumption) (by assumption)
  · exact hit31 (by assumption) (by assumption)
  · exact hit32 (by assumption) (by assumption)
  · exact hit33 (by assumption) (by assumption)

def Leading (R : P) : Prop :=
  ∃ (A : Piece) (U : P), R = A.pol + U ∧ (U = 0 ∨ U.totalDegree < A.level)

theorem upBound {A : Piece} {U : P} (h : U = 0 ∨ U.totalDegree < A.level) :
    (A.pol + U).totalDegree ≤ A.level := by
  apply (totalDegree_add _ _).trans
  apply max_le A.bound
  rcases h with rfl|lt
  · simp
  exact le_of_lt lt

theorem noEffect {U R : P} {t : Exps Ix} {m n : ℕ}
    (u : U = 0 ∨ U.totalDegree < m) (r : R.totalDegree ≤ n) (eq : t.degree = m+n) :
    (U * R).coeff t = 0 := by
  rcases u with rfl|hu
  · simp
  by_contra h
  have le := (expBound (MvPolynomial.mem_support_iff.mpr h)).trans (totalDegree_mul U R)
  omega

theorem productFits {R S : P} (r : Leading R) (s : Leading S) : Fits (R * S) 3 := by
  obtain ⟨A,U,rfl,hU⟩ := r
  obtain ⟨B,V,rfl,hV⟩ := s
  obtain ⟨t,eq,box,hit⟩ := A.alive B
  have good : ((A.pol + U) * (B.pol + V)).coeff t ≠ 0 := by
    rw [add_mul,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      noEffect hU (upBound hV) eq,mul_comm A.pol V,noEffect hV A.bound (eq.trans (add_comm _ _)),
      add_zero,add_zero]
    exact hit
  refine ⟨t,good,le_antisymm ?_ (expBound (MvPolynomial.mem_support_iff.mpr good)),box⟩
  rw [eq]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (upBound hU) (upBound hV))

theorem glueThree {V W E F : Type} (g : E → Sym2 V) (b : Ix → V) (L : E → Finset ℕ)
    (h : F → Sym2 W) (d : Ix → W) (M : F → Finset ℕ)
    {z : ℕ → ℚ} (hz : Function.Injective z) {R S : P}
    (a : Reads g b L z R) (c : Reads h d M z S)
    (r : Leading R) (s : Leading S)
    (T : Ix → Finset ℕ) (sz : ∀ i, 3 ≤ (T i).card) :
    ∃ f, Proper (sewn g b h d) f ∧ ∀ e, f e ∈ Sum.elim (Sum.elim L M) T e :=
  glueCut g b L h d M hz a c (productFits r s) T sz

#print axioms Piece.alive
#print axioms productFits
#print axioms glueThree
end LECC.Boundary.Three
end
