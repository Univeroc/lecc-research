import LECC_SIGNED_LOCAL
import GeneralListEdgeColoringSpec
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Linear factors with different scales on two incidences

The signed sum is eliminated by evaluating its coefficient at zero in the
auxiliary parameter. The list labels are recovered by evaluating their
individual encodings at one. The edge labels, numbers of comparisons and
list sizes are arbitrary. A pair of parallel edges may be compared twice.
-/

open LECC.General LECC.Signed MvPolynomial Finset
open scoped Classical
namespace LECC.Scales
noncomputable section
variable {V E I : Type}

abbrev K := Polynomial ℤ
def power (n : ℕ) : K := Polynomial.X ^ n

@[simp] theorem power_one (n : ℕ) : Polynomial.eval 1 (power n) = 1 := by
  simp [power]

@[simp] theorem power_zero {n : ℕ} (h : 0 < n) : Polynomial.eval 0 (power n) = 0 := by
  simp [power, zero_pow h.ne']

def exponent (a b : I → E) (i : I) (t : Bool) : E →₀ ℕ :=
  Finsupp.single (if t then b i else a i) 1

def weight (d : I → ℕ) (i : I) (t : Bool) : K :=
  if t then - power (d i) else 1

def lin (a b : I → E) (d : I → ℕ) (q : I → K) (i : I) : MvPolynomial E K :=
  X (a i) - C (power (d i)) * X (b i) + C (q i)

theorem monSingle (e : E) (s : K) :
    monomial (Finsupp.single e 1) s = C s * X e := by
  rw [show (X e : MvPolynomial E K) = monomial (Finsupp.single e 1) 1 by rfl,
    C_mul_monomial, mul_one]

theorem lowLin (a b : I → E) (d : I → ℕ) (q : I → K) (i : I) :
    (lin a b d q i - part (exponent a b i) (weight d i)).totalDegree < 1 := by
  have hp : part (exponent a b i) (weight d i) =
      X (a i) - C (power (d i)) * X (b i) := by
    simp [part, exponent, weight, monSingle, sub_eq_add_neg, add_comm]
    ring
  rw [hp, lin, add_sub_cancel_left, totalDegree_C]
  decide

variable [Fintype I]

def load (a : I → E) : E →₀ ℕ := ∑ i, Finsupp.single (a i) 1

theorem load_apply (a : I → E) (e : E) :
    load a e = (univ.filter fun i => a i = e).card := by
  simp [load, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem unitScore (a b : I → E) (d : I → ℕ) (hd : ∀ i, 0 < d i) :
    score (exponent a b) (weight d) (load a) ≠ 0 := by
  let π := Polynomial.evalRingHom (0 : ℤ)
  let z : I → Bool := fun _ => false
  have value : π (score (exponent a b) (weight d) (load a)) = 1 := by
    unfold score
    rw [map_sum, sum_eq_single z]
    · have eq : ∑ i, exponent a b i (z i) = load a := rfl
      rw [ite_eq_left eq]
      simp [z, weight]
    · intro w _ hw
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
      have ht : w i = true := by simpa [z] using hi
      split
      · rw [map_prod]
        apply prod_eq_zero (mem_univ i)
        change Polynomial.eval 0 (weight d i (w i)) = 0
        rw [ht]
        simp [weight, power_zero (hd i)]
      · exact map_zero _
    · intro h
      exact (h (mem_univ _)).elim
  intro hz
  rw [hz, map_zero] at value
  exact zero_ne_one value

/-- Coverage only needs to include comparisons for pairs sharing a colour. -/
def Covers (g : E → Sym2 V) (L : E → Finset ℕ) (a b : I → E) : Prop :=
  ∀ e f, Adj g e f → ∀ c ∈ L e, c ∈ L f →
    ∃ i, (a i = e ∧ b i = f) ∨ (a i = f ∧ b i = e)

def Aligned (L : E → Finset ℕ) (a b : I → E) (d : I → ℕ) (Y : E → ℕ → K) : Prop :=
  ∀ i, ∀ c ∈ L (a i), c ∈ L (b i) → ∀ c' ∈ L (a i), c' ∈ L (b i) →
    Y (a i) c - Y (a i) c' = power (d i) * (Y (b i) c - Y (b i) c')

omit [Fintype I] in
theorem offsets {L : E → Finset ℕ} {a b : I → E} {d : I → ℕ} {Y : E → ℕ → K}
    (H : Aligned L a b d Y) :
    ∃ q : I → K, ∀ i, ∀ c ∈ L (a i), c ∈ L (b i) →
      Y (a i) c - power (d i) * Y (b i) c + q i = 0 := by
  have one (i : I) : ∃ r : K, ∀ c ∈ L (a i), c ∈ L (b i) →
      Y (a i) c - power (d i) * Y (b i) c + r = 0 := by
    by_cases h : ∃ x ∈ L (a i), x ∈ L (b i)
    · obtain ⟨x,hx,hx'⟩ := h
      refine ⟨power (d i) * Y (b i) x - Y (a i) x,?_⟩
      intro c hc hc'
      calc
        _ = (Y (a i) c - Y (a i) x) - power (d i) * (Y (b i) c - Y (b i) x) := by ring
        _ = 0 := sub_eq_zero.mpr (H i c hc hc' x hx hx')
    exact ⟨0, fun c hc hc' => (h ⟨c,hc,hc'⟩).elim⟩
  exact Classical.axiomOfChoice one

/-- The comparison test yields a colouring in the original graph and lists. -/
theorem colour [Finite E] {g : E → Sym2 V} {L : E → Finset ℕ}
    (a b : I → E) (d : I → ℕ) (Y : E → ℕ → K)
    (cov : Covers g L a b) (hd : ∀ i, 0 < d i)
    (cap : ∀ e, load a e < (L e).card)
    (name : ∀ e, ∀ c ∈ L e, Polynomial.eval 1 (Y e c) = (c : ℤ))
    (H : Aligned L a b d Y) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨q,hq⟩ := offsets H
  let S := fun e => (L e).image (Y e)
  have big (e : E) : load a e < (S e).card := by
    have inj : Set.InjOn (Y e) (L e) := by
      intro c hc x hx he
      have h := congrArg (Polynomial.eval (1 : ℤ)) he
      rw [name e c hc, name e x hx] at h
      exact Nat.cast_injective (R := ℤ) h
    unfold S
    rw [card_image_of_injOn inj]
    exact cap e
  have tot : (∑ _ : I, (1 : ℕ)) = (load a).degree := by rw [load, map_sum]; simp
  have deg : ∀ i j, (exponent a b i j).degree ≤ 1 := by simp [exponent]
  obtain ⟨x,hx,hval⟩ := nonzeroProduct (exponent a b) (weight d) (load a)
    (fun _ => 1) (lin a b d q) tot deg (lowLin a b d q) (unitScore a b d hd) S big
  have pre (e : E) : ∃ c ∈ L e, Y e c = x e := mem_image.mp (hx e)
  choose f hf he using pre
  have good (i : I) : f (a i) ≠ f (b i) := by
    intro hi
    apply hval i
    rw [lin, eval_add, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_X,
      ← he, ← he, ← hi]
    exact hq i _ (hf _) (hi.symm ▸ hf (b i))
  refine ⟨f,?_,hf⟩
  intro e e' h heq
  obtain ⟨i,hi⟩ := cov e e' h _ (hf e) (heq.symm ▸ hf e')
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact good i heq
  · exact good i heq.symm

#print axioms unitScore
#print axioms colour

end
end LECC.Scales
