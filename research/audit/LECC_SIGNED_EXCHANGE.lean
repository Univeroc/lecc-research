import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Two marked edges — extracting overlaps and whole list classes
The analytic identity and signed row moments are explicit inputs.
The ring may have zero divisors. No division by a nonzero weight is used.
-/

noncomputable section
namespace LECC.Exchange
open Finset Polynomial
variable {I E R : Type} [CommRing R]
open scoped Classical

/-- Scalar step from the integer identity after mapping into a ring in
which k-1 vanishes. -/
theorem residue (p k q r x y w u v z n s t : R)
    (pk : p = 0) (kk : k = p + 1) (qk : q = k - 2)
    (h : p*r + (y-v)*(s*n-k*t) + n*(q*(y*u-x*v)-k*(w-z)) = 0) :
    (y-v)*(s*n-t) = n*(y*u-x*v+w-z) := by
  rw [qk,kk,pk] at h
  apply sub_eq_zero.mp
  calc
    _ = 0*r + (y-v)*(s*n-(0+1)*t) + n*((0+1-2)*(y*u-x*v)-(0+1)*(w-z)) := by ring
    _ = 0 := h

/-- Elementary symmetric polynomials after setting names outside S to zero. -/
def gen (A S : Finset I) (z : I → R) : R[X] :=
  ∏ i ∈ S, (1 + C (if i ∈ A then z i else 0) * X)

def el (A S : Finset I) (z : I → R) (j : ℕ) : R := (gen A S z).coeff j

@[simp] theorem el_empty (A : Finset I) (z : I → R) (j : ℕ) :
    el A ∅ z (j+1) = 0 := by simp [el, gen,coeff_one]

@[simp] theorem el_zero (A S : Finset I) (z : I → R) :
    el A S z 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [el,gen]
  | @insert a S ha ih =>
    unfold el gen at *
    rw [prod_insert ha, add_mul, one_mul, mul_right_comm _ X, coeff_add, coeff_mul_X_zero, ih, add_zero]

theorem el_next (A S : Finset I) (z : I → R) (j : ℕ) (a : I) (ha : a ∉ S) :
    el A (insert a S) z (j+1) =
      el A S z (j+1) + (if a ∈ A then z a else 0) * el A S z j := by
  unfold el gen
  rw [prod_insert ha,add_mul,one_mul,mul_right_comm _ X,coeff_add,coeff_mul_X,coeff_C_mul]

/-- Equation (9) restricted to finitely many nonzero variables.
n = ν(e,f), V the coefficient function of Uν−T. -/
def Constraint (A B : Finset I) (n : R) (V : I → R) : Prop :=
  ∀ (S : Finset I) (z : I → R[X]),
    (el A S z 2 - el B S z 2) * (∑ i ∈ S, C (V i) * z i) =
       C n * (el A S z 2 * el B S z 1 - el A S z 1 * el B S z 2 +
              el A S z 3 - el B S z 3)

variable {A B : Finset I} {n : R} {V : I → R}

theorem Constraint.reverse (h : Constraint A B n V) : Constraint B A n V := by
  intro S z
  have h' := h S z
  rw [← neg_sub, neg_mul, h']
  ring

theorem Constraint.pair (h : Constraint A B n V) {a b : I}
    (ha : a ∈ A) (ha' : a ∉ B) (hb : b ∈ A) (ne : a ≠ b) :
    V a = 0 ∧ V b = if b ∈ B then n else 0 := by
  have h' := h (insert a (insert b ∅)) (fun i => if i = a then X else 1)
  have ab : a ∉ insert b (∅ : Finset I) := by simp [ne]
  have be : b ∉ (∅ : Finset I) := notMem_empty b
  have eq : (X : R[X]) * (C (V a) * X + C (V b)) =
      C (if b ∈ B then n else 0) * X := by
    by_cases ib : b ∈ B <;>
      simpa only [sum_insert ab, sum_insert be, sum_empty, el_next, ab, be, el_zero, el_empty,
        ha, ha', hb, ib, ne, ne.symm, ite_true, ite_false, not_false_eq_true,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, sub_zero, map_zero] using h'
  constructor
  · have q := congrArg (fun f : R[X] => f.coeff 2) eq
    simpa [coeff_X_mul, coeff_add, coeff_C_mul_X,coeff_C] using q
  · have q := congrArg (fun f : R[X] => f.coeff 1) eq
    simpa [coeff_X_mul, coeff_add, coeff_C_mul_X,coeff_C] using q

theorem Constraint.inside (h : Constraint A B n V)
    (size : 2 ≤ A.card) (ne : A ≠ B) (same : A.card = B.card)
    {b : I} (hb : b ∈ A) : V b = if b ∈ B then n else 0 := by
  obtain ⟨a, ha⟩ := (sdiff_nonempty (s := A) (t := B)).mpr
    (fun hsub => ne (eq_of_subset_of_card_le hsub same.ge))
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  by_cases ab : a = b
  · subst a
    obtain ⟨c,hc,bc⟩ : ∃ c ∈ A, b ≠ c := by
      by_contra! no
      have one := (card_le_one_iff (s := A)).mpr (fun {i j} hi hj => (no i hi).symm.trans (no j hj))
      omega
    rw [ite_eq_right ha']
    exact (h.pair ha ha' hc bc).1
  exact (h.pair ha ha' hb ab).2

theorem Constraint.close (h : Constraint A B n V)
    (size : 2 ≤ A.card) (same : A.card = B.card) (nz : n ≠ 0) :
    (A \ B).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  by_contra ab
  have ne : A ≠ B := fun e => ha' (e ▸ ha)
  obtain ⟨c,hc⟩ := (sdiff_nonempty (s := B) (t := A)).mpr
    (fun hsub => ne (eq_of_subset_of_card_le hsub same.le).symm)
  obtain ⟨hc,hc'⟩ := mem_sdiff.mp hc
  have ac : a ≠ c := by intro e; exact hc' (e ▸ ha)
  have bc : b ≠ c := by intro e; exact hc' (e ▸ hb)
  have va := h.inside size ne same ha
  have vb := h.inside size ne same hb
  have vc := h.reverse.inside (same ▸ size) ne.symm same.symm hc
  rw [ite_eq_right ha'] at va
  rw [ite_eq_right hb'] at vb
  rw [ite_eq_right hc'] at vc
  have r := h (insert a (insert b (insert c ∅))) (fun _ => 1)
  have h1 : a ∉ insert b (insert c (∅ : Finset I)) := by simp [ab,ac]
  have h2 : b ∉ insert c (∅ : Finset I) := by simp [bc]
  have h3 : c ∉ (∅ : Finset I) := notMem_empty c
  apply nz
  apply (C_injective (R := R))
  symm
  simpa only [sum_insert h1, sum_insert h2, sum_insert h3, sum_empty, el_next,
    h1,h2,h3,el_zero,el_empty,ha,ha',hb,hb',hc,hc',ite_true,ite_false,not_false_eq_true,
    va,vb,vc,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,sub_zero,map_zero] using r

theorem Constraint.intersection (h : Constraint A B n V)
    (size : 2 ≤ A.card) (same : A.card = B.card) (nz : n ≠ 0) :
    A.card - 1 ≤ (A ∩ B).card := by
  have s := h.close size same nz
  have d := card_sdiff_add_card_inter A B
  omega

/-- Equal size sets B, D that differ from A by deleting a and adding b
are identical. This uses neither a field nor a graph. -/
private theorem identify {D : Finset I} {a b : I} (ha : a ∈ A) (hb : b ∉ A)
    (sb : A.card = B.card) (sd : A.card = D.card)
    (ab : a ∉ B) (bb : b ∈ B) (ad : a ∉ D) (bd : b ∈ D)
    (nearB : (A \ B).card ≤ 1) (near : (A \ D).card ≤ 1) : D = B := by
  apply eq_of_subset_of_card_le _ (sd.symm.trans sb).ge
  have da : (D \ A).card ≤ 1 := by rw [card_sdiff_comm sd.symm]; exact near
  intro i hi
  by_cases ia : i ∈ A
  · by_contra ib
    have e := card_le_one_iff.mp nearB (mem_sdiff.mpr ⟨ia,ib⟩) (mem_sdiff.mpr ⟨ha,ab⟩)
    exact ad (e ▸ hi)
  have e := card_le_one_iff.mp da (mem_sdiff.mpr ⟨hi,ia⟩) (mem_sdiff.mpr ⟨bd,hb⟩)
  exact e.symm ▸ bb

/-- Moment input indexed by f, with e (and therefore A=L e) fixed. -/
structure Moment (A : Finset I) (L : E → Finset I) (N : E → R)
    (W : E → I → R) [Fintype E] : Prop where
  size : 2 ≤ A.card
  same : ∀ f, A.card = (L f).card
  eqn : ∀ f, Constraint A (L f) (N f) (W f)
  all : ∑ f, N f = 0
  single : ∀ b, ∑ f : E with b ∈ L f, N f = 0
  mixed : ∀ b a, ∑ f : E with b ∈ L f, W f a = 0

variable [Fintype E] {L : E → Finset I} {N : E → R} {W : E → I → R}
namespace Moment
variable (h : Moment A L N W)
include h

theorem other (B : Finset I) (ne : A ≠ B) :
    ∑ f : E with L f = B, N f = 0 := by
  by_cases ex : ∃ f, L f = B ∧ N f ≠ 0
  case neg =>
    apply sum_eq_zero
    intro f hf
    by_contra nz
    exact ex ⟨f, (mem_filter.mp hf).2, nz⟩
  obtain ⟨f0,h0,nz⟩ := ex
  have size := h.same f0
  have close := (h.eqn f0).close h.size size nz
  rw [h0] at size close
  obtain ⟨a,ha⟩ := (sdiff_nonempty (s := A) (t := B)).mpr
    (fun s => ne (eq_of_subset_of_card_le s size.ge))
  obtain ⟨b,hb⟩ := (sdiff_nonempty (s := B) (t := A)).mpr
    (fun s => ne (eq_of_subset_of_card_le s size.le).symm)
  obtain ⟨aa,ab⟩ := mem_sdiff.mp ha
  obtain ⟨bb,ba⟩ := mem_sdiff.mp hb
  let S := univ.filter (fun f : E => b ∈ L f)
  calc
    _ = ∑ f ∈ S, (N f - W f a) := by
      rw [sum_filter]
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro f _
      by_cases eq : L f = B
      · have m := (h.eqn f).inside h.size (by rw [eq];exact ne) (h.same f) aa
        rw [m,eq]
        simp [bb,ab]
      rw [ite_eq_right eq]
      by_cases bf : b ∈ L f
      · have d : A ≠ L f := by intro r; exact ba (r.symm ▸ bf)
        have m := (h.eqn f).inside h.size d (h.same f) aa
        rw [ite_eq_left bf,m]
        by_cases af : a ∈ L f
        · simp [af]
        rw [ite_eq_right af,sub_zero]
        by_contra hn
        exact eq (identify aa ba size (h.same f) ab bb af bf close
          ((h.eqn f).close h.size (h.same f) (Ne.symm hn)))
      exact (ite_eq_right bf).symm
    _ = 0 := by
      unfold S
      rw [sum_sub_distrib,h.single,h.mixed,sub_zero]

theorem whole (B : Finset I) : ∑ f : E with L f = B, N f = 0 := by
  by_cases ne : A ≠ B
  · exact h.other B ne
  have eq := not_ne_iff.mp ne
  subst B
  have part := sum_fiberwise_of_maps_to
    (s := (univ.filter (fun f : E => ¬ L f = A)))
    (t := (univ.image L).erase A) (g := L)
    (fun f hf => mem_erase.mpr ⟨(mem_filter.mp hf).2,mem_image_of_mem L (mem_univ f)⟩) N
  have z : ∑ f : E with ¬ L f = A, N f = 0 := by
    rw [← part]
    apply sum_eq_zero
    intro B hb
    have d : B ≠ A := (mem_erase.mp hb).1
    have same : ((univ.filter (fun f : E => ¬ L f = A)).filter (fun f => L f = B)) =
        univ.filter (fun f : E => L f = B) := by
      ext f
      simp only [mem_filter, mem_univ,true_and]
      exact ⟨And.right, fun e => ⟨by rw [e];exact d,e⟩⟩
    rw [same]
    exact h.other B d.symm
  have p := sum_filter_add_sum_filter_not univ (fun f => L f = A) N
  rw [z,add_zero,h.all] at p
  exact p

end Moment

def linearForm (h : I → R) (S : Finset I) (z : I → R[X]) : R[X] :=
  ∑ i ∈ S, C (h i) * z i

/-- Input (8) after evaluation in the polynomial ring over Z/(k-1).
No presentation of the arbitrary polynomial remainder is required. -/
def Identity (p : ℕ) (A B : Finset I) (N : ZMod p) (U T : I → ZMod p) : Prop :=
  ∀ (S : Finset I) (z : I → (ZMod p)[X]), ∃ r : (ZMod p)[X],
    (p : (ZMod p)[X]) * r
      + (el A S z 2 - el B S z 2) *
        (linearForm U S z * C N - ((p : (ZMod p)[X])+1) * linearForm T S z)
      + C N * ((((p : (ZMod p)[X])+1)-2) *
        (el A S z 2 * el B S z 1 - el A S z 1 * el B S z 2)
        - ((p : (ZMod p)[X])+1)*(el A S z 3 - el B S z 3)) = 0

theorem Identity.extract {p : ℕ} {N : ZMod p} {U T : I → ZMod p}
    (h : Identity p A B N U T) :
    Constraint A B N (fun i => U i * N - T i) := by
  intro S z
  obtain ⟨r,g⟩ := h S z
  have cast : (p : (ZMod p)[X]) = 0 := by
    rw [← map_natCast (C : ZMod p →+* (ZMod p)[X]), ZMod.natCast_self, map_zero]
  have lin : (∑ i ∈ S, C (U i * N - T i) * z i) =
      linearForm U S z * C N - linearForm T S z := by
    unfold linearForm
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_sub, map_mul]
    ring
  rw [lin]
  exact residue (p : (ZMod p)[X]) ((p : (ZMod p)[X])+1) ((p : (ZMod p)[X])+1-2) r
    (el A S z 1) (el A S z 2) (el A S z 3)
    (el B S z 1) (el B S z 2) (el B S z 3)
    (C N) (linearForm U S z) (linearForm T S z) cast rfl rfl g

/-- For a fixed row of ν, the moment equations refer to ordinary rows,
not to a proposed coloring from the lists. -/
theorem wholeClass {p : ℕ} {N : E → ZMod p} {U : I → ZMod p} {T : E → I → ZMod p}
    (size : 2 ≤ A.card) (same : ∀ f, A.card = (L f).card)
    (id8 : ∀ f, Identity p A (L f) (N f) U (T f))
    (total : ∑ f, N f = 0)
    (single : ∀ b, ∑ f : E with b ∈ L f, N f = 0)
    (mixed : ∀ b a, ∑ f : E with b ∈ L f, T f a = 0)
    (B : Finset I) : ∑ f : E with L f = B, N f = 0 := by
  have h : Moment A L N (fun f i => U i * N f - T f i) := by
    refine ⟨size,same,fun f => (id8 f).extract,total,single,?_⟩
    intro b a
    rw [sum_sub_distrib,← mul_sum,single,mixed,mul_zero,sub_zero]
  exact h.whole B

#print axioms residue
#print axioms Constraint.pair
#print axioms Constraint.inside
#print axioms Constraint.intersection
#print axioms Moment.whole
#print axioms Identity.extract
#print axioms wholeClass

end LECC.Exchange
end
