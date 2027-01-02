import LECC_BOUNDARY_LOWER

/-!
# The difference product is homogeneous and reverses its coefficients

The induction applies to an arbitrary finite collection of distinct ordered
pairs (i,j) with i < j.  Its box is the incidence count of each variable.
-/
open MvPolynomial Finsupp Finset
noncomputable section
namespace LECC.Boundary
open scoped Classical
variable {I : Type} {r a : Exps I} {P : Poly I} {c : ℚ}

theorem shiftSupport {i : I} (nz : (X i * P).coeff a ≠ 0) :
    ∃ b, a = single i 1 + b ∧ P.coeff b ≠ 0 := by
  rw [coeff_X_mul'] at nz
  split at nz
  next hi =>
    have e := Finsupp.mem_support_iff.mp hi
    have h : single i 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr e)
    exact ⟨_, (add_tsub_cancel_of_le h).symm, nz⟩
  next => exact False.elim (nz rfl)

theorem Reverse.shift (h : Reverse P r c) (i j : I) (a : Exps I) :
    (X i * P).coeff a = c * reflected (X j * P) (single i 1 + single j 1 + r) a := by
  by_cases good : ∃ b, a = single i 1 + b ∧ b ≤ r
  · obtain ⟨b,rfl,hb⟩ := good
    have ht : single i 1 + b ≤ single i 1 + single j 1 + r := by
      rw [add_assoc]
      exact add_le_add_right (hb.trans le_add_self) _
    have eq : single i 1 + single j 1 + r - (single i 1 + b) =
        single j 1 + (r-b) := by
      rw [add_assoc,add_tsub_add_eq_tsub_left,add_tsub_assoc_of_le hb]
    rw [coeff_X_mul,h.coeff b,reflected,ite_eq_left hb,
      reflected,ite_eq_left ht,eq,coeff_X_mul]
  have zero : (X i * P).coeff a = 0 := by
    by_contra nz
    obtain ⟨b,he,nb⟩ := shiftSupport nz
    exact good ⟨b,he,h.box nb⟩
  rw [zero,reflected]
  split
  next ht =>
    have z : (X j * P).coeff (single i 1 + single j 1 + r - a) = 0 := by
      by_contra nz
      obtain ⟨b,he,nb⟩ := shiftSupport nz
      have hr := h.box nb
      have eq := tsub_add_cancel_of_le ht
      rw [he] at eq
      have aux : a + b = single i 1 + r := by
        apply add_left_cancel (a := single j 1)
        exact (show single j 1 + (a+b) = single j 1 + b + a by ac_rfl).trans
          (eq.trans (by ac_rfl))
      have ab : a = single i 1 + (r - b) := by
        apply add_right_cancel (b := b)
        rw [aux,add_assoc,tsub_add_cancel_of_le hr]
      exact good ⟨_,ab,tsub_le_self⟩
    rw [z,mul_zero]
  next => rw [mul_zero]

theorem Reverse.diff (h : Reverse P r c) (np : P ≠ 0) {i j : I} (hij : i ≠ j) :
    Reverse ((X i - X j) * P) (single i 1 + single j 1 + r) (-c) := by
  have nz : (X i - X j) * P ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (fun eq => hij (MvPolynomial.X_injective eq))) np
  have hom (b : Exps I) (hb : b ∈ ((X i - X j) * P).support) : b.degree = 1 + P.totalDegree := by
    have term (s : I) (nb : (X s * P).coeff b ≠ 0) : b.degree = 1 + P.totalDegree := by
      obtain ⟨d,rfl,nd⟩ := shiftSupport nb
      rw [map_add,Finsupp.degree_single,h.homogeneous d (MvPolynomial.mem_support_iff.mpr nd)]
    have ne := MvPolynomial.mem_support_iff.mp hb
    rw [sub_mul,coeff_sub] at ne
    by_cases ni : (X i * P).coeff b ≠ 0
    · exact term i ni
    exact term j (by intro nj; exact ne (by rw [not_not.mp ni,nj,sub_zero]))
  have deg : ((X i - X j) * P).totalDegree = 1 + P.totalDegree := by
    obtain ⟨b,hb,hdeg⟩ := topExists _ nz
    exact hdeg.symm.trans (hom b hb)
  refine ⟨?_,fun b hb => (hom b hb).trans deg.symm,?_⟩
  · intro b
    have f := h.shift j i b
    rw [add_comm (single j 1) (single i 1)] at f
    rw [sub_mul,coeff_sub,h.shift i j b,f]
    unfold reflected
    split
    · rw [coeff_sub]; ring
    ring
  rw [map_add,map_add,Finsupp.degree_single,Finsupp.degree_single,h.size,deg]
  omega

theorem reverseOne : Reverse (1 : Poly I) 0 1 := by
  constructor
  · intro a
    by_cases ha : a ≤ 0
    · obtain rfl : a = 0 := le_bot_iff.mp ha
      simp [reflected]
    have ne : (0 : Exps I) ≠ a := fun eq => ha (le_of_eq eq.symm)
    simp [reflected,ha,MvPolynomial.coeff_one,ne]
  · intro b hb
    have bd := expBound hb
    rw [totalDegree_one] at *
    exact Nat.eq_zero_of_le_zero bd
  simp

variable [LinearOrder I]

def wedge (U : Finset (I × I)) : Poly I :=
  ∏ e ∈ U, (X e.2 - X e.1)

def incidence (U : Finset (I × I)) : Exps I :=
  ∑ e ∈ U, (single e.2 1 + single e.1 1)

theorem wedgeReverse (U : Finset (I × I)) (hu : ∀ e ∈ U, e.1 < e.2) :
    wedge U ≠ 0 ∧ Reverse (wedge U) (incidence U) ((-1 : ℚ)^U.card) := by
  induction U using Finset.induction_on with
  | empty => simpa [wedge,incidence] using And.intro (one_ne_zero : (1 : Poly I) ≠ 0) (reverseOne (I := I))
  | @insert e s hs ih =>
    obtain ⟨nz,h⟩ := ih (fun x hx => hu x (mem_insert_of_mem hx))
    have ne := (hu e (mem_insert_self e s)).ne'
    have hne : (X e.2 - X e.1 : Poly I) ≠ 0 :=
      sub_ne_zero.mpr (fun eq => ne (MvPolynomial.X_injective eq))
    rw [wedge,prod_insert hs,incidence,sum_insert hs,card_insert_of_notMem hs,pow_succ,
      mul_neg_one]
    exact ⟨mul_ne_zero hne nz,h.diff nz ne⟩

variable [Fintype I]

def pairs (I : Type) [LinearOrder I] [Fintype I] : Finset (I × I) :=
  (univ ×ˢ univ).filter (fun e => e.1 < e.2)

def delta (I : Type) [LinearOrder I] [Fintype I] : Poly I := wedge (pairs I)

theorem incidenceAll (i : I) : incidence (pairs I) i = Fintype.card I - 1 := by
  rw [incidence,Finsupp.finsetSum_apply,pairs,Finset.sum_filter,Finset.sum_product]
  have part (a b : I) :
      (if a < b then (single b 1 + single a 1 : Exps I) i else 0) =
      (if i = b then if a < i then 1 else 0 else 0) +
      (if i = a then if i < b then 1 else 0 else 0) := by
    by_cases h : i = a <;> by_cases h' : i = b <;>
      simp [Finsupp.single_apply,eq_comm,h,h'] <;> split <;> simp_all
    exact Ne.symm h
  simp only [part,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : I => if i = a then if i < b then (1 : ℕ) else 0 else 0)]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j : I, if j ≠ i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with h|h|h
      · simp [h,h.ne,h.not_gt]
      · simp [h]
      simp [h,h.ne',h.not_gt]
    _ = _ := by
      rw [Finset.sum_boole,Finset.filter_ne',Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp

theorem deltaReverse (I : Type) [LinearOrder I] [Fintype I] :
    Reverse (delta I) (incidence (pairs I)) ((-1 : ℚ)^(pairs I).card) :=
  (wedgeReverse (pairs I) (fun _ he => (Finset.mem_filter.mp he).2)).2

theorem deltaEval {x : I → ℚ} (h : eval x (delta I) ≠ 0) : Function.Injective x := by
  rw [delta,wedge,map_prod,Finset.prod_ne_zero_iff] at h
  have ne {i j} (ij : i < j) : x j ≠ x i := by
    have nh := h (i,j) (by simp [pairs,ij])
    simpa only [map_sub,eval_X,sub_ne_zero] using nh
  intro i j eq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (ne lt eq.symm).elim
  · rfl
  exact (ne gt eq).elim

theorem distinctGrid {Q : Poly I} (q : LowerSpan (delta I) Q) (nz : Q ≠ 0)
    (S : I → Finset ℚ) (sz : ∀ i, Fintype.card I ≤ (S i).card) :
    ∃ x : I → ℚ, (∀ i, x i ∈ S i) ∧ Function.Injective x ∧ eval x Q ≠ 0 := by
  have cap : ∀ i, incidence (pairs I) i < Fintype.card I := by
    intro i
    rw [incidenceAll]
    have pos := Fintype.card_pos_iff.mpr (Nonempty.intro i)
    omega
  obtain ⟨x,hx,nq,nd⟩ := lowerGrid (deltaReverse I) cap q nz S sz
  exact ⟨x,hx,deltaEval nd,nq⟩

#print axioms shiftSupport
#print axioms Reverse.shift
#print axioms Reverse.diff
#print axioms reverseOne
#print axioms wedgeReverse
#print axioms incidenceAll
#print axioms deltaReverse
#print axioms deltaEval
#print axioms distinctGrid

end LECC.Boundary
end