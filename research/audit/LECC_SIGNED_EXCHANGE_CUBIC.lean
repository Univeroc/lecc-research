import GeneralListEdgeColoringSpec
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Cubic signed moment criterion for actual edge-indexed lists

The signed identities arising from the determinant expansion are
hypotheses. No completeness of a catalogue or graph search is assumed.
-/
noncomputable section
namespace LECC.CubicExchange
open Finset LECC.General
open scoped Classical
abbrev F := ZMod 3

variable {V E R : Type} {g : E → Sym2 V}
variable [Fintype E] [Fintype R]

def nu (row : R → E → Fin 3) (sgn : R → ℤ) (e f : E) : ℤ :=
  ∑ r, if row r e = row r f then sgn r else 0

def moment (row : R → E → Fin 3) (sgn : R → ℤ) (d : E → ℤ) (e : E) : ℤ :=
  ∑ r, sgn r * (∑ f, if row r e = row r f then d f else 0)^2

def Ker (M : E → E → ℤ) (d : E → ℤ) : Prop :=
  ∀ e, ∑ f, M e f * d f = 0

/-- Integer row certificate with a possibly nonunit denominator b. -/
def Integral (M : E → E → ℤ) : Prop :=
  ∃ (b : ℤ) (a z : E → ℤ), b ≠ 0 ∧
    ∀ f, ∑ e, a e * M e f = b * (1 + 3 * z f)

/-- A linear combination of the square identities on the integral kernel. -/
def Square (M : E → E → ℤ) (Q : (E → ℤ) → E → ℤ) : Prop :=
  ∃ a : E → F, ∀ d : E → ℤ, Ker M d →
    ((∑ e, d e : ℤ) : F)^2 = ∑ e, a e * (Q d e : F)

theorem integral_sum {M : E → E → ℤ} (h : Integral M) {d : E → ℤ}
    (kd : Ker M d) : ((∑ e, d e : ℤ) : F) = 0 := by
  obtain ⟨b,a,z,hb,eq⟩ := h
  have zsum : b * ((∑ e, d e) + 3 * ∑ e, z e * d e) = b * 0 := by
    calc
      _ = ∑ f, (b * (1 + 3 * z f)) * d f := by
        rw [mul_sum,← sum_add_distrib,mul_sum]
        exact sum_congr rfl (fun i _ => by ring)
      _ = ∑ f, ∑ e, a e * (M e f * d f) := by
        apply sum_congr rfl
        intro f _
        rw [← eq f,sum_mul]
        exact sum_congr rfl (fun i _ => by ring)
      _ = b * 0 := by
        rw [sum_comm]
        unfold Ker at kd
        simp only [← mul_sum, kd, mul_zero, sum_const_zero]
  have total := Int.eq_of_mul_eq_mul_left hb zsum
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
  refine ⟨-(∑ e, z e * d e), ?_⟩
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_left total

theorem square_sum {M : E → E → ℤ} {Q : (E → ℤ) → E → ℤ}
    (h : Square M Q) {d : E → ℤ} (kd : Ker M d) (qd : ∀ e, Q d e = 0) :
    ((∑ e, d e : ℤ) : F) = 0 := by
  obtain ⟨a,eq⟩ := h
  have x : ∀ t : F, t^2 = 0 → t = 0 := by decide
  apply x
  rw [eq d kd]
  simp [qd]

def supp (L : E → Finset ℕ) (i : ℕ) (e : E) : ℤ :=
  if i ∈ L e then 1 else 0

def count (S A : Finset ℕ) : F := ∑ i ∈ S, if i ∈ A then 1 else 0

def total (L : E → Finset ℕ) (S : Finset ℕ) : F :=
  ∑ i ∈ S, ((∑ e, supp L i e : ℤ) : F)

def pair (x : F) := x-x^2

/-- Exchange identity on a 0/1 specialization of the true names.
On this specialization the first and second power sums are equal. -/
def Law (M : E → E → ℤ) (L : E → Finset ℕ) : Prop :=
  ∀ e f S, (M e f : F) *
    ((pair (count S (L e)) + total L S + total L S ^ 2) * (count S (L f) + total L S) -
     (pair (count S (L f)) + total L S + total L S ^ 2) * (count S (L e) + total L S)) = 0

private theorem test_pair {A B : Finset ℕ}
    (size : A.card = 3) (bs : B.card = 3) (ne : A ≠ B) :
    ∃ S, count S A = 2 ∧ count S B = 1 := by
  obtain ⟨i,hi⟩ := (sdiff_nonempty (s := A) (t := B)).mpr
    (fun s => ne (eq_of_subset_of_card_le s (bs.trans size.symm).le))
  obtain ⟨ia,ib⟩ := mem_sdiff.mp hi
  by_cases meet : ∃ j ∈ A, j ∈ B
  · obtain ⟨j,ja,jb⟩ := meet
    have ij : i ≠ j := fun e => ib (e.symm ▸ jb)
    refine ⟨{i,j}, ?_, ?_⟩ <;> simp [count,ij,ia,ib,ja,jb,one_add_one_eq_two]
  push Not at meet
  obtain ⟨j,ja,ji⟩ := exists_mem_ne (s := A) (by omega) i
  obtain ⟨k,kb⟩ := (card_pos (s := B)).mp (by omega)
  have ka : k ∉ A := fun hk => meet k hk kb
  refine ⟨{i,j,k}, ?_, ?_⟩ <;>
    simp [count,ji.symm,ia,ib,ja,meet j ja,ka,kb,one_add_one_eq_two]

theorem forced_equal {M : E → E → ℤ} {L : E → Finset ℕ}
    (law : Law M L) (size : ∀ e, (L e).card = 3)
    (tot : ∀ S, total L S = 0) {e f : E} (nz : (M e f : F) ≠ 0) :
    L e = L f := by
  by_contra d
  obtain ⟨S,a,b⟩ := test_pair (size e) (size f) d
  have x := law e f S
  have chk : ∀ n : F, n * ((pair 2 + 0 + 0 ^ 2) * (1 + 0) -
    (pair 1 + 0 + 0 ^ 2) * (2 + 0)) = 0 → n = 0 := by decide
  rw [a,b,tot] at x
  exact nz (chk _ x)

/-- The form of connectedness actually used at the end is purely local.
For an adjacent pair e,f the third row belongs to a triangle of the line graph. -/
def InThree (g : E → Sym2 V) : Prop :=
  ∀ e f, Adj g e f → ∃ j, Adj g e j ∧ Adj g f j

private theorem exactly_one (x y z w : Fin 3) (t : ℤ)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (if x = w then t else 0) + (if y = w then t else 0) +
      (if z = w then t else 0) = t := by
  have cover : ∀ a b c j : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      a = j ∨ b = j ∨ c = j := by decide
  rcases cover x y z w xy xz yz with h|h|h
  · subst w; simp [xy.symm,xz.symm]
  · subst w; simp [xy,yz.symm]
  · subst w; simp [xz,yz]

variable {row : R → E → Fin 3} {sgn : R → ℤ}

omit [Fintype E] in
theorem star_vanish
    (proper : ∀ r : R, Proper g (fun e => (row r e).val))
    (balance : ∑ r, sgn r = 0)
    {e f j : E} (ab : Adj g e f) (ac : Adj g e j) (bc : Adj g f j) (t : E) :
    (nu row sgn e t : F) + (nu row sgn f t : F) + (nu row sgn j t : F) = 0 := by
  rw [← Int.cast_add,← Int.cast_add]
  suffices nu row sgn e t + nu row sgn f t + nu row sgn j t = 0 by
    rw [this,Int.cast_zero]
  unfold nu
  rw [← sum_add_distrib,← sum_add_distrib]
  apply Eq.trans _ balance
  apply sum_congr rfl
  intro r _
  apply exactly_one
  · exact fun h => proper r e f ab (congrArg Fin.val h)
  · exact fun h => proper r e j ac (congrArg Fin.val h)
  · exact fun h => proper r f j bc (congrArg Fin.val h)

omit [Fintype E] in
private theorem adjacent_agree {M : E → E → ℤ} {L : E → Finset ℕ}
    (active : ∀ i, ∃ t, (M i t : F) ≠ 0)
    (same : ∀ {i t}, (M i t : F) ≠ 0 → L i = L t)
    {e f j : E} (zero : ∀ t, (M e t : F) + (M f t : F) + (M j t : F) = 0) :
    L e = L f := by
  by_contra d
  obtain ⟨r,hr⟩ := active e
  obtain ⟨s,hs⟩ := active f
  have fr : (M f r : F) = 0 := by
    by_contra z
    exact d ((same hr).trans (same z).symm)
  have es : (M e s : F) = 0 := by
    by_contra z
    exact d ((same z).trans (same hs).symm)
  have jr : (M j r : F) ≠ 0 := by
    intro z
    exact hr (by simpa only [fr,z,add_zero] using zero r)
  have js : (M j s : F) ≠ 0 := by
    intro z
    exact hs (by simpa only [es,z,zero_add,add_zero] using zero s)
  exact d (((same hr).trans (same jr).symm).trans ((same js).trans (same hs).symm))

omit [Fintype E] in
/-- An ordinary label is read as an index in its own actual list. -/
theorem finish {L : E → Finset ℕ} (size : ∀ e, (L e).card = 3)
    (ordinary : ∃ c : E → ℕ, Proper g c ∧ ∀ e, c e < 3)
    (same : ∀ e f, Adj g e f → L e = L f) :
    ∃ c : E → ℕ, Proper g c ∧ ∀ e, c e ∈ L e := by
  obtain ⟨c,pc,bc⟩ := ordinary
  let read (A : Finset ℕ) (h : A.card = 3) (i : Fin 3) :=
    ((Finset.equivFinOfCardEq h).symm i).val
  have distinct (A B : Finset ℕ) (ha : A.card = 3) (hb : B.card = 3)
      (e : A = B) (i j : Fin 3) (p : i.val ≠ j.val) :
      read A ha i ≠ read B hb j := by
    subst B
    intro x
    have eq : i = j := (Finset.equivFinOfCardEq ha).symm.injective (Subtype.ext x)
    exact p (congrArg Fin.val eq)
  refine ⟨fun e => read (L e) (size e) ⟨c e,bc e⟩, ?_, ?_⟩
  · intro e f h
    exact distinct _ _ _ _ (same e f h) ⟨c e,bc e⟩ ⟨c f,bc f⟩ (pc e f h)
  intro e
  exact ((Finset.equivFinOfCardEq (size e)).symm ⟨c e,bc e⟩).property

/-- Conditional theorem for static lists in the endpoint model of
GeneralListEdgeColoringSpec. The three inputs balance, signed moments
and the 0/1 exchange identity in the bad case are not proved here. -/
theorem criterion {L : E → Finset ℕ} (three : InThree g)
    (ordinary : ∃ c : E → ℕ, Proper g c ∧ ∀ e, c e < 3)
    (proper : ∀ r : R, Proper g (fun e => (row r e).val))
    (active : ∀ i, ∃ t, (nu row sgn i t : F) ≠ 0)
    (cert : Integral (nu row sgn) ∨ Square (nu row sgn) (moment row sgn))
    (size : ∀ e, (L e).card = 3)
    (input : (¬ ∃ c, Proper g c ∧ ∀ e, c e ∈ L e) →
      (∑ r, sgn r = 0) ∧
      (∀ i, Ker (nu row sgn) (supp L i)) ∧
      (∀ i e, moment row sgn (supp L i) e = 0) ∧ Law (nu row sgn) L) :
    ∃ c, Proper g c ∧ ∀ e, c e ∈ L e := by
  by_contra bad
  obtain ⟨balance,kern,quad,law⟩ := input bad
  have vanish (S) : total L S = 0 := by
    apply sum_eq_zero
    intro i _
    rcases cert with h|h
    · exact integral_sum h (kern i)
    · exact square_sum h (kern i) (quad i)
  apply bad
  apply finish size ordinary
  intro e f ef
  obtain ⟨j,ej,fj⟩ := three e f ef
  exact adjacent_agree active (fun nz => forced_equal law size vanish nz)
    (star_vanish proper balance ef ej fj)

#print axioms integral_sum
#print axioms square_sum
#print axioms forced_equal
#print axioms star_vanish
#print axioms finish
#print axioms criterion

end LECC.CubicExchange
end
