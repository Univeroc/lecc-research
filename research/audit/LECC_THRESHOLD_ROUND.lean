import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Rational prefix equations. Each endpoint has a slot before and a slot after
the edge. Adjacent slots along one star are identified. The only global
hypothesis used in the rounding theorem is telescoping of squared changes.
-/

namespace LECC.Threshold
open Finset

def Gate (x g : ℚ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (0 < x → g ≤ 0) ∧ (x < 1 → 0 ≤ g)

def Step (a p q p' q' : ℚ) : Prop :=
  p' - p = q' - q ∧ Gate (p'-p) (p'+q-a)

def energy (p q p' q' : ℚ) : ℚ := p'^2 - p^2 + q'^2 - q^2

def blend (t x y : ℚ) : ℚ := (1-t)*x + t*y

variable {a p q p' q' r s r' s' t x y g h : ℚ}

theorem Gate.cross (hg : Gate x g) (hh : Gate y h) (xy : x < y) :
    0 ≤ g ∧ h ≤ 0 := by
  exact ⟨hg.2.2.2 (xy.trans_le hh.2.1), hh.2.2.1 (hg.1.trans_lt xy)⟩

theorem Gate.negative (hg : Gate x g) (hh : Gate y h) :
    (x-y)*(g-h) ≤ 0 := by
  rcases lt_trichotomy x y with hxy | he | hyx
  · obtain ⟨h1,h2⟩ := hg.cross hh hxy
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · simp [he]
  · obtain ⟨h1,h2⟩ := hh.cross hg hyx
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem mix_nonneg (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ blend t x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx) (mul_nonneg ht hy)

theorem Gate.mix (hg : Gate x g) (hh : Gate y h) (eq : (x-y)*(g-h) = 0)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Gate (blend t x y) (blend t g h) := by
  have lo := mix_nonneg ht ht' hg.1 hh.1
  have hi : blend t x y ≤ 1 := by
    have := mix_nonneg ht ht' (sub_nonneg.mpr hg.2.1) (sub_nonneg.mpr hh.2.1)
    unfold blend at *
    linarith
  refine ⟨lo,hi,?_⟩
  rcases mul_eq_zero.mp eq with he | he
  · have he' := sub_eq_zero.mp he
    subst y
    rw [show blend t x x = x by unfold blend; ring]
    constructor
    · intro hx
      have := mix_nonneg ht ht' (neg_nonneg.mpr (hg.2.2.1 hx)) (neg_nonneg.mpr (hh.2.2.1 hx))
      unfold blend at *
      linarith
    · exact fun hx => mix_nonneg ht ht' (hg.2.2.2 hx) (hh.2.2.2 hx)
  · have he' := sub_eq_zero.mp he
    subst h
    rw [show blend t g g = g by unfold blend; ring]
    constructor
    · intro hx
      by_cases pos : 0 < x
      · exact hg.2.2.1 pos
      by_cases pos' : 0 < y
      · exact hh.2.2.1 pos'
      have x0 := le_antisymm (not_lt.mp pos) hg.1
      have y0 := le_antisymm (not_lt.mp pos') hh.1
      simp [x0,y0,blend] at hx
    · intro hx
      by_cases lt : x < 1
      · exact hg.2.2.2 lt
      by_cases lt' : y < 1
      · exact hh.2.2.2 lt'
      have x1 := le_antisymm hg.2.1 (not_lt.mp lt)
      have y1 := le_antisymm hh.2.1 (not_lt.mp lt')
      rw [x1,y1] at hx
      unfold blend at hx
      linarith

theorem Step.formula (hp : Step a p q p' q') (hr : Step a r s r' s') :
    energy (p-r) (q-s) (p'-r') (q'-s') =
    2 * ((p'-p)-(r'-r))*((p'+q-a)-(r'+s-a)) := by
  rw [show q' = p'-p+q by linarith [hp.1], show s' = r'-r+s by linarith [hr.1]]
  unfold energy
  ring

theorem Step.nonpos (hp : Step a p q p' q') (hr : Step a r s r' s') :
    energy (p-r) (q-s) (p'-r') (q'-s') ≤ 0 := by
  rw [hp.formula hr]
  linarith [hp.2.negative hr.2]

theorem Step.mix (hp : Step a p q p' q') (hr : Step a r s r' s')
    (eq : 0 ≤ energy (p-r) (q-s) (p'-r') (q'-s')) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Step a (blend t p r) (blend t q s) (blend t p' r') (blend t q' s') := by
  rw [hp.formula hr] at eq
  have gate := hp.2.mix hr.2 (by linarith [hp.2.negative hr.2]) ht ht'
  have left : blend t p' r' - blend t p r = blend t (p'-p) (r'-r) := by
    unfold blend
    ring
  have right : blend t q' s' - blend t q s = blend t (q'-q) (s'-s) := by
    unfold blend
    ring
  constructor
  · rw [left, right, hp.1, hr.1]
  · rw [left, show blend t p' r' + blend t q s - a = blend t (p'+q-a) (r'+s-a)
        by unfold blend; ring]
    exact gate

variable {E D : Type}

structure Slots (E D : Type) where
  L : E → D
  R : E → D
  L' : E → D
  R' : E → D
  start : D → Prop

namespace Slots
variable {S : Slots E D} {A : E → ℤ} {P Q : D → ℚ}

def Solves (S : Slots E D) (A : E → ℤ) (P : D → ℚ) : Prop :=
  (∀ i, S.start i → P i = 0) ∧
    ∀ e, Step (A e) (P (S.L e)) (P (S.R e)) (P (S.L' e)) (P (S.R' e))

def term (S : Slots E D) (H : D → ℚ) (e : E) : ℚ :=
  energy (H (S.L e)) (H (S.R e)) (H (S.L' e)) (H (S.R' e))

def Telescopes [Fintype E] (S : Slots E D) : Prop :=
  ∀ H : D → ℚ, (∀ i, S.start i → H i = 0) → 0 ≤ ∑ e, S.term H e

theorem Solves.mix [Fintype E] (tel : S.Telescopes) (hp : S.Solves A P) (hq : S.Solves A Q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.Solves A (fun i => blend t (P i) (Q i)) := by
  refine ⟨fun i hi => by simp [hp.1 i hi, hq.1 i hi, blend], fun e => ?_⟩
  apply (hp.2 e).mix (hq.2 e) _ ht ht'
  let H := fun i => P i - Q i
  have le := tel H (fun i hi => by simp [H, hp.1 i hi, hq.1 i hi])
  change 0 ≤ S.term H e
  by_contra! no
  have strict : ∑ f, S.term H f < ∑ _f : E, (0 : ℚ) :=
    sum_lt_sum (fun f _ => (hp.2 f).nonpos (hq.2 f)) ⟨e,mem_univ _,no⟩
  rw [sum_const_zero] at strict
  exact (not_lt_of_ge le) strict

end Slots

def StrictAt (p : ℚ) (i : ℤ) : Prop := (i : ℚ) - 1/2 < p ∧ p < (i : ℚ) + 1/2

def Away (p : ℚ) : Prop := ∃ i, StrictAt p i

theorem nudge (x y d : ℚ) (hd : 0 < d) :
    ∃ t₀ : ℚ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
      x - d < blend t x y ∧ blend t x y < x + d := by
  have pos : 0 < |y-x| + 1 := by linarith [abs_nonneg (y-x)]
  refine ⟨d / (|y-x|+1),div_pos hd pos, fun t ht lt => ?_⟩
  have small := (lt_div_iff₀ pos).mp lt
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (y-x)) ht.le
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (y-x)) ht.le
  unfold blend
  constructor <;> linarith

theorem not_away {x : ℚ} (hx : ¬ Away x) :
    ∃ i : ℤ, x = (i : ℚ) + 1/2 := by
  let i := x.floor
  have lo : (i : ℚ) ≤ x := Rat.floor_le x
  have hi : x < (i : ℚ) + 1 := by simpa [i] using Rat.lt_floor_add_one x
  refine ⟨i, ?_⟩
  rcases lt_trichotomy x ((i : ℚ) + 1/2) with h | h | h
  · exact (hx ⟨i,by unfold StrictAt; constructor <;> linarith⟩).elim
  · exact h
  · exact (hx ⟨i+1,by unfold StrictAt; push_cast; constructor <;> linarith⟩).elim

theorem Away.stable (hx : Away x) (y : ℚ) :
    ∃ t₀ : ℚ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → Away (blend t x y) := by
  obtain ⟨i,lo,hi⟩ := hx
  let d := min (x - ((i : ℚ) - 1/2)) ((i : ℚ) + 1/2 - x)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  obtain ⟨u,hu,h⟩ := nudge x y d hd
  refine ⟨u,hu,fun t ht lt => ⟨i,?_⟩⟩
  obtain ⟨a,b⟩ := h t ht lt
  have le : d ≤ x - ((i : ℚ) - 1/2) := min_le_left _ _
  have re : d ≤ (i : ℚ) + 1/2 - x := min_le_right _ _
  unfold StrictAt
  constructor <;> linarith

theorem Away.enter (hx : ¬ Away x) (hy : Away y) :
    ∃ t₀ : ℚ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → Away (blend t x y) := by
  have ne : y ≠ x := fun e => hx (e ▸ hy)
  obtain ⟨i,hi⟩ := not_away hx
  obtain ⟨u,hu,h⟩ := nudge x y 1 (by norm_num)
  refine ⟨u,hu,fun t ht lt => ?_⟩
  obtain ⟨a,b⟩ := h t ht lt
  have nz : blend t x y ≠ x := by
    intro eq
    have m : t*(y-x)=0 := by unfold blend at eq; linarith
    exact ne (sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left ht.ne'))
  rcases lt_or_gt_of_ne nz with left | right
  · exact ⟨i,by unfold StrictAt; constructor <;> linarith⟩
  · exact ⟨i+1,by unfold StrictAt; push_cast; constructor <;> linarith⟩

theorem together (U : (D → ℚ) → Prop) (exists₀ : ∃ P, U P)
    (mix : ∀ P Q, U P → U Q → ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
      U (fun i => blend t (P i) (Q i))) (free : ∀ i, ∃ P, U P ∧ Away (P i))
    (s : Finset D) : ∃ P, U P ∧ ∀ i ∈ s, Away (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P,hp⟩ := exists₀
    exact ⟨P,hp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨P,hp,h⟩ := ih
    by_cases done : Away (P i)
    · exact ⟨P,hp,fun j hj => by
        rcases mem_insert.mp hj with rfl | hj
        · exact done
        · exact h j hj⟩
    obtain ⟨Q,hq,hqi⟩ := free i
    have aux (F : Finset D) (sub : F ⊆ s) :
        ∃ u : ℚ, 0 < u ∧ ∀ t, 0 < t → t < u → ∀ j ∈ F, Away (blend t (P j) (Q j)) := by
      induction F using Finset.induction_on with
      | empty => exact ⟨1,by norm_num,by simp⟩
      | @insert j F _ ii =>
        obtain ⟨o,ho,old⟩ := ii (fun k hk => sub (mem_insert_of_mem hk))
        obtain ⟨n,hn,new⟩ := (h j (sub (mem_insert_self _ _))).stable (Q j)
        refine ⟨min o n,lt_min ho hn, fun t ht lt k hk => ?_⟩
        rcases mem_insert.mp hk with rfl | hk
        · exact new t ht (lt_min_iff.mp lt).2
        · exact old t ht (lt_min_iff.mp lt).1 k hk
    obtain ⟨o,ho,old⟩ := aux s (Subset.refl _)
    obtain ⟨n,hn,new⟩ := Away.enter done hqi
    have pos : (0 : ℚ) < min (min o n) 1 := lt_min (lt_min ho hn) zero_lt_one
    let t := min (min o n) 1 / 2
    have ht : 0 < t := by unfold t; linarith
    have lt : t < min (min o n) 1 := by unfold t; linarith
    obtain ⟨both,one⟩ := lt_min_iff.mp lt
    refine ⟨_,mix P Q hp hq t ht.le one.le, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact new t ht (lt_min_iff.mp both).2
    · exact old t ht (lt_min_iff.mp both).1 j hj

#print axioms Slots.Solves.mix
#print axioms together

variable {i j k : ℤ}

theorem StrictAt.cmp (hi : StrictAt p i) (hj : StrictAt q j) (le : p ≤ q) : i ≤ j := by
  have h : (i : ℚ) < ((j+1 : ℤ) : ℚ) := by
    push_cast
    linarith [hi.1,hj.2]
  have := Int.cast_lt.mp h
  omega

theorem StrictAt.inc (hi : StrictAt p i) : StrictAt (p+1) (i+1) := by
  unfold StrictAt at *
  push_cast
  constructor <;> linarith

theorem StrictAt.reflShift (hi : StrictAt p i) (k : ℤ) :
    StrictAt ((k : ℚ)-p) (k-i) := by
  unfold StrictAt at *
  push_cast
  constructor <;> linarith

theorem Step.flip (hs : Step a p q p' q') : Step a q p q' p' := by
  refine ⟨hs.1.symm, ?_⟩
  rw [← hs.1,show q'+p-a = p'+q-a by linarith [hs.1]]
  exact hs.2

theorem Step.round (hs : Step k p q p' q') (hi : StrictAt p i) (hj : StrictAt q j)
    {m : ℤ} (hm : StrictAt p' m) :
    m = i + if i+j < k then 1 else 0 := by
  obtain ⟨lo,hi',pos,lt⟩ := hs.2
  have l : i ≤ m := hi.cmp hm (by linarith)
  have u : m ≤ i+1 := hm.cmp hi.inc (by linarith)
  have rev := hj.reflShift k
  split
  · by_cases top : p'-p < 1
    · have h := rev.cmp hm (by linarith [lt top])
      omega
    · have h := hi.inc.cmp hm (by linarith)
      omega
  · by_cases bot : 0 < p'-p
    · have h := hm.cmp rev (by linarith [pos bot])
      omega
    · have h := hm.cmp hi (by linarith)
      omega

namespace Slots
variable {S : Slots E D} {A : E → ℤ}

def Integral (S : Slots E D) (A : E → ℤ) (N : D → ℤ) : Prop :=
  (∀ i, S.start i → N i = 0) ∧ ∀ e,
    let b := if N (S.L e) + N (S.R e) < A e then (1 : ℤ) else 0
    N (S.L' e) = N (S.L e) + b ∧ N (S.R' e) = N (S.R e) + b

theorem round_all {P : D → ℚ} (hp : S.Solves A P) (ok : ∀ i, Away (P i)) :
    ∃ N, S.Integral A N := by
  choose N h using ok
  refine ⟨N,fun i hi => ?_,fun e => ?_⟩
  · have x := h i
    rw [hp.1 i hi] at x
    have z : StrictAt 0 0 := by unfold StrictAt; norm_num
    exact le_antisymm (x.cmp z le_rfl) (z.cmp x le_rfl)
  · exact ⟨(hp.2 e).round (h _) (h _) (h _),
      by simpa [add_comm] using (hp.2 e).flip.round (h _) (h _) (h _)⟩

theorem of_int {N : D → ℤ} (hn : S.Integral A N) :
    S.Solves A (fun i => (N i : ℚ)) ∧ ∀ i, Away (N i : ℚ) := by
  refine ⟨⟨fun i hi => by simp [hn.1 i hi], fun e => ?_⟩,
    fun i => ⟨N i, by unfold StrictAt; constructor <;> linarith⟩⟩
  have edge := hn.2 e
  dsimp only at edge ⊢
  by_cases lt : N (S.L e) + N (S.R e) < A e
  · rw [ite_eq_left lt] at edge
    have h : N (S.L e) + N (S.R e) + 1 ≤ A e := by omega
    have g : (N (S.L e) : ℚ) + (N (S.R e) : ℚ) + 1 ≤ (A e : ℚ) := by exact_mod_cast h
    rw [edge.1,edge.2]
    push_cast
    unfold Step Gate
    refine ⟨by ring, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
  · rw [ite_eq_right lt] at edge
    have g : (A e : ℚ) ≤ (N (S.L e) : ℚ) + (N (S.R e) : ℚ) := by exact_mod_cast not_lt.mp lt
    rw [edge.1,edge.2]
    push_cast
    unfold Step Gate
    refine ⟨by ring, by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩

theorem criterion [Fintype E] [Fintype D] (tel : S.Telescopes) (base : ∃ P, S.Solves A P) :
    (∃ N, S.Integral A N) ↔ ∀ i, ∃ P, S.Solves A P ∧ Away (P i) := by
  constructor
  · rintro ⟨N,hn⟩ i
    exact ⟨_,(of_int hn).1,(of_int hn).2 i⟩
  · intro free
    obtain ⟨P,hp,ok⟩ := together (S.Solves A) base
      (fun _ _ hp hq _ => Solves.mix tel hp hq) free univ
    exact round_all hp (fun i => ok i (mem_univ i))

#print axioms criterion
end Slots

end LECC.Threshold
