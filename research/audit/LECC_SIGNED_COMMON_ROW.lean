import GeneralListEdgeColoringSpec
import LECC_SIGNED_EXCHANGE
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Finding common colors and restoring a matching
The graph enters through its initial ordinary row equations, an integer
kernel certificate for a chosen set of links and a residual coloring lemma.
The signed exchange expansion and the proof of nonvanishing for the
residual must be supplied separately. See LECC_SIGNED_COMMON_ROW.md.
-/

noncomputable section
namespace LECC.CommonRow
open Finset
open scoped Classical

variable {I : Type}

/-- Fewer homogeneous equations than unknowns have a nonzero integral
solution. The columns may be any finite set, not necessarily an interval. -/
theorem integer_kernel {d : ℕ} (C : Finset I) (B : Fin d → I → ℤ)
    (many : d < C.card) :
    ∃ u : I → ℤ, (∃ a ∈ C, u a ≠ 0) ∧ ∀ i, ∑ c ∈ C, B i c * u c = 0 := by
  induction d generalizing C with
  | zero =>
      obtain ⟨a,ha⟩ := card_pos.mp many
      exact ⟨fun _ => 1, ⟨a,ha,one_ne_zero⟩,fun i => Fin.elim0 i⟩
  | succ d ih =>
    by_cases z : ∀ a ∈ C, B 0 a = 0
    · obtain ⟨u,nu,eq⟩ := ih C (fun i => B i.succ) (by omega)
      refine ⟨u,nu,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact sum_eq_zero fun a ha => by rw [z a ha, zero_mul]
      | succ i => exact eq i
    push Not at z
    obtain ⟨a,ha,ba⟩ := z
    let D := C.erase a
    have nd : d < D.card := by unfold D; rw [card_erase_of_mem ha]; omega
    let B' : Fin d → I → ℤ := fun i c => B 0 a * B i.succ c - B i.succ a * B 0 c
    obtain ⟨u,⟨b,hb,ub⟩,eq⟩ := ih D B' nd
    let w : I → ℤ := fun c => if c = a then -(∑ j ∈ D, B 0 j * u j) else B 0 a * u c
    refine ⟨w, ⟨b,(mem_erase.mp hb).2,?_⟩,?_⟩
    · simp only [w,ite_eq_right (mem_erase.mp hb).1]
      exact mul_ne_zero ba ub
    intro i
    have transform : (∑ c ∈ C, B i c * w c) =
        B 0 a * (∑ c ∈ D, B i c * u c) - B i a * (∑ c ∈ D, B 0 c * u c) := by
      rw [← add_sum_erase C _ ha]
      have rest : (∑ c ∈ D, B i c * w c) = B 0 a * ∑ c ∈ D, B i c * u c := by
        rw [mul_sum]
        refine sum_congr rfl fun c hc => ?_
        simp only [w,ite_eq_right (mem_erase.mp hc).1]
        ring
      rw [rest]
      simp only [w,ite_true]
      ring
    rw [transform]
    cases i using Fin.cases with
    | zero => exact sub_self _
    | succ i =>
      refine Eq.trans ?_ (eq i)
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by dsimp [B']; ring

/-- Take out a common factor without needing Smith normal form. -/
theorem primitive {d p : ℕ} (C : Finset I) (B : Fin d → I → ℤ)
    (many : d < C.card) (pbig : 1 < p) :
    ∃ u : I → ℤ, (∃ a ∈ C, ¬ (p : ℤ) ∣ u a) ∧ ∀ i, ∑ c ∈ C, B i c * u c = 0 := by
  let P := fun n : ℕ => ∃ u : I → ℤ, (∃ a ∈ C, u a ≠ 0 ∧ (u a).natAbs = n)
    ∧ ∀ i, ∑ c ∈ C, B i c * u c = 0
  have ex : ∃ n, P n := by
    obtain ⟨u,⟨a,ha,hua⟩,eq⟩ := integer_kernel C B many
    exact ⟨_,u,⟨a,ha,hua,rfl⟩,eq⟩
  obtain ⟨u,⟨a,ha,hua,n⟩,eq⟩ := Nat.find_spec ex
  refine ⟨u,?_,eq⟩
  by_contra! common
  let w := fun c => u c / (p : ℤ)
  have cp (c) (hc : c ∈ C) : (p : ℤ) * w c = u c := Int.mul_ediv_cancel' (common c hc)
  have nw : w a ≠ 0 := by
    intro f
    exact hua ((cp a ha).symm.trans (by rw [f,mul_zero]))
  have less : (w a).natAbs < Nat.find ex := by
    rw [← n,← cp a ha,Int.natAbs_mul,Int.natAbs_natCast]
    simpa using Nat.mul_lt_mul_of_pos_right pbig (Int.natAbs_pos.mpr nw)
  have min : P (w a).natAbs := by
    refine ⟨w,⟨a,ha,nw,rfl⟩,?_⟩
    intro i
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
    rw [mul_zero,← eq i,mul_sum]
    exact sum_congr rfl fun c hc => by rw [mul_left_comm,cp c hc]
  exact (Nat.find_min' ex min).not_gt less

open LECC.Exchange Polynomial

/-- Complete (10), including the coordinates outside both lists. -/
theorem intersection_vector {A B : Finset I} {R : Type} [CommRing R]
    {n : R} {V : I → R} (h : Constraint A B n V)
    (size : 2 ≤ A.card) (ne : A ≠ B) (same : A.card = B.card) (z : I) :
    V z = if z ∈ A ∩ B then n else 0 := by
  by_cases za : z ∈ A
  · simpa only [mem_inter,za,true_and] using h.inside size ne same za
  rw [ite_eq_right (show z ∉ A ∩ B from fun g => za (mem_inter.mp g).1)]
  by_cases zb : z ∈ B
  · simpa only [za,not_false_eq_true,ite_false] using
      h.reverse.inside (same ▸ size) ne.symm same.symm zb
  obtain ⟨a,h₀⟩ := (sdiff_nonempty (s := A) (t := B)).mpr
    (fun sub => ne (eq_of_subset_of_card_le sub same.ge))
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h₀
  obtain ⟨b,hba,ab⟩ : ∃ b ∈ A, a ≠ b := by
    by_contra! no
    have one := (card_le_one_iff (s := A)).mpr (fun {i j} hi hj => (no i hi).symm.trans (no j hj))
    omega
  have az : a ≠ z := fun e => za (e ▸ ha)
  have bz : b ≠ z := fun e => za (e ▸ hba)
  have h1 : a ∉ insert b (insert z (∅ : Finset I)) := by simp [ab,az]
  have h2 : b ∉ insert z (∅ : Finset I) := by simp [bz]
  have h3 : z ∉ (∅ : Finset I) := notMem_empty z
  have g := h (insert a (insert b (insert z (∅ : Finset I)))) (fun _ => 1)
  have va := h.inside size ne same ha
  have vb := h.inside size ne same hba
  apply C_injective (R := R)
  by_cases hbb : b ∈ B <;>
    simpa only [sum_insert h1,sum_insert h2,sum_insert h3,sum_empty,el_next,
      h1,h2,h3,el_zero,el_empty,ha,hb,hba,hbb,za,zb,va,vb,ite_true,ite_false,
      not_false_eq_true,zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one,sub_zero,map_zero,
      add_eq_left] using g

theorem detect {p a m : ℕ} (prime : Nat.Prime p) (power : p^a ∣ m)
    {n t : ℤ} (nz : ¬ (↑(p^a) : ℤ) ∣ n) (eq : (n : ZMod m) * (t : ZMod m) = 0) :
    (p : ℤ) ∣ t := by
  rw [← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at eq
  have h := (Int.ofNat_dvd.mpr power).trans eq
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  rw [Int.natCast_dvd] at nz ⊢
  by_contra no
  exact nz (((prime.coprime_iff_not_dvd.mpr no).pow_left a).dvd_of_dvd_mul_right h)

variable {E : Type} {p a m : ℕ}

def live (L : E → Finset I) (C : Finset I) (u : I → ℤ) (p : ℕ) (e : E) :=
  ∀ c ∈ C, ¬(p : ℤ) ∣ u c → c ∈ L e

/-- It suffices that all large coefficients are present at the parent.
A child cannot drop one of them, even for a nonunit prime power residue. -/
theorem live_step {L : E → Finset I} {C : Finset I} {u : I → ℤ} {e f : E}
    {n : ℤ} {V : I → ZMod m}
    (prime : Nat.Prime p) (power : p^a ∣ m) (nz : ¬ (↑(p^a) : ℤ) ∣ n)
    (size : 2 ≤ (L e).card) (same : (L e).card = (L f).card)
    (law : Constraint (L e) (L f) (n : ZMod m) V)
    (total : ∑ c ∈ C, u c = 0) (zero : ∑ c ∈ C, V c * u c = 0)
    (parent : live L C u p e) : live L C u p f := by
  intro c hc uc
  have ec := parent c hc uc
  by_contra fc
  have diff : L e ≠ L f := fun h => fc (h ▸ ec)
  have nzn : (n : ZMod m) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun z => nz ((Int.ofNat_dvd.mpr power).trans z)
  let inside := C.filter (fun j => j ∈ L e ∩ L f)
  have vanish : (n : ZMod m) * (↑(∑ j ∈ inside, u j) : ZMod m) = 0 := by
    refine Eq.trans ?_ zero
    unfold inside
    rw [sum_filter, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [intersection_vector law size diff same]
    by_cases h : j ∈ L e ∩ L f <;> simp only [h,ite_true,ite_false,
      zero_mul,mul_zero,Int.cast_zero]
  have div : (p : ℤ) ∣ ∑ j ∈ inside, u j := detect prime power nz vanish
  let rest := C.erase c
  have sub : inside ⊆ rest := by
    intro j hj
    obtain ⟨jc,jm⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨fun h => fc (h ▸ (mem_inter.mp jm).2), jc⟩
  have tail : (p : ℤ) ∣ ∑ j ∈ rest \ inside, u j := by
    refine Finset.dvd_sum fun j hj => ?_
    obtain ⟨hr,hi⟩ := mem_sdiff.mp hj
    obtain ⟨d,jc⟩ := mem_erase.mp hr
    by_contra uj
    have ej := parent j jc uj
    have fj : j ∈ L f := by
      by_contra g
      exact d (card_le_one_iff.mp (law.close size same nzn) (mem_sdiff.mpr ⟨ej,g⟩) (mem_sdiff.mpr ⟨ec,fc⟩))
    exact hi (mem_filter.mpr ⟨jc,mem_inter.mpr ⟨ej,fj⟩⟩)
  have full := dvd_add tail div
  rw [sum_sdiff sub] at full
  have aux : (p : ℤ) ∣ ∑ j ∈ rest, u j := by
    simpa only [sub_add_cancel] using full
  apply uc
  rw [show rest = C.erase c from rfl, sum_erase_eq_sub hc, total, zero_sub] at aux
  exact dvd_neg.mp aux

variable [Fintype E] {d k : ℕ}
def bit (L : E → Finset I) (c : I) (g : E) : ℤ := if c ∈ L g then 1 else 0

def dot (r x : E → ℤ) := ∑ g, r g * x g

def mix (L : E → Finset I) (C : Finset I) (u : I → ℤ) (g : E) :=
  ∑ c ∈ C, bit L c g * u c

theorem dot_mix (r : E → ℤ) (L : E → Finset I) (C : Finset I) (u : I → ℤ) :
    dot r (mix L C u) = ∑ c ∈ C, dot r (bit L c) * u c := by
  unfold dot mix
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- Rows N and R are computed on the ordinary graph. One can use for B
any d new rows giving a basis modulo N, after clearing denominators. -/
def Gap (d : ℕ) (link : E → E → Prop) (N : E → E → ℤ) (R : E → E → E → ℤ) : Prop :=
  ∃ B : Fin d → E → ℤ, ∀ x : E → ℤ, (∀ e, dot (N e) x = 0) →
    (∀ i, dot (B i) x = 0) → ∀ e f, link e f → dot (R e f) x = 0

/-- The modulus can vary from link to link. For R take minus the centered
ordinary weight vector, so that its evaluation is ν U − k T. -/
def Law (p : ℕ) (link : E → E → Prop) (N : E → E → ℤ)
    (R : E → E → E → ℤ) (L : E → Finset I) : Prop :=
  (∀ e c, dot (N e) (bit L c) = 0) ∧
  ∀ e f, link e f → ∃ m a : ℕ, p^a ∣ m ∧ ¬ (↑(p^a) : ℤ) ∣ N e f ∧
    Constraint (L e) (L f) (N e f : ZMod m) (fun c => ↑(dot (R e f) (bit L c)))

variable {L : E → Finset I} {link : E → E → Prop} {N : E → E → ℤ}
    {R : E → E → E → ℤ} {root : E} {M : E → Prop}

/-- All endpoints of interest are reachable from the root by the chosen links. -/
def Covers (root : E) (link : E → E → Prop) (M : E → Prop) : Prop :=
  ∀ P : E → Prop, P root → (∀ e f, link e f → P e → P f) → ∀ f, M f → P f

def common (L : E → Finset I) (root : E) (M : E → Prop) : Finset I :=
  (L root).filter (fun c => ∀ f, M f → c ∈ L f)

/-- Among any d+2 initial names at least two survive. -/
theorem two {C : Finset I} (prime : Nat.Prime p) (large : 2 ≤ k)
    (size : ∀ e, (L e).card = k)
    (gap : Gap d link N R) (law : Law p link N R L)
    (cover : Covers root link M) (init : C ⊆ L root) (many : d+1 < C.card) :
    2 ≤ (C ∩ common L root M).card := by
  obtain ⟨B,split⟩ := gap
  let D : Fin (d+1) → I → ℤ := Fin.cons (fun _ => 1) (fun i c => dot (B i) (bit L c))
  obtain ⟨u,⟨a,ha,na⟩,eq⟩ := primitive C D many prime.one_lt
  have total : ∑ c ∈ C, u c = 0 := by simpa [D] using eq 0
  have old (e) : dot (N e) (mix L C u) = 0 := by
    rw [dot_mix]
    exact sum_eq_zero fun i _ => by rw [law.1,zero_mul]
  have added (i) : dot (B i) (mix L C u) = 0 := by
    rw [dot_mix]
    simpa only [D, Fin.cons_succ] using eq i.succ
  have base : live L C u p root := fun _ hc _ => init hc
  have advance (e f) (h : link e f) : live L C u p e → live L C u p f := by
    obtain ⟨m,a,pw,nz,con⟩ := law.2 e f h
    have t := split _ old added e f h
    rw [dot_mix] at t
    apply live_step prime pw nz (by rw [size]; exact large) ((size e).trans (size f).symm)
      con total
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_zero] using
      congrArg (fun z : ℤ => (z : ZMod m)) t
  have mem (c) (hc : c ∈ C) (nc : ¬(p : ℤ) ∣ u c) : c ∈ C ∩ common L root M :=
    mem_inter.mpr ⟨hc,mem_filter.mpr ⟨init hc,
      fun f hf => cover (live L C u p) base advance f hf c hc nc⟩⟩
  by_contra few
  have one : (C ∩ common L root M).card ≤ 1 := by omega
  have rest : (p : ℤ) ∣ ∑ c ∈ C.erase a, u c := by
    apply Finset.dvd_sum
    intro b hb
    obtain ⟨d,hc⟩ := mem_erase.mp hb
    exact by_contra fun nb => d (card_le_one_iff.mp one (mem b hc nb) (mem a ha na))
  rw [sum_erase_eq_sub ha,total,zero_sub] at rest
  exact na (dvd_neg.mp rest)

theorem common_bound (prime : Nat.Prime p) (few : d+2 ≤ k)
    (size : ∀ e, (L e).card = k) (gap : Gap d link N R) (law : Law p link N R L)
    (cover : Covers root link M) :
    k - d ≤ (common L root M).card := by
  let A := common L root M
  have sub : A ⊆ L root := filter_subset _ _
  have alive : A.Nonempty := by
    have h := two prime (k := k) (by omega) size gap law cover (Subset.refl (L root))
      (by rw [size];omega)
    rw [inter_eq_right.mpr sub] at h
    exact card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := alive
  by_contra small
  have count := card_sdiff_add_card_eq_card sub
  rw [size] at count
  change ¬ k - d ≤ A.card at small
  let C := insert a (L root \ A)
  have ha' : a ∉ L root \ A := fun g => (mem_sdiff.mp g).2 ha
  have sz : d+1 < C.card := by unfold C; rw [card_insert_of_notMem ha']; omega
  have incl : C ⊆ L root := insert_subset (sub ha) sdiff_subset
  have h := two prime (k := k) (by omega) size gap law cover incl sz
  have one : (C ∩ A).card ≤ 1 := by
    apply card_le_one_iff.mpr
    have self {c} (hc : c ∈ C ∩ A) : c = a := by
      obtain ⟨hC,hA⟩ := mem_inter.mp hc
      exact (mem_insert.mp hC).resolve_right fun j => (mem_sdiff.mp j).2 hA
    exact fun {_ _} hi hj => (self hi).trans (self hj).symm
  exact (by omega : ¬ 2 ≤ (C ∩ A).card) h

theorem common_name {c : I} (hc : c ∈ common L root M) :
    ∀ e, M e → c ∈ L e := (mem_filter.mp hc).2

open LECC.General
variable {V : Type} {g : E → Sym2 V}
def Residual (g : E → Sym2 V) (M : E → Prop) (t : ℕ) :=
  ∀ D : {e // ¬ M e} → Finset ℕ, (∀ e, t ≤ (D e).card) →
    ∃ c, Proper (fun e : {e // ¬ M e} => g e.val) c ∧ ∀ e, c e ∈ D e

omit [Fintype E] in
theorem restore {L : E → Finset ℕ} (size : ∀ e, k ≤ (L e).card)
    (mat : ∀ i j, Adj g i j → M i → ¬ M j) (finish : Residual g M (k-1))
    {c : ℕ} (used : ∀ e, M e → c ∈ L e) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  let D : {e // ¬ M e} → Finset ℕ := fun e => (L e.val).erase c
  have sz (e : {e // ¬ M e}) : k-1 ≤ (D e).card := by
    unfold D
    have a := size e
    by_cases hc : c ∈ L e
    · rw [card_erase_of_mem hc];omega
    rw [erase_eq_of_notMem hc];omega
  obtain ⟨r,pr,ir⟩ := finish D sz
  refine ⟨fun e => if h : M e then c else r ⟨e,h⟩, ?_, ?_⟩
  · intro i j adj
    by_cases hi : M i
    · have hj := mat i j adj hi
      simp only [dite_eq_left hi,dite_eq_right hj]
      exact (mem_erase.mp (ir ⟨j,hj⟩)).1.symm
    simp only [dite_eq_right hi]
    by_cases hj : M j
    · simp only [dite_eq_left hj]
      exact (mem_erase.mp (ir ⟨i,hi⟩)).1
    simp only [dite_eq_right hj]
    exact pr ⟨i,hi⟩ ⟨j,hj⟩ ⟨fun eq => adj.1 (congrArg Subtype.val eq),adj.2⟩
  intro i
  by_cases hi : M i
  · simp only [dite_eq_left hi]
    exact used i hi
  simp only [dite_eq_right hi]
  exact (mem_erase.mp (ir ⟨i,hi⟩)).2

/-- The ordinary data do not depend on L. The bad-list identities and
the signed-sum theorem for the residual are separate inputs. -/
theorem criterion {L : E → Finset ℕ} (prime : Nat.Prime p)
    (few : d+2 ≤ k) (gap : Gap d link N R) (cover : Covers root link M)
    (mat : ∀ i j, Adj g i j → M i → ¬ M j)
    (finish : Residual g M (k-1)) (large : ∀ e, k ≤ (L e).card)
    (input : ∀ S : E → Finset ℕ, (∀ e, S e ⊆ L e) → (∀ e, (S e).card = k) →
      (¬ ∃ c, Proper g c ∧ ∀ e, c e ∈ S e) → Law p link N R S) :
    ∃ c, Proper g c ∧ ∀ e, c e ∈ L e := by
  have trim (e) : ∃ A : Finset ℕ, A ⊆ L e ∧ A.card = k :=
    exists_subset_card_eq (large e)
  choose S sub size using trim
  by_contra bad
  have no : ¬ ∃ c, Proper g c ∧ ∀ e, c e ∈ S e := by
    rintro ⟨c,pr,h⟩
    exact bad ⟨c,pr,fun e => sub e (h e)⟩
  have h := common_bound prime few size gap (input S sub size no) cover
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (common S root M).card by omega)
  exact bad (restore large mat finish (c := a) (fun e he => sub e (common_name ha e he)))


/-- Direct residue calculation even if k-1 does not vanish modulo m.
Each of (k-1)r and ν(k-1) must vanish separately. -/
theorem residue_variable {S : Type} [CommRing S] (t r x y w u v z n h : S)
    (rn : t*r = 0) (nn : n*t = 0)
    (law : t*r + (y-v)*h + n*((t-1)*(y*u-x*v)-(t+1)*(w-z)) = 0) :
    (y-v)*h = n*(y*u-x*v+w-z) := by
  apply sub_eq_zero.mp
  calc
    _ = (t*r + (y-v)*h + n*((t-1)*(y*u-x*v)-(t+1)*(w-z))) -
      t*r - (n*t)*((y*u-x*v)-(w-z)) := by ring
    _ = 0 := by rw [law,rn,nn,zero_mul,sub_zero,sub_zero]

theorem extract_variable {A B : Finset I} {t n : ℤ} {V : I → ℤ}
    (vanish : (m : ℤ) ∣ n*t)
    (law : ∀ (S : Finset I) (z : I → (ZMod m)[X]), ∃ r : (ZMod m)[X],
      (t : (ZMod m)[X]) * r = 0 ∧
      (t : (ZMod m)[X]) * r + (el A S z 2 - el B S z 2) *
        (∑ i ∈ S, C (V i : ZMod m) * z i)
      + C (n : ZMod m) * ((((t : (ZMod m)[X])-1)) *
        (el A S z 2 * el B S z 1 - el A S z 1 * el B S z 2)
        - ((t : (ZMod m)[X])+1)*(el A S z 3 - el B S z 3)) = 0) :
    Constraint A B (n : ZMod m) (fun c => ↑(V c)) := by
  intro S z
  obtain ⟨r,rn,eq⟩ := law S z
  have nn : C (n : ZMod m) * (t : (ZMod m)[X]) = 0 := by
    rw [← map_intCast (C : ZMod m →+* (ZMod m)[X]), ← map_mul, ← Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr vanish, map_zero]
  exact residue_variable _ _ _ _ _ _ _ _ _ _ rn nn eq

/-- The ordinary fixed-modulus specialization also connects to Identity.extract. -/
theorem fixed_law {U : I → ZMod m} {T : E → E → I → ZMod m}
    (power : p^a ∣ m)
    (active : ∀ e f, link e f → ¬ (↑(p^a) : ℤ) ∣ N e f)
    (ker : ∀ e c, dot (N e) (bit L c) = 0)
    (rows : ∀ e f, link e f → ∀ c,
      (↑(dot (R e f) (bit L c)) : ZMod m) = U c * ↑(N e f) - T e f c)
    (input : ∀ e f, link e f → Identity m (L e) (L f) ↑(N e f) U (T e f)) :
    Law p link N R L := by
  refine ⟨ker, ?_⟩
  intro e f ef
  refine ⟨m,a,power,active e f ef,?_⟩
  rw [funext (rows e f ef)]
  exact (input e f ef).extract

#print axioms residue_variable
#print axioms extract_variable
#print axioms fixed_law

#print axioms integer_kernel
#print axioms primitive
#print axioms intersection_vector
#print axioms detect
#print axioms live_step
#print axioms dot_mix
#print axioms two
#print axioms common_bound
#print axioms restore
#print axioms criterion

end LECC.CommonRow
end
