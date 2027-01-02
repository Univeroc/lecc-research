import LECC_SIGNED_PRIVATE

/-!
# A binary description of every surviving term

The ordinary two rows have been oriented. Each vertex either keeps the
outgoing arm or uses the other allowed arm. The constraints refer to
individual edge positions, so two parallel edges are never identified.
-/

open LECC.General LECC.Signed LECC.SignedStars Finset
open scoped Classical
namespace LECC.PrivateRows.Transfer
noncomputable section
variable {V E : Type} {g : E → Sym2 V}

def moved (j : Fin 6) : Bool := decide (powO j ≠ 2)

def rev (p : Slot) (x : Bool) : Bool := if p = .M then x else false
def cross (p : Slot) (x : Bool) : Bool := if p = .I then x else false

/-- The last three bits record a reversed successor, a crossing mate
and a moving predecessor, in this order. -/
def Test (p : Slot) (x a b c : Bool) : Prop :=
  (p = .O → x = false) ∧ a.toNat + b.toNat = c.toNat ∧
  (a = true → x = true) ∧ (rev p x = true → c = true) ∧ (cross p x = true → b = false)

instance testDec (p : Slot) (x a b c : Bool) : Decidable (Test p x a b c) := by
  unfold Test
  infer_instance

def Fit (p : Slot) (x a b c : Bool) (j : Fin 6) : Prop :=
  Keep p j ∧ moved j = x ∧
    (powO j = 0 ↔ a = true) ∧ (powM j = 0 ↔ b = true) ∧ (powI j = 0 ↔ c = false)

instance fitDec (p : Slot) (x a b c : Bool) (j : Fin 6) : Decidable (Fit p x a b c j) := by
  unfold Fit
  infer_instance

theorem localTest : ∀ p x a b c, Test p x a b c ↔ ∃ j, Fit p x a b c j := by
  intro p
  cases p <;> decide

theorem uniqueFit (p : Slot) (x a b c : Bool) (j k : Fin 6)
    (hj : Fit p x a b c j) (hk : Fit p x a b c k) : j = k := by
  have one : ∀ p j k, Keep p j → Keep p k → moved j = moved k →
      (powO j = 0 ↔ powO k = 0) → (powM j = 0 ↔ powM k = 0) → j = k := by
    intro q
    cases q <;> decide
  exact one p j k hj.1 hk.1 (hj.2.1.trans hk.2.1.symm)
    (hj.2.2.1.trans hk.2.2.1.symm) (hj.2.2.2.1.trans hk.2.2.2.1.symm)

private theorem forwards : ∀ (p : Slot) (j : Fin 6), Keep p j →
    (powO j = 2 ↔ moved j = false) ∧
    (powI j = 2 ↔ rev p (moved j) = true) ∧
    (powM j = 2 ↔ cross p (moved j) = true) := by
  intro q
  cases q <;> decide

private theorem onO : ∀ (j k : Fin 6), powO j + powI k = 2 ↔
    (powO j = 0 ↔ powI k = 2) ∧ (powI k = 0 ↔ powO j = 2) := by decide

private theorem onM : ∀ (j k : Fin 6), powM j + powM k = 2 ↔
    (powM j = 0 ↔ powM k = 2) ∧ (powM k = 0 ↔ powM j = 2) := by decide

def flags (z : V → Fin 6) (v : V) : Bool := moved (z v)

def Binary (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (x : V → Bool) : Prop :=
  ∀ v, Test (p v) (x v) (rev (p (n v)) (x (n v))) (cross (p (m v)) (x (m v))) (x (n.symm v))

def Fits (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (x : V → Bool)
    (z : V → Fin 6) : Prop :=
  ∀ v, Fit (p v) (x v) (rev (p (n v)) (x (n v)))
    (cross (p (m v)) (x (m v))) (x (n.symm v)) (z v)

def Terms (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (z : V → Fin 6) : Prop :=
  (∀ v, Keep (p v) (z v)) ∧ (∀ v, powO (z v) + powI (z (n v)) = 2) ∧
  (∀ v, powM (z v) + powM (z (m v)) = 2)

variable {n : Equiv.Perm V} {m : V → V} {p : V → Slot} {z w : V → Fin 6} {x : V → Bool}

theorem fitsOfTerms (hz : Terms n m p z) : Fits n m p (flags z) z := by
  have h := fun u => forwards _ _ (hz.1 u)
  intro v
  refine ⟨hz.1 v, rfl, ?_, ?_, ?_⟩
  · exact ((onO _ _).mp (hz.2.1 v)).1.trans (h (n v)).2.1
  · exact ((onM _ _).mp (hz.2.2 v)).1.trans (h (m v)).2.2
  · have t := ((onO _ _).mp (hz.2.1 (n.symm v))).2.trans (h (n.symm v)).1
    rw [n.apply_symm_apply] at t
    exact t

theorem binaryOfTerms (hz : Terms n m p z) : Binary n m p (flags z) :=
  fun v => (localTest _ _ _ _ _).mpr ⟨z v, fitsOfTerms hz v⟩

theorem flags_injective (hz : Terms n m p z) (hw : Terms n m p w)
    (eq : flags z = flags w) : z = w := by
  have h := fitsOfTerms hz
  rw [eq] at h
  exact funext fun v => uniqueFit _ _ _ _ _ _ _ (h v) (fitsOfTerms hw v)

theorem termsOfBinary (inv : Function.Involutive m) (hx : Binary n m p x) :
    ∃ z, Terms n m p z ∧ flags z = x := by
  choose z hz using fun v => (localTest _ _ _ _ _).mp (hx v)
  have h (v : V) := forwards _ _ (hz v).1
  have h' (v : V) : moved (z v) = x v := (hz v).2.1
  refine ⟨z,⟨fun v => (hz v).1,?_,?_⟩,funext h'⟩
  · intro v
    apply (onO _ _).mpr
    constructor
    · rw [(hz v).2.2.1,(h (n v)).2.1,h']
    · rw [(hz (n v)).2.2.2.2,(h v).1,h',n.symm_apply_apply]
  · intro v
    apply (onM _ _).mpr
    constructor
    · rw [(hz v).2.2.2.1,(h (m v)).2.2,h']
    · rw [(hz (m v)).2.2.2.1,(h v).2.2,h',inv v]

def correction (p q : Slot) (x : Bool) : ℤ :=
  if p = .M ∧ q = .M ∧ x = true then -1 else 1

def u (j : Fin 6) : ℤ := if powI j = 0 then -1 else 1

private theorem twoU : ∀ j, u j * u j = 1 := by decide

private theorem localSign : ∀ p q j k, Keep p j → Keep q k → powO j + powI k = 2 →
    weight p j = (u j * u k) * correction p q (moved k) := by
  intro a b
  cases a <;> cases b <;> decide

variable [Fintype V]

def sign (n : Equiv.Perm V) (p : V → Slot) (x : V → Bool) : ℤ :=
  ∏ v, correction (p v) (p (n v)) (x (n v))

theorem signedFlags (hz : Terms n m p z) : ∏ v, weight (p v) (z v) =
    sign n p (flags z) := by
  let a (v : V) := u (z v)
  calc
    _ = ∏ v, (a v * a (n v)) * correction (p v) (p (n v)) (flags z (n v)) :=
      prod_congr rfl fun v _ => localSign _ _ _ _ (hz.1 v) (hz.1 (n v)) (hz.2.1 v)
    _ = (∏ v, a v * a v) * sign n p (flags z) := by
      rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp n a,← prod_mul_distrib]
      rfl
    _ = _ := by rw [prod_eq_one fun v _ => twoU (z v), one_mul]

omit [Fintype V] in
theorem mateInvolutive (F : Frame g) : Function.Involutive F.mate := by
  intro v
  have h : s(v,F.mate v) = s(F.mate v,F.mate (F.mate v)) := by
    rw [← F.across,← F.across (F.mate v),← F.mid]
  rcases Sym2.eq_iff.mp h with a|a
  · exact (a.1.trans a.2).symm
  · exact a.1.symm

variable [Fintype E]

theorem isTerm (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag) :
    Terms F.next F.mate p z ↔ F.total z = target ∧ ∀ v, Keep (p v) (z v) := by
  constructor
  · intro h
    refine ⟨?_,h.1⟩
    ext e
    change F.total z e = 2
    let v := (g e).out.1
    have hv : v ∈ g e := Sym2.out_fst_mem _
    rcases ((F.around v).covers e).mp hv with heq | heq | heq
    · rw [heq,eqO F nl]
      exact h.2.1 _
    · rw [heq,eqM F nl]
      exact h.2.2 _
    · have he := F.link (F.next.symm v)
      rw [Equiv.apply_symm_apply] at he
      rw [heq,← he,eqO F nl]
      exact h.2.1 _
  · rintro ⟨h,hk⟩
    refine ⟨hk,fun v => ?_,fun v => ?_⟩
    · rw [← eqO F nl,h]
      rfl
    · rw [← eqM F nl,h]
      rfl

def binaryScore (n : Equiv.Perm V) (m : V → V) (p : V → Slot) : ℤ :=
  ∑ x : V → Bool with Binary n m p x, sign n p x

theorem score_eq_binary (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag) (p : V → Slot) :
    scoreOf F.s p = binaryScore F.next F.mate p := by
  let S := univ.filter (Terms F.next F.mate p)
  have eq : scoreOf F.s p = ∑ z ∈ S, ∏ v, weight (p v) (z v) := by
    unfold scoreOf score S
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    change (if F.total z = target then ∏ v, weight (p v) (z v) else 0) = _
    rw [isTerm F nl]
    by_cases h : F.total z = target
    · simp only [h,true_and,ite_true]
      by_cases hk : ∀ v, Keep (p v) (z v)
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        push Not at hk
        obtain ⟨v,hv⟩ := hk
        have hw : weight (p v) (z v) = 0 := ite_eq_right hv
        exact prod_eq_zero (mem_univ v) hw
    · simp only [h,false_and,ite_false]
  rw [eq]
  refine sum_bij (fun z _ => flags z) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, binaryOfTerms (mem_filter.mp hz).2⟩
  · intro z hz w hw he
    exact flags_injective (mem_filter.mp hz).2 (mem_filter.mp hw).2 he
  · intro x hx
    obtain ⟨z,hz,he⟩ := termsOfBinary (mateInvolutive F) (mem_filter.mp hx).2
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,he⟩
  · intro z hz
    exact signedFlags (mem_filter.mp hz).2

theorem colourBinary (F : Frame g) (nl : ∀ e, ¬ (g e).IsDiag)
    (L : E → Finset ℕ) (size : ∀ e, (L e).card = 3)
    (p : V → Slot) (fresh : ∀ v, Special L ((F.s v).rotate (p v)))
    (nz : binaryScore F.next F.mate p ≠ 0) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  rw [← score_eq_binary F nl] at nz
  obtain ⟨f,hf,hgood⟩ := colourCells F.s p L size fresh (totalCount F nl) nz
  refine ⟨f,?_,hf⟩
  rintro e d ⟨ne,v,he,hd⟩
  obtain ⟨hom,hmi,hoi⟩ := hgood v
  rw [(F.around v).covers] at he hd
  rcases he with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    first | assumption | exact Ne.symm (by assumption) | exact (ne rfl).elim

#print axioms termsOfBinary
#print axioms score_eq_binary
#print axioms colourBinary

end
end LECC.PrivateRows.Transfer
