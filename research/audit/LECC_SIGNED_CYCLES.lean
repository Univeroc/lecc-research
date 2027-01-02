import LECC_SIGNED_TRANSFER

/-!
# Moving sets are exactly closed sets of compatible directed cycles

A switch changes one outgoing edge. Its alternative head used to receive
an edge from another vertex jump v. The resulting map on switched vertices
has to be onto and hence a permutation.
-/

open LECC.General LECC.Signed Finset Relation
open scoped Classical
namespace LECC.PrivateRows.Transfer
noncomputable section
variable {V E : Type} {g : E → Sym2 V}
variable {n : Equiv.Perm V} {m t : V → V} {p : V → Slot} {x : V → Bool}

def Loop (t : V → V) (v : V) :=
  ReflTransGen (fun a b => t a = b) (t v) v

def Forward (t : V → V) (x : V → Bool) :=
  ∀ v, x v = true → x (t v) = true

def Onto (t : V → V) (x : V → Bool) :=
  ∀ v, x v = true → ∃ w, x w = true ∧ t w = v

theorem reach_closed {r : V → V → Prop} {q : V → Prop}
    (h : ∀ v, q v → ∀ w, r v w → q w) {a b : V} (hr : ReflTransGen r a b) (ha : q a) :
    q b := by
  induction hr with
  | refl => exact ha
  | tail _ he ih => exact h _ ih _ he

theorem ofLoops (fw : Forward t x) (lp : ∀ v, x v = true → Loop t v) : Onto t x := by
  intro v hv
  rcases (lp v hv).cases_tail with e|⟨w,hw,he⟩
  · exact ⟨v,hv,e.symm⟩
  · have h : ∀ a, x a = true → ∀ b, t a = b → x b = true := by
      rintro a ha _ rfl
      exact fw a ha
    exact ⟨w,reach_closed h hw (fw v hv),he⟩

theorem injOn [Finite V] (fw : Forward t x) (onto : Onto t x)
    {a b : V} (ha : x a = true) (hb : x b = true) (eq : t a = t b) : a = b := by
  let f (v : {y // x y = true}) : {y // x y = true} := ⟨t v.val,fw v.val v.property⟩
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨w,hw,he⟩ := onto v.val v.property
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr surj
  exact congrArg Subtype.val (hinj (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) (Subtype.ext eq))

theorem loopsOfOnto [Finite V] (fw : Forward t x) (onto : Onto t x)
    (v : V) (hv : x v = true) : Loop t v := by
  let D := {w // x w = true ∧ ReflTransGen (fun a b => t a = b) (t v) w}
  let f (z : D) : D := ⟨t z.val,fw _ z.property.1,z.property.2.tail rfl⟩
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (injOn fw onto a.property.1 b.property.1 (congrArg Subtype.val h))
  obtain ⟨w,he⟩ := Finite.surjective_of_injective hinj ⟨t v,fw _ hv,.refl⟩
  have hw : w.val = v := injOn fw onto w.property.1 hv (congrArg Subtype.val he)
  have hr := w.property.2
  rw [hw] at hr
  exact hr

def jump (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v : V) : V :=
  if p v = .M then n.symm (n.symm v) else n.symm (m v)

def arc (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v w : V) : Prop :=
  jump n m p v = w ∨ p v = .M ∧ n.symm v = w

def Eligible (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (v : V) : Prop :=
  p v ≠ .O ∧ Loop (jump n m p) v

def Conflict (m : V → V) (p : V → Slot) (v w : V) : Prop :=
  p v = .I ∧ p w = .I ∧ m v = w

def Closed (n : Equiv.Perm V) (m : V → V) (p : V → Slot) (x : V → Bool) : Prop :=
  ∀ v, x v = true → Eligible n m p v ∧
    (∀ w, arc n m p v w → x w = true) ∧ ∀ w, Conflict m p v w → x w = false

private theorem binAdd : ∀ (a b c : Bool), a.toNat + b.toNat = c.toNat ↔
    (a = true → c = true) ∧ (b = true → c = true) ∧
    (c = true → a = true ∨ b = true) ∧ (a = true → b = true → False) := by decide

private theorem revTrue : ∀ q b, rev q b = true ↔ q = .M ∧ b = true := by
  intro q
  cases q <;> decide

private theorem crossTrue : ∀ q b, cross q b = true ↔ q = .I ∧ b = true := by
  intro q
  cases q <;> decide

theorem binForward (inv : Function.Involutive m) (hx : Binary n m p x) :
    Forward (jump n m p) x := by
  intro v hv
  cases hp : p v with
  | O => exact absurd ((hx v).1 hp) (by simp [hv])
  | M =>
    have h := ((binAdd _ _ _).mp (hx (n.symm v)).2.1).1
    rw [n.apply_symm_apply] at h
    simpa only [jump,hp,ite_true] using h ((revTrue _ _).mpr ⟨hp,hv⟩)
  | I =>
    have h := ((binAdd _ _ _).mp (hx (m v)).2.1).2.1
    rw [inv v] at h
    simpa [jump,hp] using h ((crossTrue _ _).mpr ⟨hp,hv⟩)

theorem binOnto (inv : Function.Involutive m) (hx : Binary n m p x) :
    Onto (jump n m p) x := by
  intro v hv
  have h := ((binAdd _ _ _).mp (hx (n v)).2.1).2.2.1
  rw [n.symm_apply_apply] at h
  rcases h hv with ha|hb
  · obtain ⟨hp,hx'⟩ := (revTrue _ _).mp ha
    exact ⟨_,hx',by simp [jump,hp]⟩
  · obtain ⟨hp,hx'⟩ := (crossTrue _ _).mp hb
    exact ⟨_,hx',by simp [jump,hp,inv (n v)]⟩

theorem closedOfBinary [Finite V] (inv : Function.Involutive m) (hx : Binary n m p x) :
    Closed n m p x := by
  have fw := binForward inv hx
  intro v hv
  refine ⟨⟨fun h => absurd ((hx v).1 h) (by simp [hv]),
    loopsOfOnto fw (binOnto inv hx) v hv⟩,?_,?_⟩
  · rintro w (rfl|⟨hp,rfl⟩)
    · exact fw v hv
    · exact (hx v).2.2.2.1 ((revTrue _ _).mpr ⟨hp,hv⟩)
  · rintro w ⟨hp,hq,rfl⟩
    have h := (hx v).2.2.2.2 ((crossTrue _ _).mpr ⟨hp,hv⟩)
    simpa [cross,hq] using h

theorem binaryOfClosed [Finite V] (inv : Function.Involutive m) (hx : Closed n m p x) :
    Binary n m p x := by
  have fw : Forward (jump n m p) x := fun v hv => (hx v hv).2.1 _ (.inl rfl)
  have onto := ofLoops fw (fun v hv => (hx v hv).1.2)
  intro v
  refine ⟨fun hp => Bool.eq_false_of_not_eq_true fun hv => (hx v hv).1.1 hp,?_,?_,?_,?_⟩
  · apply (binAdd _ _ _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro ha
      obtain ⟨hp,hn⟩ := (revTrue _ _).mp ha
      simpa [jump,hp] using fw _ hn
    · intro hb
      obtain ⟨hp,hm⟩ := (crossTrue _ _).mp hb
      simpa [jump,hp,inv v] using fw _ hm
    · intro hc
      obtain ⟨w,hw,he⟩ := onto _ hc
      cases hp : p w with
      | O => exact ((hx w hw).1.1 hp).elim
      | M =>
        have hwv : w = n v := by
          simp only [jump,hp,ite_true] at he
          exact n.symm_apply_eq.mp (n.symm.injective he)
        subst w
        exact .inl ((revTrue _ _).mpr ⟨hp,hw⟩)
      | I =>
        have hwv : w = m v := by
          simp [jump,hp] at he
          rw [← he, inv w]
        subst w
        exact .inr ((crossTrue _ _).mpr ⟨hp,hw⟩)
    · intro ha hb
      obtain ⟨hn,hn'⟩ := (revTrue _ _).mp ha
      obtain ⟨hm,hm'⟩ := (crossTrue _ _).mp hb
      have he : n v = m v := injOn fw onto hn' hm' (by simp [jump,hn,hm,inv v])
      rw [he,hm] at hn
      contradiction
  · intro ha
    obtain ⟨hp,hn⟩ := (revTrue _ _).mp ha
    simpa only [n.symm_apply_apply] using (hx _ hn).2.1 _ (.inr ⟨hp,rfl⟩)
  · intro ht
    obtain ⟨hp,hv⟩ := (revTrue _ _).mp ht
    exact (hx v hv).2.1 _ (.inr ⟨hp,rfl⟩)
  · intro ht
    obtain ⟨hp,hv⟩ := (crossTrue _ _).mp ht
    apply Bool.eq_false_of_not_eq_true
    intro hb
    obtain ⟨hq,hm⟩ := (crossTrue _ _).mp hb
    have hh := (hx v hv).2.2 _ ⟨hp,hq,rfl⟩
    simp [hm] at hh

theorem binary_iff_closed [Finite V] (inv : Function.Involutive m) :
    Binary n m p x ↔ Closed n m p x :=
  ⟨closedOfBinary inv, binaryOfClosed inv⟩

#print axioms binary_iff_closed
end
end LECC.PrivateRows.Transfer
