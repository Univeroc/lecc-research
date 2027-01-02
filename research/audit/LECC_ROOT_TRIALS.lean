import GeneralListEdgeColoringSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
List-respecting two-colour changes at one missing edge.
The input is an actual colouring off the hole. One common colouring
specifies the old colour at every possible obstruction.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.RootTrials

abbrev Trial := ℕ × ℕ
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {φ : E → ℕ}
    {e f h : E} {t : Trial}

def swap (t : Trial) (x : ℕ) : ℕ :=
  if x = t.1 then t.2 else if x = t.2 then t.1 else x

structure Near (g : E → Sym2 V) (L : E → Finset ℕ) (φ : E → ℕ) (e : E) : Prop where
  listed : ∀ f, f ≠ e → φ f ∈ L f
  proper : ∀ f h, f ≠ e → h ≠ e → Adj g f h → φ f ≠ φ h

inductive Reach (g : E → Sym2 V) (L : E → Finset ℕ) (φ : E → ℕ)
    (e : E) (t : Trial) : E → Prop
  | seed {f : E} (a : Adj g e f) (z : φ f = t.1) : Reach g L φ e t f
  | next {f h : E} (r : Reach g L φ e t f)
      (ok : swap t (φ f) ∈ L f) (away : ¬(Adj g e f ∧ φ f = t.2))
      (a : Adj g f h) (ne : h ≠ e) (col : φ h = t.1 ∨ φ h = t.2) :
      Reach g L φ e t h

def Stop (g : E → Sym2 V) (L : E → Finset ℕ) (φ : E → ℕ)
    (e : E) (t : Trial) (f : E) : Prop :=
  Reach g L φ e t f ∧ (swap t (φ f) ∉ L f ∨ (Adj g e f ∧ φ f = t.2))

def Clear (g : E → Sym2 V) (L : E → Finset ℕ) (φ : E → ℕ)
    (e : E) (t : Trial) : Prop := ∀ f, ¬ Stop g L φ e t f

theorem Reach.info (r : Reach g L φ e t f) :
    f ≠ e ∧ (φ f = t.1 ∨ φ f = t.2) := by
  cases r with
  | seed a z => exact ⟨Ne.symm a.1, Or.inl z⟩
  | next _ _ _ _ ne col => exact ⟨ne,col⟩

private theorem symmAdj (a : Adj g f h) : Adj g h f := by
  obtain ⟨ne,x,hf,hh⟩ := a
  exact ⟨ne.symm,x,hh,hf⟩

theorem Clear.finish (H : Near g L φ e) (z : t.1 ∈ L e) (ne : t.1 ≠ t.2)
    (ok : Clear g L φ e t) : ∃ c, Proper g c ∧ ∀ i, c i ∈ L i := by
  let c (i : E) := if i = e then t.1 else
    if Reach g L φ e t i then swap t (φ i) else φ i
  have allow (i : E) (r : Reach g L φ e t i) :
      swap t (φ i) ∈ L i ∧ ¬ (Adj g e i ∧ φ i = t.2) := by
    exact ⟨Classical.byContradiction (fun h => ok i ⟨r,Or.inl h⟩),fun h => ok i ⟨r,Or.inr h⟩⟩
  have touch (i : E) (a : Adj g e i) : c e ≠ c i := by
    have ie := Ne.symm a.1
    by_cases r : Reach g L φ e t i
    · have hi : φ i = t.1 := r.info.2.resolve_right (fun h => (allow i r).2 ⟨a,h⟩)
      simpa [c,ie,r,swap,hi] using ne
    · have hi : φ i ≠ t.1 := fun h => r (.seed a h)
      simpa [c,ie,r] using hi.symm
  have mixed (i j : E) (a : Adj g i j) (je : j ≠ e)
      (r : Reach g L φ e t i) (s : ¬ Reach g L φ e t j) : c i ≠ c j := by
    have bad : ¬(φ j = t.1 ∨ φ j = t.2) := fun h =>
      s (.next r (allow i r).1 (allow i r).2 a je h)
    rcases r.info.2 with hi|hi
    · simpa [c,r.info.1,je,r,s,swap,hi] using
        (show t.2 ≠ φ j from fun w => bad (Or.inr w.symm))
    · simpa [c,r.info.1,je,r,s,swap,hi,Ne.symm ne] using
        (show t.1 ≠ φ j from fun w => bad (Or.inl w.symm))
  refine ⟨c,?_,?_⟩
  · intro i j a
    by_cases ie : i = e
    · subst i
      exact touch _ a
    by_cases je : j = e
    · subst j
      exact Ne.symm (touch _ (symmAdj a))
    have unequal := H.proper i j ie je a
    by_cases r : Reach g L φ e t i
    · by_cases s : Reach g L φ e t j
      · have ri := r.info.2
        have sj := s.info.2
        simp only [c, ie, je, r, s,swap]
        grind
      · exact mixed i j a je r s
    · by_cases s : Reach g L φ e t j
      · exact Ne.symm (mixed j i (symmAdj a) ie s r)
      · simpa [c,ie,je,r,s] using unequal
  · intro i
    by_cases ie : i = e
    · simpa [c,ie] using z
    by_cases r : Reach g L φ e t i
    · simpa [c,ie,r] using (allow i r).1
    · simpa [c,ie,r] using H.listed i ie

variable [Fintype E]
theorem capacity (H : Near g L φ e) (T : Finset Trial)
    (w : Trial → ℕ) (A : Trial → E → ℕ → Prop)
    (cover : ∀ t ∈ T, ∀ i, Stop g L φ e t i → A t i (φ i))
    (cap : E → ℕ)
    (bound : ∀ i, i ≠ e → ∀ x ∈ L i, ∑ t ∈ T, (if A t i x then w t else 0) ≤ cap i)
    (away : ∀ t ∈ T, ¬ Clear g L φ e t) :
    ∑ t ∈ T, w t ≤ ∑ i ∈ univ.erase e, cap i := by
  classical
  calc
    _ ≤ ∑ t ∈ T, ∑ i ∈ univ.erase e, (if A t i (φ i) then w t else 0) := by
      apply sum_le_sum
      intro t ht
      have bad := away t ht
      unfold Clear at bad
      push Not at bad
      obtain ⟨i,hi⟩ := bad
      have hi' : i ∈ univ.erase e := mem_erase.mpr ⟨hi.1.info.1,mem_univ _⟩
      have hs := single_le_sum (f := fun j => if A t j (φ j) then w t else 0)
        (fun _ _ => Nat.zero_le _) hi'
      simpa only [cover t ht i hi, ↓reduceIte] using hs
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i hi =>
        bound i (mem_erase.mp hi).1 (φ i) (H.listed i (mem_erase.mp hi).1)

theorem joint (H : Near g L φ e) (T : Finset Trial)
    (z : ∀ t ∈ T, t.1 ∈ L e) (ne : ∀ t ∈ T, t.1 ≠ t.2)
    (w : Trial → ℕ) (A : Trial → E → ℕ → Prop)
    (cover : ∀ t ∈ T, ∀ i, Stop g L φ e t i → A t i (φ i))
    (cap : E → ℕ)
    (bound : ∀ i, i ≠ e → ∀ x ∈ L i, ∑ t ∈ T, (if A t i x then w t else 0) ≤ cap i)
    (gap : ∑ i ∈ univ.erase e, cap i < ∑ t ∈ T, w t) :
    ∃ c, Proper g c ∧ ∀ i, c i ∈ L i := by
  by_contra hx
  exact gap.not_ge (capacity H T w A cover cap bound
    (fun t ht ok => hx (ok.finish H (z t ht) (ne t ht))))

omit [Fintype E] in
theorem separated {T : Finset Trial} {s : Trial}
    (sep : ∀ p ∈ T, ∀ q ∈ T, p.1 ≠ q.2)
    (new : ∀ p ∈ T, ∀ i, Adj g e i → φ i ≠ p.2)
    (miss : ∀ p ∈ T, ∀ q ∈ T, ∀ i, i ≠ e →
      swap p (φ i) ∉ L i → swap q (φ i) ∉ L i → swap p (φ i) = swap q (φ i))
    (ht : t ∈ T) (hs : s ∈ T) (rt : Stop g L φ e t f) (rs : Stop g L φ e s f) :
    t = s := by
  have ft := rt.2.resolve_right (fun h => new t ht f h.1 h.2)
  have fs := rs.2.resolve_right (fun h => new s hs f h.1 h.2)
  have hx := miss t ht s hs f rt.1.info.1 ft fs
  have c1 := sep t ht s hs
  have c2 := sep s hs t ht
  have c3 := sep t ht t ht
  have c4 := sep s hs s hs
  have h1 := rt.1.info.2
  have h2 := rs.1.info.2
  unfold swap at hx
  apply Prod.ext <;> grind

omit [Fintype E] in
theorem oneMissing (H : Near g L φ e) (T : Finset Trial) (F : Finset E)
    (z : ∀ t ∈ T, t.1 ∈ L e)
    (sep : ∀ p ∈ T, ∀ q ∈ T, p.1 ≠ q.2)
    (new : ∀ p ∈ T, ∀ i, Adj g e i → φ i ≠ p.2)
    (miss : ∀ p ∈ T, ∀ q ∈ T, ∀ i, i ≠ e →
      swap p (φ i) ∉ L i → swap q (φ i) ∉ L i → swap p (φ i) = swap q (φ i))
    (cover : ∀ p ∈ T, ∀ i, Stop g L φ e p i → i ∈ F)
    (gap : F.card < T.card) : ∃ c, Proper g c ∧ ∀ i, c i ∈ L i := by
  by_contra hx
  have ex (p : Trial) (hp : p ∈ T) : ∃ i, Stop g L φ e p i := by
    by_contra h
    have clear : Clear g L φ e p := fun i hi => h ⟨i,hi⟩
    exact hx (clear.finish H (z p hp) (sep p hp p hp))
  have av : ∀ p, ∃ i, p ∈ T → Stop g L φ e p i := by
    intro p
    by_cases hp : p ∈ T
    · exact ⟨_,fun _ => (ex p hp).choose_spec⟩
    exact ⟨e,fun h => (hp h).elim⟩
  choose f hf using av
  apply gap.not_ge
  apply card_le_card_of_injOn f
  · exact fun p hp => cover p hp (f p) (hf p hp)
  · intro p hp q hq eq
    exact separated sep new miss hp hq (hf p hp) (eq.symm ▸ hf q hq)

#print axioms Clear.finish
#print axioms separated
#print axioms joint
#print axioms oneMissing
#print axioms capacity
end LECC.RootTrials
