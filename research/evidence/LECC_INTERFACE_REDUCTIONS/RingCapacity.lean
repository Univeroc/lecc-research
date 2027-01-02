import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
A capacity bound for connected colour supports along a ring of regions.
Number the regions 0,...,n. Gap 0 joins n to 0. The only graph assumption
used below is the interval cut condition: a connected support meeting both
sides of an interval traverses at least one of its two bounding gaps.
The extraction of these predicates from a multigraph is in the manuscript.
-/
namespace LECC.Ring
open Finset
variable {C I : Type}

/-- A read-back lemma for simultaneous maps of colour slots. -/
theorem liftSlots {E D Z : Type} (adj : E → E → Prop) (old : E → D → C)
    (new : E → D → Z)
    (respects : ∀ e f, adj e f → ∀ i j, old e i = old f j → new e i = new f j)
    (val : E → Z) (legal : ∀ e, ∃ i, new e i = val e)
    (proper : ∀ e f, adj e f → val e ≠ val f) :
    ∃ pick : E → D, (∀ e, new e (pick e) = val e) ∧
      ∀ e f, adj e f → old e (pick e) ≠ old f (pick f) := by
  choose pick hp using legal
  refine ⟨pick,hp,?_⟩
  intro e f h eq
  exact proper e f h ((hp e).symm.trans ((respects e f h _ _ eq).trans (hp f)))

/-- Index I can contain many independent pairs at one gap. Colours on the
same side at the same gap must then be distinct. -/
theorem capacity [Fintype I] (n : ℕ) (seen crossGap : C → ℕ → Prop)
    (cut : ∀ c a b u v, b ≤ n → a ≤ u → u < b → (v < a ∨ b ≤ v) →
      seen c u → seen c v → crossGap c a ∨ crossGap c b)
    (port : Finset C) (hport : ∀ c, crossGap c 0 → c ∈ port)
    (g : I → ℕ) (p q : I → C) (z : I → ℕ)
    (hg : ∀ i, 0 < g i ∧ g i ≤ n)
    (left : ∀ i, seen (p i) (g i - 1)) (right : ∀ i, seen (q i) (g i))
    (missL : ∀ i, ¬ crossGap (p i) (g i)) (missR : ∀ i, ¬ crossGap (q i) (g i))
    (meet : ∀ i, seen (p i) (z i) ∧ seen (q i) (z i))
    (sepL : ∀ i j, g i = g j → p i = p j → i = j)
    (sepR : ∀ i j, g i = g j → q i = q j → i = j) :
    Fintype.card I ≤ 2 * port.card := by
  classical
  have hl (i : I) (h : g i ≤ z i) (t : ℕ) (ht : t < g i) : crossGap (p i) t :=
    (cut (p i) t (g i) (g i - 1) (z i) (hg i).2 (by omega) (by omega)
      (Or.inr h) (left i) (meet i).1).resolve_right (missL i)
  have hr (i : I) (h : ¬ g i ≤ z i) (t : ℕ) (ht : g i < t) (bound : t ≤ n) : crossGap (q i) t :=
    (cut (q i) (g i) t (g i) (z i) bound le_rfl ht
      (Or.inl (by omega)) (right i) (meet i).2).resolve_left (missR i)
  have hr0 (i : I) (h : ¬ g i ≤ z i) : crossGap (q i) 0 :=
    (cut (q i) 0 (g i) (z i) (g i) (hg i).2 (Nat.zero_le _) (by omega)
      (Or.inr le_rfl) (meet i).2 (right i)).resolve_right (missR i)
  let f : I → Bool × ↥port := fun i =>
    if h : g i ≤ z i then (true, ⟨p i, hport _ (hl i h 0 (hg i).1)⟩)
    else (false, ⟨q i, hport _ (hr0 i h)⟩)
  have inj : Function.Injective f := by
    intro i j h
    by_cases a : g i ≤ z i <;> by_cases b : g j ≤ z j <;> simp [f, a, b] at h
    · rcases lt_trichotomy (g i) (g j) with l|e|l
      · exact False.elim (missL i (h.symm ▸ hl j b _ l))
      · exact sepL i j e h
      · exact False.elim (missL j (h ▸ hl i a _ l))
    · rcases lt_trichotomy (g i) (g j) with l|e|l
      · exact False.elim (missR j (h ▸ hr i a _ l (hg j).2))
      · exact sepR i j e h
      · exact False.elim (missR i (h.symm ▸ hr j b _ l (hg i).2))
  simpa using Fintype.card_le_of_injective f inj

#print axioms LECC.Ring.capacity
#print axioms LECC.Ring.liftSlots
end LECC.Ring
