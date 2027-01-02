import LECC_SIGNED_ORIENTATION

/-!
# A checkable condition on an ordinary row of a cubic multigraph

At each vertex either a non-row edge has a private colour, or the row edge
has a private colour at each of its ends. The two private colours on one
edge can be different. No assumption on a signed count is needed.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.PrivateRows
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ} {r : E → ℕ}

def Own (g : E → Sym2 V) (L : E → Finset ℕ) (v : V) (e : E) : Prop :=
  ∃ c ∈ L e, ∀ d, v ∈ g d → e ≠ d → c ∉ L d

def Both (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) : Prop :=
  ∀ v, v ∈ g e → Own g L v e

def RowCondition (g : E → Sym2 V) (L : E → Finset ℕ) (r : E → ℕ) : Prop :=
  ∀ v, (∃ e, v ∈ g e ∧ r e ≠ 2 ∧ Own g L v e) ∨
    (∃ e, v ∈ g e ∧ r e = 2 ∧ Both g L e)

theorem pickSlots (F : Frame g) (hr : Proper g r)
    (mid : ∀ v, r (F.s v).m = 2) (row : RowCondition g L r) :
    ∃ p, SuccessorRule F.next F.mate p ∧ ∀ v, Special L ((F.s v).rotate (p v)) := by
  have chooseAt (v : V) : ∃ a : Slot, Special L ((F.s v).rotate a) ∧
      (a = .M ↔ Both g L (F.s v).m) := by
    have h := F.around v
    have ho := (h.covers (F.s v).o).mpr (.inl rfl)
    have hm := (h.covers (F.s v).m).mpr (.inr (.inl rfl))
    have hi := (h.covers (F.s v).i).mpr (.inr (.inr rfl))
    by_cases he : Both g L (F.s v).m
    · obtain ⟨c,hc,hs⟩ := he v hm
      exact ⟨.M,⟨c,hc,hs _ hi h.mi,hs _ ho h.om.symm⟩,iff_of_true rfl he⟩
    rcases row v with ⟨e,hv,hne,c,hc,hs⟩ | ⟨e,hv,eq,hh⟩
    · rcases (h.covers e).mp hv with rfl|rfl|rfl
      · exact ⟨.O,⟨c,hc,hs _ hm h.om,hs _ hi h.oi⟩,iff_of_false (by decide) he⟩
      · exact (hne (mid v)).elim
      · exact ⟨.I,⟨c,hc,hs _ ho h.oi.symm,hs _ hm h.mi.symm⟩,iff_of_false (by decide) he⟩
    have em : e = (F.s v).m := by
      by_contra ne
      exact hr e _ ⟨ne,v,hv,hm⟩ (eq.trans (mid v).symm)
    exact (he (em ▸ hh)).elim
  choose p hp using chooseAt
  refine ⟨p,?_,fun v => (hp v).1⟩
  intro v _ hw
  rw [(hp _).2,← F.mid]
  exact (hp _).2.mp hw

variable [Fintype V] [Fintype E]

/-- An ordinary witness and a local test on the original lists suffice. -/
theorem privateRow (nl : ∀ e, ¬ (g e).IsDiag)
    (proper : Proper g r) (bound : ∀ e, r e < 3) (full : Full g r)
    (size : ∀ e, (L e).card = 3) (row : RowCondition g L r) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨F,hF⟩ := frameExists nl proper bound full
  obtain ⟨p,rule,fresh⟩ := pickSlots F proper hF row
  exact colourFrame F nl L size p rule fresh

/-- A perfect matching of edges with a private option at each end suffices.
We only need it to be a cover, not a row of any ordinary decomposition. -/
theorem privateCover (nl : ∀ e, ¬ (g e).IsDiag)
    (proper : Proper g r) (bound : ∀ e, r e < 3) (full : Full g r)
    (size : ∀ e, (L e).card = 3) (cover : ∀ v, ∃ e, v ∈ g e ∧ Both g L e) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  apply privateRow nl proper bound full size
  intro v
  obtain ⟨e,hv,he⟩ := cover v
  by_cases h : r e = 2
  · exact Or.inr ⟨e,hv,h,he⟩
  exact Or.inl ⟨e,hv,h,he v hv⟩

#print axioms privateRow
#print axioms privateCover

end
end LECC.PrivateRows
