import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace LECC.EvenPath
open Finset

variable {C : Type} [DecidableEq C]

/-- Include both end inequalities. For the empty tail the last chosen
    colour must differ from the right request. -/
def Fits : List (Finset C) → C → C → Prop
  | [], a, b => a ≠ b
  | B :: l, a, b => ∃ z ∈ B, z ≠ a ∧ Fits l z b

/-- The two single-end witnesses may have different colours throughout. -/
def Block (l : List (Finset C)) (a b : C) : Prop :=
  (∃ d, Fits l a d) ∧ (∃ c, Fits l c b) ∧ ¬Fits l a b

inductive Word : List (Finset C) → C → C → Prop
  | empty (a : C) : Word [] a a
  | step {l : List (Finset C)} {a b z : C} (ne : a ≠ z) (t : Word l z b) :
      Word ({a,z} :: l) a b

omit [DecidableEq C] in
theorem replaceFirst {l : List (Finset C)} {c b u w : C}
    (h : Fits l c b) (diff : u ≠ w) : Fits l u b ∨ Fits l w b := by
  cases l with
  | nil =>
    by_cases ub : u = b
    · right; exact show w ≠ b from ub ▸ diff.symm
    · exact Or.inl ub
  | cons B l =>
    obtain ⟨z,hz,_,f⟩ := h
    by_cases eq : z = u
    · exact Or.inr ⟨z,hz,eq.symm ▸ diff,f⟩
    · exact Or.inl ⟨z,hz,eq,f⟩

theorem forced {l : List (Finset C)} {a b : C} (bad : Block l a b) : Word l a b := by
  induction l generalizing a with
  | nil =>
    have eq : a = b := Classical.byContradiction bad.2.2
    subst b; exact Word.empty _
  | cons B l ih =>
    obtain ⟨⟨d,hu⟩,⟨c,hv⟩,no⟩ := bad
    obtain ⟨u,mu,ne,tailL⟩ := hu
    obtain ⟨v,mv,_,tailR⟩ := hv
    have va : v = a := Classical.byContradiction (fun n => no ⟨v,mv,n,tailR⟩)
    subst v
    have nu : ¬ Fits l u b := fun h => no ⟨u,mu,ne,h⟩
    have eq : B = {a,u} := by
      ext w
      simp only [mem_insert,mem_singleton]
      constructor
      · intro mw
        by_cases wa : w = a
        · exact Or.inl wa
        · right
          by_contra wu
          exact no ⟨w,mw,wa,(replaceFirst tailR wu).resolve_right nu⟩
      · rintro (rfl|rfl)
        · exact mv
        · exact mu
    subst B
    exact Word.step ne.symm (ih ⟨⟨d,tailL⟩,⟨a,tailR⟩,nu⟩)

theorem obstructs {l : List (Finset C)} {a b : C} (h : Word l a b) : ¬Fits l a b := by
  induction h with
  | empty a => exact fun ne => ne rfl
  | @step l a b z _ _ ih =>
    rintro ⟨w,hw,ne,h⟩
    have wz : w = z := mem_singleton.mp ((mem_insert.mp hw).resolve_left ne)
    exact ih (wz ▸ h)

theorem deterministic {l : List (Finset C)} {a b d : C}
    (h : Word l a b) (q : Word l a d) : b = d := by
  induction l generalizing a with
  | nil => cases h; cases q; rfl
  | cons B l ih =>
    cases h with
    | @step _ _ _ z _ hz =>
      generalize hB : ({a,z} : Finset C) = B at q
      cases q with
      | @step _ _ _ u ne hu =>
        have uz : u ∈ ({a,z} : Finset C) := by rw [hB]; simp
        have eq := mem_singleton.mp ((mem_insert.mp uz).resolve_left ne.symm)
        subst u; exact ih hz hu

theorem alternating {l : List (Finset C)} {a b c d : C}
    (h : Word l a b) (q : Word l c d) (ne : a ≠ c) :
    (∀ B ∈ l, B = ({a,c} : Finset C)) ∧
    (l.length % 2 = 0 → b = a ∧ d = c) ∧
    (l.length % 2 = 1 → b = c ∧ d = a) := by
  induction l generalizing a c with
  | nil =>
    cases h; cases q
    simp
  | cons B l ih =>
    cases h with
    | @step _ _ _ z _ hz =>
      generalize hB : ({a,z} : Finset C) = B at q
      cases q with
      | @step _ _ _ u _ hu =>
        have az : c ∈ ({a,z} : Finset C) := by rw [hB]; simp
        have cu : a ∈ ({c,u} : Finset C) := by rw [← hB]; simp
        have cz := mem_singleton.mp ((mem_insert.mp az).resolve_left ne.symm)
        have au := mem_singleton.mp ((mem_insert.mp cu).resolve_left ne)
        subst z; subst u
        obtain ⟨constant,ev,od⟩ := ih hz hu ne.symm
        refine ⟨?_,?_,?_⟩
        · intro U mem
          rcases List.mem_cons.mp mem with eq|tail
          · exact eq.trans hB.symm
          · rw [constant U tail,← hB]
        · simp only [List.length_cons]; intro even
          exact od (by omega)
        · simp only [List.length_cons]; intro odd
          exact ev (by omega)

/-- Two different ordered pairs, each with its own single-end
    witnesses. If both are blocked on an even path, both are diagonal. -/
theorem evenBlocked {l : List (Finset C)} {a b c d : C}
    (even : l.length % 2 = 0) (h : Block l a b) (q : Block l c d)
    (diff : (a,b) ≠ (c,d)) : b = a ∧ d = c := by
  by_cases ne : a = c
  · subst c
    have eq := deterministic (forced h) (forced q)
    exact (diff (by rw [eq])).elim
  · exact (alternating (forced h) (forced q) ne).2.1 even

theorem oneWorks {l : List (Finset C)} {a b c d : C}
    (even : l.length % 2 = 0) (diff : (a,b) ≠ (c,d)) (off : a ≠ b)
    (ha : ∃ x, Fits l a x) (hb : ∃ x, Fits l x b)
    (hc : ∃ x, Fits l c x) (hd : ∃ x, Fits l x d) :
    Fits l a b ∨ Fits l c d := by
  by_contra h
  push_neg at h
  exact off (evenBlocked even ⟨ha,hb,h.1⟩ ⟨hc,hd,h.2⟩ diff).1.symm

end LECC.EvenPath

#print axioms LECC.EvenPath.forced
#print axioms LECC.EvenPath.obstructs
#print axioms LECC.EvenPath.alternating
#print axioms LECC.EvenPath.evenBlocked
#print axioms LECC.EvenPath.oneWorks
