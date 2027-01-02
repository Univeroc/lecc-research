import LECC_HOLE_JOINSIGNAL

/-! # The strict reduction for a three-edge boundary -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

open LECC.General
variable {V E U W D : Type} [Fintype E] [Fintype D]
  {l : E → U} {r : E → V} {g : D → Sym2 W} {P : U → Finset ℕ} {u : U}
  {a : ℕ}

abbrev Tip (l : E → U) := ↥(tips l univ)
abbrev Outside (D : Type) (l : E → U) := D ⊕ Tip l

def original (g : D → Sym2 W) (o : Tip l → W) (r : E → V) :=
  LECC.Ports.join g o (bip l r) (boundary (fun i : Tip l => i.val))

def smallerGraph (g : D → Sym2 W) (o : Tip l → W) :=
  LECC.Ports.join g o (Tree.net (Tip l)) (Tree.spoke (Tip l))

def originalLists (L : Outside D l → Finset ℕ) (P : U → Finset ℕ) :=
  Sum.elim L (fun e : E => P (l e))

def smallerLists (L : Outside D l → Finset ℕ) (P : U → Finset ℕ) (u : U) :=
  Sum.elim L (Tree.list (fun i : Tip l => P i.val) (P u))

variable {o : Tip l → W} {L : Outside D l → Finset ℕ}
  {s : Outside D l ⊕ E → ℕ} {d : Outside D l ⊕ Tree.Edge (Tip l) → ℕ}

omit [Fintype D] in
theorem transfer (z : Shape l r univ) (ok : Proper (original g o r) s)
    (bd : ∀ e, s e < 3) :
    ∃ d, Proper (smallerGraph g o) d ∧ (∀ e, d e < 3) ∧ ∀ i, d (.inl i) = s (.inl i) := by
  obtain ⟨safe,inner⟩ := cut ok
  let x (i : Tip l) := s (.inl (.inr i))
  have inj : Function.Injective x := rows z inner (fun i => i.property) Subtype.val_injective
    (fun _ => bd _) (fun _ => bd _)
  have fits := Tree.ordinary inj (fun i => bd _)
  refine ⟨Sum.elim (fun e => s (.inl e)) (Tree.ordinal x), LECC.Ports.properJoin safe fits,
    ?_,fun _ => rfl⟩
  rintro (i|e)
  · exact bd _
  exact Tree.bound _ _

omit [Fintype D] in
theorem back (z : Shape l r univ) (h : Universal l r univ u)
    (hu : u ∈ univ.image l) (three : ∀ v ∈ univ.image l, a ∈ P v ∧ (P v).card = 3)
    (ok : Proper (smallerGraph g o) d) (listed : ∀ e, d e ∈ smallerLists L P u e) :
    ∃ c, Proper (original g o r) c ∧ (∀ e, c e ∈ originalLists L P e) ∧
      ∀ i, c (.inl i) = d (.inl i) := by
  obtain ⟨safe,inner⟩ := cut ok
  obtain ⟨c,fit,allow⟩ := Tree.lift z h hu three inner (fun e => listed (.inr e))
  refine ⟨Sum.elim (fun e => d (.inl e)) c,LECC.Ports.properJoin safe fit,?_,fun _ => rfl⟩
  rintro (e|e)
  · exact listed (.inl e)
  exact allow e

theorem edges (z : Shape l r univ) (large : 3 < (univ.image r).card) (D : Type) [Fintype D] :
    Fintype.card (Outside D l ⊕ Tree.Edge (Tip l)) < Fintype.card (Outside D l ⊕ E) := by
  have ct : Fintype.card (Tip l) = 3 := (Fintype.card_coe _).trans z.three
  have n := z.sizes.1
  rw [card_univ] at n
  simp only [Fintype.card_sum,Tree.size ct,n]
  omega

theorem strict (z : Shape l r univ) (large : 3 < (univ.image r).card)
    (small : LECC.Ports.Smaller 3 (Fintype.card (Outside D l ⊕ E)))
    (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper (original g o r) s) (bd : ∀ e, s e < 3)
    (big : ∀ i, 3 ≤ (L i).card)
    (three : ∀ v ∈ univ.image l, a ∈ P v ∧ (P v).card = 3) :
    ∃ c, Proper (original g o r) c ∧ ∀ e, c e ∈ originalLists L P e := by
  obtain ⟨u,hu,h⟩ := z.universal
  obtain ⟨d,pd,bd',_⟩ := transfer z ok bd
  have no : ∀ e, ¬(smallerGraph g o e).IsDiag :=
    joinFree nl (bipFree _ _) o (Tree.spoke _)
  have sz : ∀ e, 3 ≤ (smallerLists L P u e).card := by
    rintro (e|⟨i,k⟩)
    · exact big e
    change 3 ≤ (if k = 0 then P u else P i.val).card
    split
    · exact (three _ hu).2.ge
    exact (three _ (tipMem.mp i.property).1).2.ge
  obtain ⟨c,hc,hL⟩ := small _ _ (edges z large D) _ no d pd bd' _ sz
  obtain ⟨s,hs,good,_⟩ := back z h hu three hc hL
  exact ⟨s,hs,good⟩

#print axioms transfer
#print axioms back
#print axioms edges
#print axioms strict

end
end LECC.Splice

