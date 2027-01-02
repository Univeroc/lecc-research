import LECC_HOLE_MINIMAL

/-!
# Simultaneous inequalities at all exceptional edges of one permitted row

Only the set of positions carrying a, not the other colours, occurs in
the final test. One matching has to work for all demands and all subsets
of their lists. Internal and external edges have different capacities.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {e f z : E} {X : Finset ℕ} {T A : Finset E} {r : ℕ}

def actual (c : E → ℕ) (a : ℕ) := univ.filter fun j => c j = a

def uses (L : E → Finset ℕ) (X : Finset ℕ) (i : E) : Prop :=
  ∃ x ∈ X, x ∈ L i

def refuse (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (a : ℕ) (X : Finset ℕ) :=
  (nbr g univ e).filter fun i => a ∉ L i ∧ uses L X i

def links (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (a : ℕ)
    (X : Finset ℕ) (j : E) :=
  (shared g e j).filter fun i => a ∈ L i ∧ uses L X i

def room (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ) (j : E) :=
  (nbr g univ j).card - ((L j).erase a).card

def quota (g : E → Sym2 V) (L : E → Finset ℕ) (e : E)
    (a : ℕ) (X : Finset ℕ) (j : E) :=
  min (links g L e a X j).card (room g L a j)

def need (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (e : E)
    (a : ℕ) (X : Finset ℕ) (j : E) :=
  (charges g L c e a j).filter fun b => b ∈ X ∧ Eligible g L c e a b

structure Profile (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ)
    (S T A : Finset E) : Prop where
  non : T.Nonempty
  sub : T ⊆ S
  active : T ⊆ A
  legal : ∀ i ∈ A, i ∈ T ↔ a ∉ L i
  matching : ∀ i ∈ A, ∀ j ∈ A, ¬Adj g i j
  test : ∀ e ∈ T, ∀ X ⊆ L e, X.card ≤ (refuse g L e a X).card +
    ∑ j ∈ A.erase e, quota g L e a X j

theorem roomBound : (charges g L c e a j).card ≤ room g L a j := by
  by_cases h : (charges g L c e a j).Nonempty
  · have keep := (card_le_card (remaining h)).trans card_image_le
    have inside : paid g L c e a j ⊆ nbr g univ j := filter_subset ..
    have cnt := card_sdiff_add_card_eq_card inside
    have bound : (charges g L c e a j).card ≤ (paid g L c e a j).card := payBound
    unfold room
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

structure Guarded (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ)
    (T : Finset E) (c : E → ℕ) : Prop where
  ok : Proper g c
  mark : ∀ i ∈ T, c i = a ∧ a ∉ L i
  fit : ∀ i, i ∉ T → c i ∈ L i
  held : ∀ {e b}, e ∈ T → b ∈ L e → Eligible g L c e a b → ∃ j, Held g L c e a b j

omit [Fintype E] in
theorem Guarded.mate (H : Guarded g L a T c) (he : e ∈ T) (ei : Adj g e i) :
    c i ∈ L i := by
  apply H.fit
  intro hi
  exact H.ok e i ei ((H.mark e he).1.trans (H.mark i hi).1.symm)

theorem Guarded.cost (H : Guarded g L a T c) (he : e ∈ T) :
    (need g L c e a X j).card ≤ quota g L e a X j := by
  refine le_min ?_ ((card_le_card (filter_subset _ _)).trans roomBound)
  suffices h : need g L c e a X j ⊆ (links g L e a X j).image c from
    (card_le_card h).trans card_image_le
  intro b hb
  obtain ⟨t,bx,el⟩ := mem_filter.mp hb
  obtain ⟨i,⟨ei,ci⟩,ij,_⟩ := (mem_filter.mp t).2.1.2
  have bi : b ∈ L i := ci ▸ H.mate he ei
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_inter.mpr
    ⟨nbrMem.mpr ⟨mem_univ _,ei⟩,nbrMem.mpr ⟨mem_univ _,flip ij⟩⟩,
    el _ ei ci,b,bx,bi⟩,ci⟩

theorem Guarded.cover (H : Guarded g L a T c) (he : e ∈ T) (hx : X ⊆ L e) :
    X ⊆ (refuse g L e a X).image c ∪ ((actual c a).erase e).biUnion (need g L c e a X) := by
  intro b bx
  have be := hx bx
  by_cases el : Eligible g L c e a b
  · obtain ⟨j,t⟩ := H.held he be el
    have out := t.1.2.choose_spec.2.2
    have ja : j ∈ actual c a := mem_filter.mpr ⟨mem_univ _,t.1.1⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨out,ja⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨be,t⟩,bx,el⟩⟩)
  unfold Eligible at el
  push Not at el
  obtain ⟨i,ei,ci,ai⟩ := el
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
    ⟨nbrMem.mpr ⟨mem_univ _,ei⟩,ai,b,bx,ci ▸ H.mate he ei⟩,ci⟩)

theorem Guarded.profile (H : Guarded g L a T c) (non : T.Nonempty) (sub : T ⊆ S) :
    Profile g L a S T (actual c a) := by
  refine ⟨non,sub,fun i hi => mem_filter.mpr ⟨mem_univ _,(H.mark i hi).1⟩,?_,?_,?_⟩
  · intro i hi
    refine ⟨fun h => (H.mark i h).2,?_⟩
    intro miss
    by_contra ni
    have ci := (mem_filter.mp hi).2
    exact miss (ci ▸ H.fit i ni)
  · intro i hi j hj adj
    exact H.ok i j adj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  intro e he X hx
  refine (card_le_card (H.cover he hx)).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add card_image_le (card_biUnion_le.trans
    (sum_le_sum fun j _ => H.cost he))

theorem Minimal.profile (H : Minimal g L a T c) (non : T.Nonempty) (sub : T ⊆ S) :
    Profile g L a S T (actual c a) := by
  have h : Guarded g L a T c := ⟨H.ok,H.mark,H.fit,fun he be el => H.held he be el⟩
  exact h.profile non sub

theorem profileOrLift (sol : Sol g (extra L a S)) :
    Sol g L ∨ ∃ T A, Profile g L a S T A := by
  by_cases good : Sol g L
  · exact .inl good
  obtain ⟨T,sub,non,c,H⟩ := leastExtra sol good
  exact .inr ⟨T,_,H.profile non sub⟩

theorem rowTest (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) (fail : ¬∃ T A, Profile g L a (rowSet s r) T A) :
    Sol g L :=
  (profileOrLift (rowExtra low nl ok bd sz hr a)).resolve_right fail

theorem cubicTest (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < 3) (sz : ∀ i, (L i).card = 3)
    (hr : r < 3) (a : ℕ) (fail : ¬∃ T A, Profile g L a (rowSet s r) T A) :
    Sol g L :=
  rowTest (LECC.PaletteBlocks.smallDegree _ (by decide)) nl ok bd sz hr a fail

theorem Tight.patchProfile (D : Tight g L s B k) (p : Patch g L a b S)
    (force : Touch g L a b S ∨ (a < b ∧ S.Nonempty)) :
    ∃ T A, Profile g L a S T A :=
  (profileOrLift (patchExtra (D.solvePatch p force))).resolve_left D.bad

#print axioms roomBound
#print axioms Minimal.profile
#print axioms profileOrLift
#print axioms rowTest
#print axioms cubicTest
#print axioms Tight.patchProfile

end
end LECC.Hole.Junction
