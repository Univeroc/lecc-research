import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card

/- Finite part of LECC_ALL_ROOT_ASSIGNMENTS.md.
   E indexes actual edges and I indexes root arms. Each arm sees a
   clique of edge variables. This file does not invoke general LECC. -/

namespace LECC.AllRoots
open Finset
open scoped Classical

variable {I E C : Type} [DecidableEq C]

structure Frame (I E C : Type) where
  A : I → Finset C
  L : E → Finset C
  adj : E → E → Prop
  sym : ∀ {e f}, adj e f → adj f e
  sees : I → E → Prop
  clique : ∀ {i e f}, sees i e → sees i f → e ≠ f → adj e f

variable (G : Frame I E C)

def Valid (x : E → C) : Prop :=
  (∀ e, x e ∈ G.L e) ∧ ∀ ⦃e f⦄, G.adj e f → x e ≠ x f

def Free (x : E → C) (i : I) (c : C) : Prop :=
  c ∈ G.A i ∧ ∀ e, G.sees i e → x e ≠ c

def Supplies (x y : E → C) (r : I → C) : Prop :=
  Function.Injective r ∧ ∀ i, Free G x i (r i) ∨ Free G y i (r i)

def Together (x y : E → C) : Prop :=
  Valid G x ∧ Valid G y ∧ ∃ r, Supplies G x y r

omit [DecidableEq C] in
theorem flip {x y : E → C} (h : Together G x y) : Together G y x := by
  obtain ⟨hx,hy,r,inj,h⟩ := h
  exact ⟨hy,hx,r,inj,fun i => (h i).symm⟩

/-- Only one designated arm is missing, one additional colour need be supplied. -/
theorem initial [Fintype I] (i : I) (x : E → C) (r : I → C)
    (hx : Valid G x) (inj : Set.InjOn r {j | j ≠ i})
    (old : ∀ j, j ≠ i → Free G x j (r j))
    (room : Fintype.card I ≤ (G.A i).card)
    (solo : ∀ c ∈ G.A i, ∃ y, Valid G y ∧ Free G y i c) :
    ∃ y, Together G x y := by
  classical
  have hc : ((univ.erase i).image r).card < (G.A i).card :=
    card_image_le.trans_lt ((card_lt_univ_of_not_mem (not_mem_erase i univ)).trans_le room)
  have hf : ∃ c ∈ G.A i, c ∉ (univ.erase i).image r := by
    by_contra h
    push_neg at h
    exact (not_le.mpr hc) (card_le_card h)
  obtain ⟨c,ha,hc⟩ := hf
  obtain ⟨y,hy,hyc⟩ := solo c ha
  have neq (j : I) (hj : j ≠ i) : r j ≠ c :=
    fun he => hc (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ j⟩,he⟩)
  refine ⟨y,hx,hy,Function.update r i c,?_,?_⟩
  · intro j l h
    by_cases hj : j = i
    · subst j
      by_cases hl : l = i
      · exact hl.symm
      · simp [hl] at h
        exact (neq l hl h.symm).elim
    by_cases hl : l = i
    · subst l
      simp [hj] at h
      exact (neq j hj h).elim
    · simp [hl,hj] at h
      exact inj hj hl h
  · intro j
    by_cases hj : j = i
    · subst j
      simpa using Or.inr (a := Free G x i c) hyc
    · left
      simpa [hj] using old j hj

variable [Fintype E]

def delta (x y : E → C) : Finset E :=
  univ.filter (fun e => x e ≠ y e)

@[simp] theorem mem_delta {x y : E → C} {e : E} :
    e ∈ delta x y ↔ x e ≠ y e := by simp [delta]

def Least (x y : E → C) : Prop :=
  Together G x y ∧ ∀ z w, Together G z w → (delta x y).card ≤ (delta z w).card

theorem shortestFlip {x y : E → C} (h : Least G x y) : Least G y x := by
  have eq : delta y x = delta x y := by ext e; simp [ne_comm]
  exact ⟨flip G h.1, fun z w hw => eq.symm ▸ h.2 z w hw⟩

/-- The common exterior may be entirely different from x and y. -/
theorem pin {x y z w : E → C} (least : Least G x y)
    (inside : ∀ e, x e = y e → z e = w e)
    (e : E) (diff : x e ≠ y e) (agree : z e = w e) :
    ¬ Together G z w := by
  intro joint
  have sub : delta z w ⊆ delta x y :=
    fun f hf => mem_delta.mpr (fun h => mem_delta.mp hf (inside f h))
  have strict : delta z w ⊂ delta x y :=
    (ssubset_iff_of_subset sub).mpr
      ⟨e,mem_delta.mpr diff,fun h => mem_delta.mp h agree⟩
  exact (not_lt.mpr (least.2 z w joint)) (card_lt_card strict)

def Closed (x y : E → C) (X : Finset E) : Prop :=
  X ⊆ delta x y ∧
    ∀ ⦃e f⦄, e ∈ X → f ∈ delta x y → G.adj e f → y e = x f → f ∈ X

variable [DecidableEq E]

def mix (x y : E → C) (X : Finset E) (e : E) : C :=
  if e ∈ X then y e else x e

theorem mix_iff {x y : E → C} {X : Finset E}
    (hx : Valid G x) (hy : Valid G y) (sub : X ⊆ delta x y) :
    Valid G (mix x y X) ↔ Closed G x y X := by
  constructor
  · intro h
    refine ⟨sub,?_⟩
    intro e f he _ adj eq
    by_contra hf
    exact h.2 adj (by simp [mix,he,hf,eq])
  intro closed
  have cross (e f : E) (he : e ∈ X) (hf : f ∉ X) (adj : G.adj e f) : y e ≠ x f := by
    intro eq
    have nd : x f ≠ y f := fun ef => hy.2 adj (eq.trans ef)
    exact hf (closed.2 he (mem_delta.mpr nd) adj eq)
  constructor
  · intro e
    unfold mix
    split
    · exact hy.1 e
    · exact hx.1 e
  · intro e f adj
    by_cases he : e ∈ X <;> by_cases hf : f ∈ X
    · simpa [mix,he,hf] using hy.2 adj
    · simpa [mix,he,hf] using cross e f he hf adj
    · simpa [mix,he,hf] using (cross f e hf he (G.sym adj)).symm
    · simpa [mix,he,hf] using hx.2 adj

/-- One request must be lost for *each* full representative system. -/
def Hit (x y : E → C) (X : Finset E) (r : I → C) (i : I) : Prop :=
  Free G x i (r i) ∧ ¬Free G y i (r i) ∧
    ∃ e ∈ X, G.sees i e ∧ y e = r i

theorem closedHit {x y : E → C} {X : Finset E} {r : I → C}
    (least : Least G x y) (closed : Closed G x y X) (hn : X.Nonempty)
    (hr : Supplies G x y r) : ∃ i, Hit G x y X r i := by
  obtain ⟨e,he⟩ := hn
  have inside (f : E) (hf : x f = y f) : mix x y X f = y f := by simp [mix,hf]
  have no := pin G least inside e (mem_delta.mp (closed.1 he)) (by simp [mix,he])
  by_contra h
  apply no
  refine ⟨(mix_iff G least.1.1 least.1.2.1 closed.1).mpr closed,least.1.2.1,r,hr.1,?_⟩
  intro i
  by_cases right : Free G y i (r i)
  · exact Or.inr right
  have left := (hr.2 i).resolve_right right
  refine Or.inl ⟨left.1,?_⟩
  intro f hf
  by_cases mem : f ∈ X
  · intro eq
    exact h ⟨i,left,right,f,mem,hf,by simpa [mix,mem] using eq⟩
  · simpa [mix,mem] using left.2 f hf

omit [DecidableEq E] [Fintype E] [DecidableEq C] in
theorem hitUnique {x y : E → C} {X Y : Finset E} {r : I → C} {i : I}
    (hy : Valid G y) (hx : Hit G x y X r i) (hz : Hit G x y Y r i) :
    ∃ e ∈ X, e ∈ Y := by
  obtain ⟨e,he,see,eq⟩ := hx.2.2
  obtain ⟨f,hf,sf,ef⟩ := hz.2.2
  have same : e = f := by
    by_contra neq
    exact hy.2 (G.clique see sf neq) (eq.trans ef.symm)
  exact ⟨e,he,same.symm ▸ hf⟩

/-- Two arbitrary disjoint families of nonempty closed sets, one in each
    direction. Taking the sinks and sources gives the claimed bound. -/
theorem endBound [Fintype I] {S T : Type} [Fintype S] [Fintype T]
    {x y : E → C} (least : Least G x y) (Z : S → Finset E) (P : T → Finset E)
    (hz : ∀ s, Closed G x y (Z s) ∧ (Z s).Nonempty)
    (hp : ∀ t, Closed G y x (P t) ∧ (P t).Nonempty)
    (uz : ∀ s s' e, e ∈ Z s → e ∈ Z s' → s = s')
    (up : ∀ t t' e, e ∈ P t → e ∈ P t' → t = t') :
    Fintype.card S + Fintype.card T ≤ Fintype.card I := by
  obtain ⟨r,hr⟩ := least.1.2.2
  have rev : Supplies G y x r := ⟨hr.1, fun i => (hr.2 i).symm⟩
  choose u hu using fun s => closedHit G least (hz s).1 (hz s).2 hr
  choose v hv using fun t => closedHit G (shortestFlip G least) (hp t).1 (hp t).2 rev
  rw [← Fintype.card_sum]
  apply Fintype.card_le_of_injective (Sum.elim u v)
  have neq (s : S) (t : T) (eq : u s = v t) : False :=
    (hu s).2.1 (eq.symm ▸ (hv t).1 : Free G y (u s) (r (u s)))
  intro a b eq
  cases a with
  | inl s =>
    cases b with
    | inl s' =>
      change u s = u s' at eq
      have hu' := hu s'
      rw [← eq] at hu'
      obtain ⟨e,he,he'⟩ := hitUnique G least.1.2.1 (hu s) hu'
      exact congrArg Sum.inl (uz _ _ e he he')
    | inr t => exact (neq s t eq).elim
  | inr t =>
    cases b with
    | inl s => exact (neq s t eq.symm).elim
    | inr t' =>
      change v t = v t' at eq
      have hv' := hv t'
      rw [← eq] at hv'
      obtain ⟨e,he,he'⟩ := hitUnique G least.1.1 (hv t) hv'
      exact congrArg Sum.inr (up _ _ e he he')

/-- No request absent from both old menus can be supplied by a mixture
    that participates in a full pair of mixtures of a shortest pair. -/
theorem noNew {x y : E → C} {X Y : Finset E} (least : Least G x y)
    (joint : Together G (mix x y X) (mix x y Y)) (i : I) (c : C)
    (free : Free G (mix x y X) i c) : Free G x i c ∨ Free G y i c := by
  have inside (e : E) (h : x e = y e) : mix x y X e = mix x y Y e := by
    simp [mix,h]
  have apart (e : E) (he : G.sees i e) (occ : x e = c ∨ y e = c) :
      mix x y Y e = c := by
    have n := free.2 e he
    have d : x e ≠ y e := by
      intro eq
      apply n
      rcases occ with l|r
      · simp [mix,eq,← l]
      · simp [mix,eq,r]
    have ne : mix x y X e ≠ mix x y Y e := fun eq =>
      pin G least inside e d eq joint
    by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;>
      simp [mix,hx,hy] at ne n ⊢
    · exact occ.resolve_right n
    · exact occ.resolve_left n
  by_contra h
  have f1 : ¬ ∀ e, G.sees i e → x e ≠ c := fun t => h (Or.inl ⟨free.1,t⟩)
  have f2 : ¬ ∀ e, G.sees i e → y e ≠ c := fun t => h (Or.inr ⟨free.1,t⟩)
  push_neg at f1 f2
  obtain ⟨e,se,eqe⟩ := f1
  obtain ⟨f,sf,eqf⟩ := f2
  have neq : e ≠ f := by
    rintro rfl
    exact free.2 e se (by simp [mix,eqe,eqf])
  exact joint.2.1.2 (G.clique se sf neq)
    ((apart e se (Or.inl eqe)).trans (apart f sf (Or.inr eqf)).symm)

/-- All colours used by completions sharing the same exterior and one
    additional pinned edge. A different completion is allowed per request. -/
def Can (outside : E → Prop) (u : E → C) (e : E) (t : C) (i : I) (c : C) : Prop :=
  ∃ z, Valid G z ∧ (∀ f, outside f → z f = u f) ∧ z e = t ∧ Free G z i c

omit [DecidableEq E] in
theorem twoArmPin {x y : E → C} (least : Least G x y)
    (i j : I) (neq : i ≠ j) (two : ∀ l, l = i ∨ l = j)
    (u : E → C) (e : E) (diff : x e ≠ y e) (t a b : C)
    (left : Can G (fun f => x f = y f) u e t i a)
    (right : Can G (fun f => x f = y f) u e t j b) : a = b := by
  classical
  by_contra ne
  obtain ⟨z,hz,oz,ze,za⟩ := left
  obtain ⟨w,hw,ow,we,wb⟩ := right
  have outside (f : E) (h : x f = y f) : z f = w f := (oz f h).trans (ow f h).symm
  apply pin G least outside e diff (ze.trans we.symm)
  refine ⟨hz,hw,fun l => if l = i then a else b,?_,?_⟩
  · intro l m eq
    rcases two l with rfl|rfl <;> rcases two m with rfl|rfl <;>
      simp_all only [ite_true, if_neg (Ne.symm neq), ne, Ne.symm ne, not_true_eq_false]
  · intro l
    rcases two l with rfl|rfl
    · left; simpa using za
    · right; simpa [neq.symm] using wb

end LECC.AllRoots

namespace LECC.AllRoots

section Force
variable {V : Type} (arc : V → V → Prop)

/-- Boolean choices on the set of disagreements. -/
def Up (X : Set V) : Prop := ∀ ⦃u v⦄, u ∈ X → arc u v → v ∈ X
def Down (X : Set V) : Prop := ∀ ⦃u v⦄, v ∈ X → arc u v → u ∈ X
def Meets (P N X : Set V) : Prop :=
  Up arc X ∧ P ⊆ X ∧ ∀ u ∈ N, u ∉ X

def Diff (X Y : Set V) : Set V := (X \ Y) ∪ (Y \ X)

theorem feasible (P N : Set V) (up : Up arc P) :
    (∃ X, Meets arc P N X) ↔ ∀ u ∈ N, u ∉ P := by
  constructor
  · rintro ⟨X,_,sub,avoid⟩ u hn hp
    exact avoid u hn (sub hp)
  · intro h
    exact ⟨P,up,fun _ hp => hp,h⟩

theorem forced (P Q N M X Y : Set V) (a : Meets arc P N X) (b : Meets arc Q M Y) :
    (P ∩ M) ∪ (Q ∩ N) ⊆ Diff X Y := by
  intro u h
  rcases h with ⟨p,m⟩|⟨q,n⟩
  · exact Or.inl ⟨a.2.1 p,b.2.2 u m⟩
  · exact Or.inr ⟨b.2.1 q,a.2.2 u n⟩

theorem attain (P Q N M : Set V) (p : Up arc P) (q : Up arc Q)
    (n : Down arc N) (m : Down arc M)
    (hn : ∀ u ∈ N, u ∉ P) (hm : ∀ u ∈ M, u ∉ Q) :
    ∃ X Y, Meets arc P N X ∧ Meets arc Q M Y ∧
      Diff X Y = (P ∩ M) ∪ (Q ∩ N) := by
  classical
  have one (U W B : Set V) (a : Up arc U) (b : Up arc W)
      (d : Down arc B) (h : ∀ u ∈ B, u ∉ U) : Meets arc U B (U ∪ (W \ B)) := by
    refine ⟨?_,fun _ hu => Or.inl hu,?_⟩
    · intro u v hu edge
      rcases hu with hu|⟨hw,he⟩
      · exact Or.inl (a hu edge)
      · exact Or.inr ⟨b hw edge, fun hv => he (d hv edge)⟩
    · intro u hu ha
      exact ha.elim (h u hu) (fun h' => h'.2 hu)
  have a := one P Q N p q n hn
  have b := one Q P M q p m hm
  refine ⟨_,_,a,b,Set.Subset.antisymm ?_ (forced arc _ _ _ _ _ _ a b)⟩
  intro u h
  rcases h with ⟨hp,hq⟩|⟨hq,hp⟩
  · rcases hp with hp|hp
    · exact Or.inl ⟨hp, Classical.byContradiction (fun h => hq (Or.inr ⟨hp,h⟩))⟩
    · exact (hq (Or.inl hp.1)).elim
  · rcases hq with hq|hq
    · exact Or.inr ⟨hq, Classical.byContradiction (fun h => hp (Or.inr ⟨hq,h⟩))⟩
    · exact (hp (Or.inl hq.1)).elim

end Force
end LECC.AllRoots

#print axioms LECC.AllRoots.initial
#print axioms LECC.AllRoots.pin
#print axioms LECC.AllRoots.mix_iff
#print axioms LECC.AllRoots.closedHit
#print axioms LECC.AllRoots.endBound
#print axioms LECC.AllRoots.noNew
#print axioms LECC.AllRoots.twoArmPin
#print axioms LECC.AllRoots.feasible
#print axioms LECC.AllRoots.forced
#print axioms LECC.AllRoots.attain
