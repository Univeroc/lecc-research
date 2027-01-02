import DIRECT_FINISH_TWO
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

/-!
# Matching ordinary colour classes, with two classes left over

Online: the intersections use complete, fixed input lists before any choice.
Kernel orientation: no orientation of the line graph is assumed or built.
DP: deletion at both ends of a remaining edge uses equality of true names.

The list-colouring conclusions here are conditional on input data. They are
not a proof of the unrestricted conjecture.
-/

namespace LECC.Active177Rows
open General TwinJoin TwinLayout Finset
open scoped Classical

section Hall
variable {I : Type} [Fintype I]

/-- At most b indices may be left without distinct representatives. -/
def PartialSDR (A : I → Finset ℕ) (b : ℕ) : Prop :=
  ∃ (S : Finset I) (f : I → ℕ), Fintype.card I ≤ S.card + b ∧
    Set.InjOn f ↑S ∧ ∀ i ∈ S, f i ∈ A i

theorem partialSDR_iff (A : I → Finset ℕ) (b : ℕ) :
    PartialSDR A b ↔ ∀ X : Finset I, X.card ≤ (X.biUnion A).card + b := by
  constructor
  · rintro ⟨S,f,large,inj,mem⟩ X
    have count : (X ∩ S).card ≤ (X.biUnion A).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        obtain ⟨hx,hs⟩ := mem_inter.mp hi
        exact mem_biUnion.mpr ⟨i,hx,mem i hs⟩
      · exact fun _ hi _ hj => inj (mem_inter.mp hi).2 (mem_inter.mp hj).2
    have h := card_union_add_card_inter X S
    have u := card_le_univ (X ∪ S)
    omega
  · intro hall
    let B (i : I) := (A i).disjSum (univ : Finset (Fin b))
    have full (X : Finset I) : X.card ≤ (X.biUnion B).card := by
      rcases X.eq_empty_or_nonempty with he|⟨i,hi⟩
      · simp [he]
      have sub : (X.biUnion A).disjSum (univ : Finset (Fin b)) ⊆ X.biUnion B := by
        intro z hz
        cases z with
        | inl a =>
          obtain ⟨j,hj,m⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hz)
          exact mem_biUnion.mpr ⟨j,hj,inl_mem_disjSum.mpr m⟩
        | inr d => exact mem_biUnion.mpr ⟨i,hi,inr_mem_disjSum.mpr (mem_univ d)⟩
      exact (hall X).trans (by simpa using card_le_card sub)
    obtain ⟨u,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp full
    let S := univ.filter fun i => ∃ a, u i = Sum.inl a
    let f (i : I) := Sum.elim id (fun _ => 0) (u i)
    have real (i) (hi : i ∈ S) : u i = Sum.inl (f i) := by
      obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
      simp [f,ha]
    have missed : Sᶜ.image u ⊆ (∅ : Finset ℕ).disjSum (univ : Finset (Fin b)) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      cases h : u i with
      | inl a => exact (mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,a,h⟩)).elim
      | inr d => exact inr_mem_disjSum.mpr (mem_univ d)
    have small : Sᶜ.card ≤ b := by
      simpa [card_image_of_injective _ inj] using card_le_card missed
    refine ⟨S,f,?_,?_,?_⟩
    · have := card_add_card_compl S
      omega
    · intro i hi j hj eq
      exact inj ((real i hi).trans ((congrArg Sum.inl eq).trans (real j hj).symm))
    · intro i hi
      have m := ok i
      rw [real i hi] at m
      exact inl_mem_disjSum.mp m

#print axioms partialSDR_iff
end Hall

private theorem inResidual {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
    {P : E → Prop} {c : E → ℕ} {x : Rest P} {a : ℕ} (m : a ∈ L x.val)
    (avoid : ∀ f, P f → Adj g x.val f → a ≠ c f) : a ∈ D g L P c x :=
  mem_filter.mpr ⟨m,avoid⟩

section Rows
variable {V E : Type} [Fintype E] {k : ℕ}
    (g : E → Sym2 V) (L : E → Finset ℕ) (r : E → Fin k)

/-- Empty rows have at least k candidates and cannot obstruct Hall. -/
noncomputable def common (L : E → Finset ℕ) (r : E → Fin k) (i : Fin k) : Finset ℕ :=
  (range k ∪ univ.biUnion L).filter fun a => ∀ e, r e = i → a ∈ L e

/-- A retained ordinary row can use different real colours, provided each
remaining edge sees at most one of its own names from that row. -/
theorem localRowsKeep (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (S : Finset (Fin k)) (few : (univ.image r \ S).card ≤ 2)
    (c : E → ℕ) (hp : PrefixOK g L (fun e => r e ∈ S) c)
    (room : ∀ e, r e ∉ S → S.card + 2 ≤ (L e).card)
    (loss : ∀ e, r e ∉ S → ∀ f h, r f ∈ S → r f = r h →
      Adj g e f → Adj g e h → c f ∈ L e → c h ∈ L e → c f = c h) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = c e := by
  let P (e : E) := r e ∈ S
  let T := univ.image r \ S
  have small : Fintype.card (↥T) ≤ Fintype.card Bool := by
    rw [Fintype.card_coe,Fintype.card_bool]
    exact few
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le small
  let rest (x : Rest P) : ↥T := ⟨r x.val,
    mem_sdiff.mpr ⟨mem_image.mpr ⟨x.val,mem_univ _,rfl⟩,x.property⟩⟩
  apply finishTwoKeep g L P c hp (fun x => d (rest x))
  · intro x y a eq
    exact ord _ _ a (congrArg Subtype.val (d.injective eq))
  intro x
  let hit (i : Fin k) (f : E) := r f = i ∧ Adj g x.val f ∧ c f ∈ L x.val
  let q (i : Fin k) : ℕ := if h : ∃ f, hit i f then c h.choose else 0
  have covers (f) (p : P f) (adj : Adj g x.val f) (m : c f ∈ L x.val) :
      c f ∈ S.image q := by
    have h : ∃ z, hit (r f) z := ⟨f,rfl,adj,m⟩
    obtain ⟨eq,a,b⟩ := h.choose_spec
    refine mem_image.mpr ⟨r f,p,?_⟩
    unfold q
    rw [dite_eq_left h]
    exact (loss x.val x.property f h.choose p eq.symm adj a m b).symm
  have sub : L x.val \ S.image q ⊆ D g L P c x := by
    intro a ha
    obtain ⟨m,out⟩ := mem_sdiff.mp ha
    refine inResidual m ?_
    intro f p adj eq
    subst a
    exact out (covers f p adj m)
  have count := (le_card_sdiff (S.image q) (L x.val)).trans (card_le_card sub)
  have lim : (S.image q).card ≤ S.card := card_image_le
  have wide := room x.val x.property
  omega

#print axioms localRowsKeep

/-- A matching missing at most two *nonempty* rows extends without changing
even one of its assigned representatives. -/
theorem matchedUsedRowsKeep (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card) (S : Finset (Fin k)) (few : (univ.image r \ S).card ≤ 2)
    (f : Fin k → ℕ) (inj : Set.InjOn f ↑S) (fit : ∀ e, r e ∈ S → f (r e) ∈ L e) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = f (r e) := by
  let P (e : E) := r e ∈ S
  let c (e : E) := f (r e)
  have hp : PrefixOK g L P c := ⟨fit,fun e z he hz a eq => ord e z a (inj he hz eq)⟩
  by_cases h : S.card + 2 ≤ k
  · apply localRowsKeep g L r ord S few c hp (fun e _ => h.trans (large e))
    intro _ _ _ _ _ eq _ _ _ _
    exact congrArg f eq
  have one : Sᶜ.card ≤ 1 := by
    rw [card_compl,Fintype.card_fin]
    omega
  have pick (x : Rest P) : ∃ a ∈ L x.val, a ∉ S.image f := by
    have ne : S ≠ univ := fun eq => x.property (show r x.val ∈ S by rw [eq]; exact mem_univ _)
    have lt : S.card < k := by simpa using (card_lt_iff_ne_univ S).mpr ne
    have bound := lt_of_le_of_lt (card_image_le (s := S) (f := f)) (lt.trans_le (large x.val))
    exact not_subset.mp (fun sub => (not_le_of_gt bound) (card_le_card sub))
  choose a m out using pick
  refine (exactExtension g L P c).mpr ⟨hp,a,?_,?_⟩
  · intro x y adj
    have same := card_le_one_iff.mp one (mem_compl.mpr x.property) (mem_compl.mpr y.property)
    exact (ord _ _ ((tailAdj g P x y).mp adj) same).elim
  · intro x
    apply inResidual (x := x) (m x)
    intro e p _ eq
    exact out x (mem_image.mpr ⟨r e,p,eq.symm⟩)

/-- A lower bound on the matching size suffices without checking used rows. -/
theorem matchedRowsKeep (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card) (S : Finset (Fin k)) (size : k ≤ S.card + 2)
    (f : Fin k → ℕ) (inj : Set.InjOn f ↑S) (fit : ∀ e, r e ∈ S → f (r e) ∈ L e) :
    ∃ w, Proper g w ∧ (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = f (r e) := by
  apply matchedUsedRowsKeep g L r ord large S _ f inj fit
  have sub : univ.image r \ S ⊆ Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  apply (card_le_card sub).trans
  rw [card_compl,Fintype.card_fin]
  omega

/-- No choice of rows or colours is prescribed in this variant. -/
theorem matchedRows (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card)
    (matchable : PartialSDR (common L r) 2) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e := by
  obtain ⟨T,f,many,inj,mem⟩ := matchable
  rw [Fintype.card_fin] at many
  obtain ⟨w,hw,ok,_⟩ := matchedRowsKeep g L r ord large T many f inj
    (fun e he => (mem_filter.mp (mem _ he)).2 e rfl)
  exact ⟨w,hw,ok⟩

/-- A condition only on the ordinary colouring and the original lists. -/
theorem rowHall (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (large : ∀ e, k ≤ (L e).card)
    (hall : ∀ X : Finset (Fin k), X.card ≤ (X.biUnion (common L r)).card + 2) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  matchedRows g L r ord large ((partialSDR_iff _ _).mpr hall)

/-- The natural-number witness form used by General.TargetWithWitness. -/
theorem witnessRowHall (k : ℕ) (c : E → ℕ) (pr : Proper g c) (bound : ∀ e, c e < k)
    (large : ∀ e, k ≤ (L e).card)
    (hall : ∀ X : Finset (Fin k),
      X.card ≤ (X.biUnion (common L (fun e => ⟨c e,bound e⟩))).card + 2) :
    ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  rowHall g L (fun e => ⟨c e,bound e⟩) (fun e f a eq => pr e f a (congrArg Fin.val eq))
    large hall

#print axioms matchedUsedRowsKeep
#print axioms matchedRowsKeep
#print axioms matchedRows
#print axioms rowHall
#print axioms witnessRowHall

/-- Blocks may be smaller than a row. Slots of distinct groups do not
compete for a name. Only block pairs meeting at a vertex and sharing a
candidate name need to compete. Ties guard each remaining edge separately. -/
theorem blockHallKeep {J C : Type} [Finite J] [DecidableEq C]
    (ord : ∀ e f, Adj g e f → r e ≠ r f)
    (S : Finset (Fin k)) (few : (univ.image r \ S).card ≤ 2)
    (room : ∀ e, r e ∉ S → S.card + 2 ≤ (L e).card)
    (q : E → J) (group : J → C) (A : J → Finset ℕ)
    (sub : ∀ e, r e ∈ S → A (q e) ⊆ L e)
    (compete : ∀ e f, r e ∈ S → r f ∈ S → Adj g e f →
      ∀ a, a ∈ A (q e) → a ∈ A (q f) → q e ≠ q f ∧ group (q e) = group (q f))
    (tie : ∀ e, r e ∉ S → ∀ f h, r f ∈ S → r f = r h →
      Adj g e f → Adj g e h →
      ∀ a ∈ A (q f), ∀ b ∈ A (q h), a ∈ L e → b ∈ L e → a ≠ b → q f = q h)
    (hall : ∀ X : Finset J,
      X.card ≤ (X.biUnion fun j => (A j).image fun a => (group j,a)).card) :
    ∃ (v : J → ℕ) (w : E → ℕ), (∀ j, v j ∈ A j) ∧ Proper g w ∧
      (∀ e, w e ∈ L e) ∧ ∀ e, r e ∈ S → w e = v (q e) := by
  let slots (j : J) := (A j).image fun a => (group j,a)
  obtain ⟨u,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let v (j : J) := (u j).2
  have read (j) : v j ∈ A j ∧ u j = (group j,v j) := by
    obtain ⟨a,ma,eq⟩ := mem_image.mp (ok j)
    unfold v
    rw [← eq]
    exact ⟨ma,rfl⟩
  have fit (j) := (read j).1
  have hp : PrefixOK g L (fun e => r e ∈ S) (fun e => v (q e)) := by
    refine ⟨fun e p => sub e p (fit _),?_⟩
    intro e f pe pf adj eq
    change v (q e) = v (q f) at eq
    obtain ⟨ne,same⟩ := compete e f pe pf adj (v (q f)) (by rw [← eq]; exact fit _) (fit _)
    apply ne
    apply inj
    rw [(read (q e)).2,(read (q f)).2,same,eq]
  have loss : ∀ e, r e ∉ S → ∀ f h, r f ∈ S → r f = r h →
      Adj g e f → Adj g e h → v (q f) ∈ L e → v (q h) ∈ L e → v (q f) = v (q h) := by
    intro e out f h p eq a b m n
    by_contra ne
    exact ne (congrArg v (tie e out f h p eq a b _ (fit _) _ (fit _) m n ne))
  obtain ⟨w,hw⟩ := localRowsKeep g L r ord S few _ hp room loss
  exact ⟨v,w,fit,hw⟩

#print axioms blockHallKeep
end Rows
end LECC.Active177Rows
