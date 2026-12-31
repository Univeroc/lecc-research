import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
open Finset
open scoped Classical

/- The finite-star part of LECC_STAR_SCREEN.md.
   All statements here are local. In particular, no instance of the
   list edge-colouring conjecture is assumed or proved. -/
namespace LECC.StarScreen

variable {E C : Type} [Fintype E] [DecidableEq C]

/-- A slot which can still carry a member of Y after any single deletion. -/
def robust (L : E → Finset C) (Y : Finset C) : Finset E :=
  univ.filter (fun e => 1 < (L e ∩ Y).card)

/-- One deletion is chosen for each edge before seeing the injection. -/
def reserve (L : E → Finset C) (A : Finset C) (r : ℕ) : Prop :=
  ∃ t : E → C, (∀ e, t e ∈ L e) ∧
    ∀ x : E → C, Function.Injective x →
      (∀ e, x e ∈ (L e).erase (t e)) → r ≤ (A \ univ.image x).card

/-- One can erase the sole member of Y whenever that member is unique. -/
theorem singleDeletion (L : E → Finset C) (Y : Finset C)
    (hne : ∀ e, (L e).Nonempty) :
    ∃ t : E → C, (∀ e, t e ∈ L e) ∧
      ∀ e, ∀ a ∈ (L e).erase (t e), a ∈ Y → e ∈ robust L Y := by
  have aux (e : E) : ∃ c ∈ L e, ∀ a ∈ (L e).erase c, a ∈ Y → e ∈ robust L Y := by
    by_cases h : (L e ∩ Y).Nonempty
    · obtain ⟨c, hc⟩ := h
      refine ⟨c, (mem_inter.mp hc).1, ?_⟩
      intro a ha hy
      exact mem_filter.mpr ⟨mem_univ _, one_lt_card.mpr
        ⟨a, mem_inter.mpr ⟨(mem_erase.mp ha).2, hy⟩, c, hc, (mem_erase.mp ha).1⟩⟩
    · obtain ⟨c,hc⟩ := hne e
      refine ⟨c,hc,?_⟩
      intro a ha hy
      exact (h ⟨a, mem_inter.mpr ⟨(mem_erase.mp ha).2,hy⟩⟩).elim
  choose t ht h using aux
  exact ⟨t,ht,h⟩

/-- The lower guarantee on unused colours does not require injectivity. -/
theorem reserve_of_subset (L : E → Finset C) (A Y : Finset C) (r : ℕ)
    (hne : ∀ e, (L e).Nonempty) (hy : Y ⊆ A)
    (hr : (robust L Y).card + r ≤ Y.card) : reserve L A r := by
  obtain ⟨t,ht,h⟩ := singleDeletion L Y hne
  refine ⟨t, ht, ?_⟩
  intro x _ hx
  have hit : Y ∩ univ.image x ⊆ (robust L Y).image x := by
    intro a ha
    obtain ⟨hay, hax⟩ := mem_inter.mp ha
    obtain ⟨e, _, rfl⟩ := mem_image.mp hax
    exact mem_image.mpr ⟨e,h e _ (hx e) hay,rfl⟩
  have ha : (Y ∩ univ.image x).card ≤ (robust L Y).card :=
    (card_le_card hit).trans card_image_le
  have hb := card_sdiff_add_card_inter Y (univ.image x)
  have hc : Y \ univ.image x ⊆ A \ univ.image x := by
    intro a hm
    exact mem_sdiff.mpr ⟨hy (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
  have hd := card_le_card hc
  omega

variable [DecidableEq E]

/-- Extend a partial injection on a star, preserving every prescribed slot. -/
theorem extendStar (B : E → Finset C) (hb : ∀ e, Fintype.card E ≤ (B e).card)
    (S : Finset E) (f : E → C) (hf : ∀ e ∈ S, f e ∈ B e)
    (hi : Set.InjOn f (↑S : Set E)) :
    ∃ x : E → C, Function.Injective x ∧ (∀ e, x e ∈ B e) ∧
      ∀ e ∈ S, x e = f e := by
  have aux (T : Finset E) :
      ∃ x : E → C, Set.InjOn x (↑(S ∪ T) : Set E) ∧
        (∀ e ∈ S ∪ T, x e ∈ B e) ∧ ∀ e ∈ S, x e = f e := by
    induction T using Finset.induction_on with
    | empty =>
        rw [union_empty]
        exact ⟨f, hi, hf, fun _ _ => rfl⟩
    | @insert e T he ih =>
        rw [union_insert]
        obtain ⟨x,hix,hbx,hfx⟩ := ih
        by_cases hm : e ∈ S ∪ T
        · rw [insert_eq_of_mem hm]
          exact ⟨x,hix,hbx,hfx⟩
        have bound := (card_image_le (f := x) (s := S ∪ T)).trans_lt
          ((card_lt_univ_of_not_mem hm).trans_le (hb e))
        have hnew : ∃ c ∈ B e, c ∉ (S ∪ T).image x := by
          by_contra h
          push_neg at h
          exact (not_le.mpr bound) (card_le_card h)
        obtain ⟨c,hc,hfresh⟩ := hnew
        let y := fun i => if i = e then c else x i
        have hold (j : E) (hj : j ∈ S ∪ T) : y j = x j := by
          have hj' : j ≠ e := by rintro rfl; exact hm hj
          simp [y,hj']
        have hne (j : E) (hj : j ∈ S ∪ T) : y e ≠ y j := by
          intro h
          rw [hold j hj, show y e = c by simp [y]] at h
          exact hfresh (mem_image.mpr ⟨j,hj,h.symm⟩)
        refine ⟨y, ?_, ?_, ?_⟩
        · intro i hi' j hj' hij
          rcases mem_insert.mp hi' with heq|hleft
          · subst i
            rcases mem_insert.mp hj' with rfl|hright
            · rfl
            · exact (hne _ hright hij).elim
          · rcases mem_insert.mp hj' with heq|hright
            · subst j
              exact (hne _ hleft hij.symm).elim
            · rw [hold _ hleft, hold _ hright] at hij
              exact hix hleft hright hij
        · intro i hi'
          rcases mem_insert.mp hi' with rfl|hi'
          · simpa [y] using hc
          · rw [hold _ hi']
            exact hbx _ hi'
        · intro i hi'
          exact (hold _ (mem_union_left _ hi')).trans (hfx i hi')
  obtain ⟨x,hix,hbx,hfx⟩ := aux univ
  rw [show S ∪ (univ : Finset E) = univ from eq_univ_of_forall (fun a => mem_union_right _ (mem_univ a))] at hix hbx
  exact ⟨x, fun i j h => hix (mem_univ i) (mem_univ j) h, fun i => hbx i (mem_univ i), hfx⟩

/-- A transversal from A to the slots, with n auxiliary slots for missed
    colours. The original slots have arbitrary lists in this lemma. -/
theorem withSlack (B : E → Finset C) (A : Finset C) (n : ℕ)
    (hh : ∀ Y ⊆ A, Y.card ≤
      (univ.filter (fun e => ∃ c ∈ Y, c ∈ B e)).card + n) :
    ∃ j : {c // c ∈ A} → E ⊕ Fin n, Function.Injective j ∧
      ∀ a e, j a = Sum.inl e → a.val ∈ B e := by
  let T (a : {c // c ∈ A}) : Finset (E ⊕ Fin n) :=
    (univ.filter (fun e => a.val ∈ B e)).disjSum univ
  have ht (S : Finset {c // c ∈ A}) : S.card ≤ (S.biUnion T).card := by
    by_cases hs : S.Nonempty
    · let Y := S.image Subtype.val
      let F := univ.filter (fun e => ∃ c ∈ Y, c ∈ B e)
      have heq : Y.card = S.card := card_image_of_injective _ Subtype.val_injective
      have hy : Y ⊆ A := image_subset_iff.mpr (fun a _ => a.property)
      have hsub : F.disjSum (univ : Finset (Fin n)) ⊆ S.biUnion T := by
        intro z hz
        rcases mem_disjSum.mp hz with ⟨e,he,rfl⟩ | ⟨i,hi,rfl⟩
        · obtain ⟨c,hc,hcb⟩ := (mem_filter.mp he).2
          obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
          exact mem_biUnion.mpr ⟨a,ha,inl_mem_disjSum.mpr
            (mem_filter.mpr ⟨mem_univ _,hcb⟩)⟩
        · obtain ⟨a,ha⟩ := hs
          exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr hi⟩
      have hl := card_le_card hsub
      rw [card_disjSum,card_univ,Fintype.card_fin] at hl
      rw [← heq]
      exact (hh _ hy).trans hl
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
      exact Nat.zero_le _
  obtain ⟨j,hj,hjt⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp ht
  refine ⟨j,hj,?_⟩
  intro a e ha
  have he := hjt a
  rw [ha] at he
  exact (mem_filter.mp (inl_mem_disjSum.mp he)).2

/-- Convert the transversal with auxiliary slots into a complete star
    colouring without losing the colours already placed in real slots. -/
theorem useSlack (B : E → Finset C) (A : Finset C) (n : ℕ)
    (hb : ∀ e, Fintype.card E ≤ (B e).card)
    (j : {c // c ∈ A} → E ⊕ Fin n) (hj : Function.Injective j)
    (hjp : ∀ a e, j a = Sum.inl e → a.val ∈ B e) :
    ∃ x : E → C, Function.Injective x ∧ (∀ e, x e ∈ B e) ∧
      (A \ univ.image x).card ≤ n := by
  have assign (e : E) : ∃ c ∈ B e, ∀ a, j a = Sum.inl e → c = a.val := by
    by_cases he : ∃ a, j a = Sum.inl e
    · obtain ⟨a,ha⟩ := he
      exact ⟨a.val,hjp a e ha, fun a' ha' => congrArg Subtype.val (hj (ha.trans ha'.symm))⟩
    · have hp := (Fintype.card_pos_iff.mpr (show Nonempty E from ⟨e⟩)).trans_le (hb e)
      obtain ⟨c,hc⟩ := card_pos.mp hp
      exact ⟨c,hc,fun a ha => (he ⟨a,ha⟩).elim⟩
  choose f hf heq using assign
  let S := univ.filter (fun e => ∃ a, j a = Sum.inl e)
  have hi : Set.InjOn f (↑S : Set E) := by
    intro e he e' he' h
    obtain ⟨a,ha⟩ := (mem_filter.mp he).2
    obtain ⟨b,hb'⟩ := (mem_filter.mp he').2
    rw [heq _ _ ha,heq _ _ hb'] at h
    have hab : a = b := Subtype.ext h
    exact Sum.inl.inj (ha.symm.trans ((congrArg j hab).trans hb'))
  obtain ⟨x,hx,hxb,hxf⟩ := extendStar B hb S f (fun e _ => hf e) hi
  refine ⟨x,hx,hxb,?_⟩
  let U := A \ univ.image x
  let u : {c // c ∈ U} → {c // c ∈ A} :=
    fun a => ⟨a.val,(mem_sdiff.mp a.property).1⟩
  have aux (a : {c // c ∈ U}) : ∃ i, j (u a) = Sum.inr i := by
    cases hz : j (u a) with
    | inr i => exact ⟨i,rfl⟩
    | inl e =>
        have hes : e ∈ S := mem_filter.mpr ⟨mem_univ _,u a,hz⟩
        have eq : x e = a.val := (hxf _ hes).trans (heq _ _ hz)
        exact ((mem_sdiff.mp a.property).2 (mem_image.mpr ⟨e,mem_univ _,eq⟩)).elim
  choose v hv using aux
  have hv' : Function.Injective v := by
    intro a a' h
    have haa := hj ((hv a).trans ((congrArg Sum.inr h).trans (hv a').symm))
    exact Subtype.ext (congrArg (fun w : {c // c ∈ A} => w.val) haa)
  have hcount := Fintype.card_le_of_injective v hv'
  rw [Fintype.card_coe,Fintype.card_fin] at hcount
  exact hcount

/-- An exact test for reserving r colours on an isolated star.
    Strict inequality on the input list sizes provides the extension
    permission after one deletion on every edge. -/
theorem reserve_iff (L : E → Finset C) (A : Finset C) (r : ℕ)
    (hL : ∀ e, Fintype.card E < (L e).card) :
    reserve L A r ↔ ∃ Y ⊆ A, (robust L Y).card + r ≤ Y.card := by
  constructor
  · rintro ⟨t,ht,h⟩
    cases r with
    | zero =>
        refine ⟨∅,empty_subset _,?_⟩
        simp [robust]
    | succ n =>
        by_contra hno
        let B : E → Finset C := fun e => (L e).erase (t e)
        have hb (e : E) : Fintype.card E ≤ (B e).card := by
          dsimp [B]
          rw [card_erase_of_mem (ht e)]
          have hh := hL e
          omega
        have hi (Y : Finset C) (hy : Y ⊆ A) :
            Y.card ≤ (univ.filter (fun e => ∃ c ∈ Y, c ∈ B e)).card + n := by
          have sub : robust L Y ⊆ univ.filter (fun e => ∃ c ∈ Y, c ∈ B e) := by
            intro e he
            obtain ⟨a,ha,hne⟩ := exists_mem_ne (mem_filter.mp he).2 (t e)
            exact mem_filter.mpr ⟨mem_univ _,a,(mem_inter.mp ha).2,
              mem_erase.mpr ⟨hne,(mem_inter.mp ha).1⟩⟩
          have hl : ¬ (robust L Y).card + (n+1) ≤ Y.card := fun hh => hno ⟨Y,hy,hh⟩
          have hc := card_le_card sub
          omega
        obtain ⟨j,hj,hp⟩ := withSlack B A n hi
        obtain ⟨x,hx,hh,hc⟩ := useSlack B A n hb j hj hp
        exact (Nat.not_succ_le_self n) ((h x hx hh).trans hc)
  · rintro ⟨Y,hy,hh⟩
    exact reserve_of_subset L A Y r
      (fun e => card_pos.mp ((Nat.zero_le _).trans_lt (hL e))) hy hh

/-- Two Hall tests suffice for ONE assignment that uses every slot and
    covers every required colour. There is no size assumption on B. -/
theorem simultaneous_iff (B : E → Finset C) (M : Finset C) :
    (∃ x : E → C, Function.Injective x ∧ (∀ e, x e ∈ B e) ∧ M ⊆ univ.image x) ↔
    ((∀ S : Finset E, S.card ≤ (S.biUnion B).card) ∧
     (∀ Y ⊆ M, Y.card ≤ (univ.filter (fun e => ∃ c ∈ Y, c ∈ B e)).card)) := by
  constructor
  · rintro ⟨x,hx,hb,hc⟩
    refine ⟨(all_card_le_biUnion_card_iff_existsInjective' B).mpr ⟨x,hx,hb⟩,?_⟩
    intro Y hy
    apply card_le_card_of_surjOn x
    intro c hcy
    obtain ⟨e,_,he⟩ := mem_image.mp (hc (hy hcy))
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,c,hcy,?_⟩,he⟩
    exact he ▸ hb e
  · rintro ⟨left,right⟩
    let U := M ∪ univ.biUnion B
    have big : Fintype.card E ≤ U.card := by
      have hu : (univ.biUnion B) ⊆ U := fun _ h => mem_union_right _ h
      exact (card_univ.symm.le.trans (left _)).trans (card_le_card hu)
    let n := U.card - Fintype.card E
    have eqn : Fintype.card E + n = U.card := Nat.add_sub_of_le big
    let D : E ⊕ Fin n → Finset C := Sum.elim B (fun _ => U \ M)
    have hall (S : Finset (E ⊕ Fin n)) : S.card ≤ (S.biUnion D).card := by
      have inc : S.toLeft.biUnion B ⊆ S.biUnion D := by
        intro c hc
        obtain ⟨e,he,hc⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨Sum.inl e,mem_toLeft.mp he,hc⟩
      have sum := card_toLeft_add_card_toRight (u := S)
      by_cases h : S.toRight.Nonempty
      · obtain ⟨i,hi⟩ := h
        let Y := M \ S.toLeft.biUnion B
        have hY : Y ⊆ M := fun _ h => (mem_sdiff.mp h).1
        have hs : (univ.filter (fun e => ∃ c ∈ Y, c ∈ B e)) ⊆
            (univ : Finset E) \ S.toLeft := by
          intro e he
          obtain ⟨c,hc,hce⟩ := (mem_filter.mp he).2
          exact mem_sdiff.mpr ⟨mem_univ _, fun hem =>
            (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨e,hem,hce⟩)⟩
        have hy := (right _ hY).trans (card_le_card hs)
        have hc := card_sdiff_add_card_eq_card (subset_univ S.toLeft)
        rw [card_univ] at hc
        have hu : U ⊆ Y ∪ S.biUnion D := by
          intro c hc'
          by_cases hcm : c ∈ M
          · by_cases hcl : c ∈ S.toLeft.biUnion B
            · exact mem_union_right _ (inc hcl)
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hcm,hcl⟩)
          · exact mem_union_right _ (mem_biUnion.mpr
              ⟨Sum.inr i,mem_toRight.mp hi,mem_sdiff.mpr ⟨hc',hcm⟩⟩)
        have hl := (card_le_card hu).trans (card_union_le _ _)
        have hr := card_le_univ S.toRight
        rw [Fintype.card_fin] at hr
        omega
      · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
        have hl := (left S.toLeft).trans (card_le_card inc)
        omega
    obtain ⟨g,hg,hgd⟩ := (all_card_le_biUnion_card_iff_existsInjective' D).mp hall
    have onto : univ.image g = U := by
      apply eq_of_subset_of_card_le
      · intro c hc
        obtain ⟨i,_,rfl⟩ := mem_image.mp hc
        cases i with
        | inl e =>
            exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,hgd (Sum.inl e)⟩)
        | inr i => exact (mem_sdiff.mp (hgd (Sum.inr i))).1
      · rw [card_image_of_injective _ hg,card_univ,Fintype.card_sum,Fintype.card_fin,eqn]
    refine ⟨fun e => g (Sum.inl e),fun _ _ h => Sum.inl.inj (hg h),
       fun e => hgd (Sum.inl e),?_⟩
    intro c hc
    have hcu : c ∈ univ.image g := onto.symm ▸ (show c ∈ U from mem_union_left _ hc)
    obtain ⟨i,_,hi⟩ := mem_image.mp hcu
    cases i with
    | inl e => exact mem_image.mpr ⟨e,mem_univ _,hi⟩
    | inr i =>
        have hbad : g (Sum.inr i) ∉ M := (mem_sdiff.mp (hgd (Sum.inr i))).2
        exact (hbad (hi.symm ▸ hc)).elim

section Boundary
variable {I : Type} [Finite I]

/-- U already removes the colours used at the outer endpoint of each arm
    by the fixed exterior record. A slot may touch several arms. -/
noncomputable def remaining (U : I → Finset C) (touch : I → E → Prop)
    (x : E → C) (i : I) : Finset C :=
  (U i).filter (fun a => ∀ e, touch i e → x e ≠ a)

def demand (U : I → Finset C) (S : Finset I) (W : Finset C) : Finset C :=
  S.biUnion (fun i => U i \ W)

/-- A demanded colour can only go on a slot touching EVERY arm
    requiring that colour. -/
noncomputable def constrained (B : E → Finset C) (U : I → Finset C)
    (touch : I → E → Prop) (S : Finset I) (W : Finset C) (e : E) : Finset C :=
  (B e).filter (fun c => ∀ i ∈ S, c ∈ U i \ W → touch i e)

def dualHall (B : E → Finset C) (M : Finset C) : Prop :=
  (∀ T : Finset E, T.card ≤ (T.biUnion B).card) ∧
  (∀ Y ⊆ M, Y.card ≤ (univ.filter (fun e => ∃ c ∈ Y, c ∈ B e)).card)

/-- Exact obstruction for one exterior record, even with shared slots. -/
theorem bad_iff (B : E → Finset C) (U : I → Finset C) (touch : I → E → Prop) :
    (∃ x : E → C, Function.Injective x ∧ (∀ e, x e ∈ B e) ∧
      ¬ ∃ y : I → C, Function.Injective y ∧ ∀ i, y i ∈ remaining U touch x i) ↔
    (∃ S : Finset I, ∃ W : Finset C, W.card < S.card ∧
      dualHall (constrained B U touch S W) (demand U S W)) := by
  constructor
  · rintro ⟨x,hx,hB,hbad⟩
    rw [← all_card_le_biUnion_card_iff_existsInjective'] at hbad
    push_neg at hbad
    obtain ⟨S,hS⟩ := hbad
    let W := S.biUnion (remaining U touch x)
    have must (i : I) (hi : i ∈ S) (c : C) (hc : c ∈ U i \ W) :
        ∃ e, touch i e ∧ x e = c := by
      by_contra hn
      have hav : c ∈ remaining U touch x i := mem_filter.mpr
        ⟨(mem_sdiff.mp hc).1, fun e he h => hn ⟨e,he,h⟩⟩
      exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨i,hi,hav⟩)
    refine ⟨S,W,hS,(simultaneous_iff _ _).mp ⟨x,hx,?_,?_⟩⟩
    · intro e
      refine mem_filter.mpr ⟨hB e,?_⟩
      intro i hi hc
      obtain ⟨e',he',he⟩ := must i hi _ hc
      exact (hx he) ▸ he'
    · intro c hc
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
      obtain ⟨e,_,he⟩ := must i hi _ hc
      exact mem_image.mpr ⟨e,mem_univ _,he⟩
  · rintro ⟨S,W,hsmall,hall⟩
    obtain ⟨x,hx,hxB,hcov⟩ := (simultaneous_iff _ _).mpr hall
    refine ⟨x,hx,fun e => (mem_filter.mp (hxB e)).1,?_⟩
    have sub : S.biUnion (remaining U touch x) ⊆ W := by
      intro c hc
      obtain ⟨i,hi,hri⟩ := mem_biUnion.mp hc
      obtain ⟨hu,hn⟩ := mem_filter.mp hri
      by_contra hw
      have hd : c ∈ U i \ W := mem_sdiff.mpr ⟨hu,hw⟩
      have hm : c ∈ demand U S W := mem_biUnion.mpr ⟨i,hi,hd⟩
      obtain ⟨e,_,he⟩ := mem_image.mp (hcov hm)
      have hte := (mem_filter.mp (hxB e)).2 i hi (he.symm ▸ hd)
      exact hn e hte he
    intro hnormal
    have hle := (all_card_le_biUnion_card_iff_existsInjective' _).mpr hnormal S
    exact (not_le.mpr hsmall) (hle.trans (card_le_card sub))

/-- The same t is fixed before all records, all Hall subsets, and all
    witness palettes. The record type can encode arbitrary exterior data. -/
theorem screen_iff {R : Type} (L : E → Finset C) (B : R → E → Finset C)
    (U : R → I → Finset C) (touch : I → E → Prop) :
    (∃ t : E → C, (∀ e, t e ∈ L e) ∧
      ∀ z : R, ∀ x : E → C, Function.Injective x →
        (∀ e, x e ∈ (B z e).erase (t e)) →
        ∃ y : I → C, Function.Injective y ∧ ∀ i, y i ∈ remaining (U z) touch x i) ↔
    (∃ t : E → C, (∀ e, t e ∈ L e) ∧
      ∀ z : R, ∀ S : Finset I, ∀ W : Finset C, W.card < S.card →
        ¬ dualHall (constrained (fun e => (B z e).erase (t e)) (U z) touch S W)
          (demand (U z) S W)) := by
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht,?_⟩
    intro z S W hw hh
    obtain ⟨x,hx,hb,hbad⟩ := (bad_iff (fun e => (B z e).erase (t e)) (U z) touch).mpr
      ⟨S,W,hw,hh⟩
    exact hbad (h z x hx hb)
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht,?_⟩
    intro z x hx hb
    by_contra hbad
    obtain ⟨S,W,hw,hh⟩ := (bad_iff (fun e => (B z e).erase (t e)) (U z) touch).mp
      ⟨x,hx,hb,hbad⟩
    exact h z S W hw hh
end Boundary

section Pair
variable {F : Type} [Fintype F]

def starOK (L : E → Finset C) (x : E → C) : Prop :=
  Function.Injective x ∧ ∀ e, x e ∈ L e

def idle (A : Finset C) (x : E → C) : Finset C := A \ univ.image x

def apart (P Q : Finset C) : Prop := ∃ a ∈ P, ∃ b ∈ Q, a ≠ b

omit [DecidableEq E] in
theorem enough (L : E → Finset C) (hL : ∀ e, Fintype.card E ≤ (L e).card) :
    ∃ x, starOK L x := by
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro S
  by_cases h : S.Nonempty
  · obtain ⟨e,he⟩ := h
    have hsub : L e ⊆ S.biUnion L :=
      fun _ hc => mem_biUnion.mpr ⟨e,he,hc⟩
    exact ((card_le_univ S).trans (hL e)).trans (card_le_card hsub)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

omit [DecidableEq E] in
theorem avoidOne (L : E → Finset C) (a : C) (hne : ∀ e, (L e).Nonempty) :
    ∃ t : E → C, (∀ e, t e ∈ L e) ∧ ∀ x : E → C,
      starOK (fun e => (L e).erase (t e)) x → a ∉ univ.image x := by
  have aux (e : E) : ∃ c ∈ L e, a ∈ L e → a = c := by
    by_cases h : a ∈ L e
    · exact ⟨a,h,fun _ => rfl⟩
    · obtain ⟨b,hb⟩ := hne e
      exact ⟨b,hb,fun ha => (h ha).elim⟩
  choose t ht ha using aux
  refine ⟨t,ht,?_⟩
  intro x hx he
  obtain ⟨e,_,he⟩ := mem_image.mp he
  have hm := mem_erase.mp (hx.2 e)
  exact hm.1 (he.trans (ha e (he ▸ hm.2)))

/-- The two factors are independent. No assumption of independence is
    made in screen_iff. -/
theorem pair_iff (L : E → Finset C) (R : F → Finset C) (A B : Finset C)
    (hL : ∀ e, Fintype.card E < (L e).card)
    (hR : ∀ f, Fintype.card F ≤ (R f).card) :
    (∃ t : E → C, (∀ e, t e ∈ L e) ∧
      ∀ x y, starOK (fun e => (L e).erase (t e)) x → starOK R y →
        apart (idle A x) (idle B y)) ↔
    ((∀ y, starOK R y → (idle B y).Nonempty) ∧
      ((∃ a ∈ A, ∀ y, starOK R y → ∃ b ∈ idle B y, a ≠ b) ∨
       ∃ Y ⊆ A, (robust L Y).card + 2 ≤ Y.card)) := by
  constructor
  · rintro ⟨t,ht,hs⟩
    have hb (e : E) : Fintype.card E ≤ ((L e).erase (t e)).card := by
      rw [card_erase_of_mem (ht e)]
      have := hL e
      omega
    constructor
    · intro y hy
      obtain ⟨x,hx⟩ := enough (fun e => (L e).erase (t e)) hb
      obtain ⟨_,_,b,hb',_⟩ := hs x y hx hy
      exact ⟨b,hb'⟩
    · by_cases h : ∀ x, starOK (fun e => (L e).erase (t e)) x → 2 ≤ (idle A x).card
      · exact Or.inr ((reserve_iff L A 2 hL).mp
          ⟨t,ht,fun x hx htx => h x ⟨hx,htx⟩⟩)
      · push_neg at h
        obtain ⟨x,hx,hc⟩ := h
        obtain ⟨y₀,hy₀⟩ := enough R hR
        obtain ⟨a,ha,_,_,_⟩ := hs x y₀ hx hy₀
        refine Or.inl ⟨a,(mem_sdiff.mp ha).1,?_⟩
        intro y hy
        obtain ⟨a',ha',b,hb',hne⟩ := hs x y hx hy
        have he : a = a' := by
          by_contra hn
          exact (not_lt.mpr (Nat.le_of_lt_succ hc))
            (one_lt_card.mpr ⟨a,ha,a',ha',hn⟩)
        exact ⟨b,hb',he.symm ▸ hne⟩
  · rintro ⟨hn,⟨a,ha,hu⟩ | hd⟩
    · obtain ⟨t,ht,h⟩ := avoidOne L a
        (fun e => card_pos.mp ((Nat.zero_le _).trans_lt (hL e)))
      exact ⟨t,ht,fun x y hx hy => ⟨a,mem_sdiff.mpr ⟨ha,h x hx⟩,hu y hy⟩⟩
    · obtain ⟨t,ht,h⟩ := (reserve_iff L A 2 hL).mpr hd
      refine ⟨t,ht,?_⟩
      intro x y hx hy
      obtain ⟨b,hb⟩ := hn y hy
      obtain ⟨a,ha,hab⟩ := exists_mem_ne (h x hx.1 hx.2) b
      exact ⟨a,ha,b,hb,hab⟩

/-- This is a transfer statement about one *real* family V, not the
    Cartesian product of the two marginal projections. -/
theorem forcedFull (L : E → Finset C) (A B : Finset C)
    (V : (E → C) → Finset C → Prop)
    (hL : ∀ e, Fintype.card E < (L e).card)
    (supply : ∀ t : E → C, (∀ e, t e ∈ L e) → ∃ x Q,
       V x Q ∧ starOK (fun e => (L e).erase (t e)) x)
    (bad : ∀ x Q, V x Q → ¬ apart (idle A x) (B \ Q))
    (help : (∃ a ∈ A, a ∉ B) ∨ ∃ Y ⊆ A, (robust L Y).card + 2 ≤ Y.card) :
    ∃ x Q, V x Q ∧ B ⊆ Q ∧
      ((∃ a ∈ idle A x, a ∉ B) ∨ 2 ≤ (idle A x).card) := by
  rcases help with ⟨a,ha,hout⟩ | hd
  · obtain ⟨t,ht,h⟩ := avoidOne L a
       (fun e => card_pos.mp ((Nat.zero_le _).trans_lt (hL e)))
    obtain ⟨x,Q,hv,hx⟩ := supply t ht
    have ha' : a ∈ idle A x := mem_sdiff.mpr ⟨ha,h x hx⟩
    refine ⟨x,Q,hv,?_,Or.inl ⟨a,ha',hout⟩⟩
    intro b hb
    by_contra hn
    exact bad x Q hv ⟨a,ha',b,mem_sdiff.mpr ⟨hb,hn⟩,fun he => hout (he.symm ▸ hb)⟩
  · obtain ⟨t,ht,h⟩ := (reserve_iff L A 2 hL).mpr hd
    obtain ⟨x,Q,hv,hx⟩ := supply t ht
    have hs : 2 ≤ (idle A x).card := h x hx.1 hx.2
    refine ⟨x,Q,hv,?_,Or.inr hs⟩
    intro b hb
    by_contra hn
    obtain ⟨a,ha,hne⟩ := exists_mem_ne hs b
    exact bad x Q hv ⟨a,ha,b,mem_sdiff.mpr ⟨hb,hn⟩,hne⟩
end Pair

section Circuit
variable {I : Type} [Fintype I] [DecidableEq I]

def omitArm (R : I → Finset C) (i : I) : Prop :=
  ∃ f : {j : I // j ≠ i} → C, Function.Injective f ∧ ∀ j, f j ∈ R j.val

theorem omit_iff (R : I → Finset C) (i : I) :
    omitArm R i ↔ ∀ T : Finset I, i ∉ T → T.card ≤ (T.biUnion R).card := by
  constructor
  · rintro ⟨f,hf,hR⟩ T ht
    have different (j : {j // j ∈ T}) : j.val ≠ i := by
      intro e
      exact ht (e ▸ j.property)
    let g (j : {j // j ∈ T}) : {c // c ∈ T.biUnion R} :=
      ⟨f ⟨j.val,different j⟩,mem_biUnion.mpr ⟨j.val,j.property,hR _⟩⟩
    have hg : Function.Injective g := by
      intro x y he
      have he' : f ⟨x.val,different x⟩ = f ⟨y.val,different y⟩ := congrArg Subtype.val he
      exact Subtype.ext (congrArg (fun w : {j : I // j ≠ i} => w.val) (hf he'))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  · intro h
    apply (all_card_le_biUnion_card_iff_existsInjective'
      (fun j : {j : I // j ≠ i} => R j.val)).mp
    intro T
    have ht : i ∉ T.image Subtype.val := by
      intro hh
      obtain ⟨j,_,hj⟩ := mem_image.mp hh
      exact j.property hj
    have sub : (T.image Subtype.val).biUnion R ⊆
        T.biUnion (fun j : {j : I // j ≠ i} => R j.val) := by
      intro c hc
      obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_biUnion.mpr ⟨x,hx,hc⟩
    have hle := (h _ ht).trans (card_le_card sub)
    rw [card_image_of_injective _ Subtype.val_injective] at hle
    exact hle

/-- At a fixed exterior with exactly one unassigned arm, the least
    Hall obstruction is precisely the set of arms that can be omitted. -/
theorem oneHole (R : I → Finset C) (i₀ : I) (near : omitArm R i₀)
    (blocked : ¬ ∃ x : I → C, Function.Injective x ∧ ∀ i, x i ∈ R i) :
    ∃ S : Finset I, (S.biUnion R).card + 1 = S.card ∧
      (∀ T : Finset I, (T.biUnion R).card < T.card → S ⊆ T) ∧
      ∀ i, i ∈ S ↔ omitArm R i := by
  have any (T : Finset I) : T.card ≤ (T.biUnion R).card + 1 := by
    have hl := (omit_iff _ _).mp near (T.erase i₀) (not_mem_erase _ _)
    have hs := hl.trans (card_le_card (biUnion_subset_biUnion_of_subset_left R
        (erase_subset i₀ T)))
    by_cases hm : i₀ ∈ T
    · rw [card_erase_of_mem hm] at hs
      omega
    · rw [erase_eq_of_not_mem hm] at hs
      omega
  let D := (univ : Finset (Finset I)).filter (fun S => (S.biUnion R).card < S.card)
  have memD (T : Finset I) : T ∈ D ↔ (T.biUnion R).card < T.card := by
    simp [D]
  have has : D.Nonempty := by
    rw [← all_card_le_biUnion_card_iff_existsInjective'] at blocked
    push_neg at blocked
    obtain ⟨T,hT⟩ := blocked
    exact ⟨T,(memD T).mpr hT⟩
  obtain ⟨S,hS,hmin⟩ := D.exists_minimal has
  have hlt := (memD _).mp hS
  have least (T : Finset I) (ht : (T.biUnion R).card < T.card) : S ⊆ T := by
    have sub : (S ∪ T).biUnion R ⊆ S.biUnion R ∪ T.biUnion R := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
      rcases mem_union.mp hi with h|h
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,h,hc⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,h,hc⟩)
    have sub' : (S ∩ T).biUnion R ⊆ S.biUnion R ∩ T.biUnion R :=
      fun _ h => mem_inter.mpr
        ⟨biUnion_subset_biUnion_of_subset_left R inter_subset_left h,
         biUnion_subset_biUnion_of_subset_left R inter_subset_right h⟩
    have hst : S ∩ T ∈ D := by
      apply (memD _).mpr
      have := any (S ∪ T)
      have h₁ := card_le_card sub
      have h₂ := card_le_card sub'
      have h₃ := card_union_add_card_inter S T
      have h₄ := card_union_add_card_inter (S.biUnion R) (T.biUnion R)
      omega
    by_contra hn
    exact hmin _ hst (ssubset_def.mpr ⟨inter_subset_left,
      fun h => hn (Subset.trans h inter_subset_right)⟩)
  refine ⟨S,by have := any S; omega,least,?_⟩
  intro i
  rw [omit_iff]
  constructor
  · intro hi T ht
    by_contra hn
    exact ht (least T (lt_of_not_ge hn) hi)
  · intro h
    by_contra hn
    exact (not_le.mpr hlt) (h S hn)
end Circuit

section Cuts

/-- With a common palette and one missing item per row at most,
    checking the union of the whole family is enough. -/
theorem almostFull (D : E → Finset C)
    (large : ∀ e, Fintype.card E ≤ (D e).card + 1) :
    (∃ x : E → C, Function.Injective x ∧ ∀ e, x e ∈ D e) ↔
      Fintype.card E ≤ (univ.biUnion D).card := by
  rw [← all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro h
    simpa only [card_univ] using h univ
  · intro h S
    by_cases hu : S = univ
    · simpa only [hu, card_univ] using h
    by_cases hs : S.Nonempty
    · obtain ⟨e,he⟩ := hs
      have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,hu⟩)
      rw [card_univ] at hl
      have hsub : D e ⊆ S.biUnion D := fun _ hc => mem_biUnion.mpr ⟨e,he,hc⟩
      have hd := large e
      have hc := card_le_card hsub
      omega
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
      exact Nat.zero_le _

noncomputable def trim (can : E → Prop) (C₀ : E → Finset C) (t : E → C)
    (e : E) : Finset C := if can e then (C₀ e).erase (t e) else C₀ e

/-- A fixed option may not delete anything. A flexible option has to
    remove one value from B, not necessarily from the dangerous set C₀. -/
theorem prevent_iff (can : E → Prop) (B C₀ : E → Finset C)
    (hne : ∀ e, (B e).Nonempty) (hsub : ∀ e, C₀ e ⊆ B e) :
    (∃ t : E → C, (∀ e, t e ∈ B e) ∧
       ¬ ∃ x : E → C, Function.Injective x ∧ ∀ e, x e ∈ trim can C₀ t e) ↔
    (∃ Z : Finset E, ∃ Y : Finset C, Y.card < Z.card ∧
       ∀ e ∈ Z, (C₀ e \ Y).card ≤ if can e then 1 else 0) := by
  constructor
  · rintro ⟨t,ht,hd⟩
    rw [← all_card_le_biUnion_card_iff_existsInjective'] at hd
    push_neg at hd
    obtain ⟨Z,hZ⟩ := hd
    let Y := Z.biUnion (trim can C₀ t)
    refine ⟨Z,Y,hZ,?_⟩
    intro e he
    have inc : trim can C₀ t e ⊆ Y := fun _ h => mem_biUnion.mpr ⟨e,he,h⟩
    by_cases hc : can e
    · rw [if_pos hc]
      have sub : C₀ e \ Y ⊆ {t e} := by
        intro a ha
        obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
        apply mem_singleton.mpr
        by_contra hn
        exact h2 (inc (by rw [trim,if_pos hc]; exact mem_erase.mpr ⟨hn,h1⟩))
      simpa only [card_singleton] using card_le_card sub
    · rw [if_neg hc]
      rw [trim,if_neg hc] at inc
      have sub : C₀ e \ Y ⊆ ∅ := by
        intro a ha
        exact ((mem_sdiff.mp ha).2 (inc (mem_sdiff.mp ha).1)).elim
      simpa only [card_empty] using card_le_card sub
  · rintro ⟨Z,Y,hY,hc⟩
    have one (e : E) : ∃ a ∈ B e,
        e ∈ Z → (if can e then (C₀ e).erase a else C₀ e) ⊆ Y := by
      by_cases he : e ∈ Z
      · have bound := hc e he
        by_cases h : (C₀ e \ Y).Nonempty
        · obtain ⟨a,ha⟩ := h
          have pos : 0 < (C₀ e \ Y).card := card_pos.mpr ⟨a,ha⟩
          have ok : can e := by
            by_contra hn
            rw [if_neg hn] at bound
            omega
          rw [if_pos ok] at bound
          refine ⟨a,hsub e (mem_sdiff.mp ha).1,?_⟩
          intro _
          rw [if_pos ok]
          intro c hce
          by_contra hcy
          obtain ⟨hne',hcc⟩ := mem_erase.mp hce
          exact (not_lt.mpr bound) (one_lt_card.mpr
            ⟨c,mem_sdiff.mpr ⟨hcc,hcy⟩,a,ha,hne'⟩)
        · obtain ⟨a,ha⟩ := hne e
          have sub : C₀ e ⊆ Y := by
            intro c hc'
            by_contra hn
            exact h ⟨c,mem_sdiff.mpr ⟨hc',hn⟩⟩
          refine ⟨a,ha,fun _ => ?_⟩
          split
          · exact Subset.trans (erase_subset _ _) sub
          · exact sub
      · obtain ⟨a,ha⟩ := hne e
        exact ⟨a,ha,fun h => (he h).elim⟩
    choose t ht h using one
    refine ⟨t,ht,?_⟩
    rw [← all_card_le_biUnion_card_iff_existsInjective']
    intro hall
    have sub : Z.biUnion (trim can C₀ t) ⊆ Y := biUnion_subset.mpr h
    exact (not_le.mpr hY) ((hall _).trans (card_le_card sub))

end Cuts

section StarCapacity
variable {F : Type} [Fintype F]

/-- F indexes the edges away from v.  'separate' means they are
    disjoint, and 'touch' tests incidence at the far endpoint. -/
noncomputable def need (A : Finset C) (B : Finset E) (L : E → Finset C) (D : F → Finset C)
    (separate : F → F → Prop) (touch : E → F → Prop) : Finset C :=
  (B.biUnion L).filter (fun x => x ∉ A ∧ ¬ ∃ M : Finset F,
    (∀ g ∈ M, x ∈ D g) ∧ (∀ g ∈ M, ∀ h ∈ M, g ≠ h → separate g h) ∧
    ∀ e ∈ B, x ∈ L e → ∃ g ∈ M, touch e g)

/-- If none of the eligible recolourings works then all demanded
    extra colours occur simultaneously outside B at the same star. -/
theorem jointDemand
    (A : Finset C) (B : Finset E) (L : E → Finset C) (D : F → Finset C)
    (separate : F → F → Prop) (touch : E → F → Prop)
    (t : E → C) (r : F → C)
    (eligible : ∀ e ∈ B, t e ∈ A)
    (lists : ∀ g, r g ∈ D g)
    (proper : ∀ g h, g ≠ h → r g = r h → separate g h)
    (blocked : ∀ e ∈ B, ∀ x ∈ L e, x ∉ A → x ∉ univ.image t →
        ∃ g, touch e g ∧ r g = x) :
    need A B L D separate touch ⊆ (univ \ B).image t := by
  intro x hx
  obtain ⟨hA,hn⟩ := (mem_filter.mp hx).2
  by_cases ht : x ∈ univ.image t
  · obtain ⟨e,he,hv⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨e,mem_sdiff.mpr
      ⟨he,fun hb => hA (hv ▸ eligible e hb)⟩,hv⟩
  · exfalso
    apply hn
    refine ⟨univ.filter (fun g => r g = x),?_,?_,?_⟩
    · intro g hg
      exact (mem_filter.mp hg).2 ▸ lists g
    · intro g hg h hh hne
      exact proper g h hne ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
    · intro e he hx'
      obtain ⟨g,hit,eq⟩ := blocked e he x hx' hA ht
      exact ⟨g,mem_filter.mpr ⟨mem_univ _,eq⟩,hit⟩

/-- A is a short list, U the colours used at its far endpoint, P the
    forced extra colours. W is *the same set* for all arms in the circuit.
    The inequality and equality outputs are (6) and (7). -/
theorem tightSpace (A U W P : Finset C) (k s m p : ℕ)
    (ha : A.card + 1 = k) (hu : U.card = m) (hw : W.card + 1 = s)
    (remaining : A \ U ⊆ W) (extra : P ⊆ U \ A) (lower : p ≤ P.card) :
    k + p ≤ m + s ∧ (k + p = m + s → A \ U = W ∧ U \ A = P) := by
  have a := card_sdiff_add_card_inter A U
  have b := card_sdiff_add_card_inter U A
  rw [inter_comm U A] at b
  have c := card_le_card remaining
  have d := card_le_card extra
  refine ⟨by omega,?_⟩
  intro eq
  exact ⟨eq_of_subset_of_card_le remaining (by omega),
    (eq_of_subset_of_card_le extra (by omega)).symm⟩
end StarCapacity

section Common
variable {I : Type} [DecidableEq I]

/-- Tightness is not needed for a per-arm lower bound. -/
theorem localFloor (A U W P : Finset C) (k m p : ℕ)
    (ha : A.card + 1 = k) (hu : U.card = m)
    (remaining : A \ U ⊆ W) (extra : P ⊆ U \ A) (lower : p ≤ P.card) :
    k + p ≤ m + 1 + (W ∩ A).card := by
  have a := card_sdiff_add_card_inter A U
  have b := card_sdiff_add_card_inter U A
  rw [inter_comm U A] at b
  have sub : A \ U ⊆ W ∩ A :=
    fun _ h => mem_inter.mpr ⟨remaining h,(mem_sdiff.mp h).1⟩
  have c := card_le_card sub
  have d := card_le_card extra
  omega

/-- W is an exact union of remaining colours in a minimal Hall obstruction.
    Even after the original lists replace the remaining sets, each nonempty
    family of W colours must touch strictly more arms than its size. -/
theorem strongHall (R A : I → Finset C) (S : Finset I)
    (sub : ∀ i ∈ S, R i ⊆ A i)
    (defect : (S.biUnion R).card + 1 = S.card)
    (least : ∀ T : Finset I, (T.biUnion R).card < T.card → S ⊆ T) :
    ∀ Y ⊆ S.biUnion R, Y.Nonempty →
      Y.card + 1 ≤ (S.filter (fun i => ∃ c ∈ Y, c ∈ A i)).card := by
  intro Y hy hn
  let U := S.filter (fun i => ∃ c ∈ Y, c ∈ A i)
  have us : U ⊆ S := filter_subset _ _
  obtain ⟨c,hc⟩ := hn
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp (hy hc)
  have iu : i ∈ U := mem_filter.mpr ⟨hi,c,hc,sub i hi hr⟩
  have le : (S \ U).card ≤ ((S \ U).biUnion R).card := by
    by_contra h
    exact (mem_sdiff.mp (least _ (lt_of_not_ge h) hi)).2 iu
  have inc : (S \ U).biUnion R ⊆ S.biUnion R \ Y := by
    intro a h
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
    obtain ⟨hs,hno⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hs,ha⟩,
      fun hY => hno (mem_filter.mpr ⟨hs,a,hY,sub j hs ha⟩)⟩
  have L := le.trans (card_le_card inc)
  have he := card_sdiff_add_card_inter S U
  rw [inter_eq_right.mpr us] at he
  have hw := card_sdiff_add_card_inter (S.biUnion R) Y
  rw [inter_eq_right.mpr hy] at hw
  change Y.card + 1 ≤ U.card
  omega
end Common

#print axioms LECC.StarScreen.reserve_iff
#print axioms LECC.StarScreen.simultaneous_iff
#print axioms LECC.StarScreen.screen_iff
#print axioms LECC.StarScreen.pair_iff
#print axioms LECC.StarScreen.forcedFull
#print axioms LECC.StarScreen.oneHole

#print axioms LECC.StarScreen.almostFull
#print axioms LECC.StarScreen.prevent_iff
#print axioms LECC.StarScreen.jointDemand
#print axioms LECC.StarScreen.tightSpace
#print axioms LECC.StarScreen.localFloor
#print axioms LECC.StarScreen.strongHall

end LECC.StarScreen
