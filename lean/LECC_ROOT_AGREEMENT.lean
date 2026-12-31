import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card

/- Local statements used in LECC_ROOT_AGREEMENT.md.
   Restrict to the edges still free to change, after removing colours
   already used by the common exterior. Equality of block indices is
   required only for adjacent edges sharing an available colour. -/
namespace LECC.Agreement
open Finset
open scoped Classical

variable {I E C K : Type}

structure Model (I E C K : Type) where
  B : E → Finset C
  adj : E → E → Prop
  block : E → K
  sees : I → E → Prop
  together : ∀ {e f c}, adj e f → c ∈ B e → c ∈ B f → block e = block f

variable (G : Model I E C K) (r : I → C)

def Legal (x : E → C) : Prop :=
  (∀ e, x e ∈ G.B e) ∧ ∀ ⦃e f⦄, G.adj e f → x e ≠ x f

def Serves (i : I) (x : E → C) : Prop :=
  ∀ e, G.sees i e → x e ≠ r i

def Active (b : K) (i : I) : Prop :=
  ∃ e, G.block e = b ∧ G.sees i e ∧ r i ∈ G.B e

def Many (b : K) : Prop :=
  ∃ i j, i ≠ j ∧ Active G r b i ∧ Active G r b j

def Ready (b : K) : Prop :=
  ∃ x, Legal G x ∧ ∀ i e, G.block e = b → G.sees i e → x e ≠ r i

/-- Arbitrary blockwise splicing, including blocks that share vertices. -/
theorem splice (s : K → E → C) (ok : ∀ b, Legal G (s b)) :
    Legal G (fun e => s (G.block e) e) := by
  refine ⟨fun e => (ok _).1 e,?_⟩
  intro e f link eq
  change s (G.block e) e = s (G.block f) f at eq
  have ef := G.together link ((ok (G.block e)).1 e) (eq.symm ▸ (ok (G.block f)).1 f :
      s (G.block e) e ∈ G.B f)
  rw [ef] at eq
  exact (ok (G.block f)).2 link eq

theorem oneIsEnough [Nonempty I] (x : I → E → C)
    (ok : ∀ i, Legal G (x i)) (srv : ∀ i, Serves G r i (x i)) (b : K)
    (few : ¬Many G r b) : Ready G r b := by
  by_cases active : ∃ i, Active G r b i
  · obtain ⟨i,hi⟩ := active
    refine ⟨x i,ok i,?_⟩
    intro j e he sj eq
    have hj : Active G r b j := ⟨e,he,sj,eq ▸ (ok i).1 e⟩
    by_cases ne : i = j
    · subst j; exact srv i e sj eq
    · exact few ⟨i,j,ne,hi,hj⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨x i,ok i,?_⟩
    intro j e he sj eq
    exact active ⟨j,e,he,sj,eq ▸ (ok i).1 e⟩

/-- Can defer all disagreements to blocks that cannot yet be fixed. -/
theorem agreeOnReady [Nonempty I] (x : I → E → C)
    (ok : ∀ i, Legal G (x i)) (srv : ∀ i, Serves G r i (x i)) :
    ∃ y : I → E → C, (∀ i, Legal G (y i) ∧ Serves G r i (y i)) ∧
      ∀ e, Ready G r (G.block e) → ∀ i j, y i e = y j e := by
  classical
  have can (b : K) : ∃ z : E → C, Legal G z ∧
      (Ready G r b → ∀ i e, G.block e = b → G.sees i e → z e ≠ r i) := by
    by_cases h : Ready G r b
    · obtain ⟨z,hz,sz⟩ := h
      exact ⟨z,hz,fun _ => sz⟩
    · obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨x i,ok i,fun h' => (h h').elim⟩
  choose z good guard using can
  let s (i : I) (b : K) := if Ready G r b then z b else x i
  refine ⟨fun i e => s i (G.block e) e,?_,?_⟩
  · intro i
    constructor
    · apply splice G (s i)
      intro b
      unfold s
      split
      · exact good b
      · exact ok i
    · intro e he
      by_cases h : Ready G r (G.block e)
      · simpa [s,h] using guard (G.block e) h i e rfl he
      · simpa [s,h] using srv i e he
  · intro e h i j
    simp [s,h]

theorem delay [Nonempty I] (x : I → E → C)
    (ok : ∀ i, Legal G (x i)) (srv : ∀ i, Serves G r i (x i)) :
    ∃ y : I → E → C, (∀ i, Legal G (y i) ∧ Serves G r i (y i)) ∧
      ∀ e, ¬Many G r (G.block e) → ∀ i j, y i e = y j e := by
  obtain ⟨y,hy,h⟩ := agreeOnReady G r x ok srv
  exact ⟨y,hy,fun e few => h e (oneIsEnough G r x ok srv _ few)⟩

/-- If no block sees more than two requests, two witnesses suffice. -/
theorem twoCopies (x : I → E → C)
    (ok : ∀ i, Legal G (x i)) (srv : ∀ i, Serves G r i (x i))
    (clique : ∀ i e f, G.sees i e → G.sees i f → e ≠ f → G.adj e f)
    (two : ∀ b, ∃ i j, ∀ l, Active G r b l → l = i ∨ l = j) :
    ∃ y z : E → C, Legal G y ∧ Legal G z ∧ (∀ i, Serves G r i y ∨ Serves G r i z) ∧
      ∀ e, ¬Many G r (G.block e) → y e = z e := by
  have assign (b : K) : ∃ i j, (∀ l, Active G r b l → l = i ∨ l = j) ∧
      (¬ Many G r b → i = j) := by
    obtain ⟨i,j,h⟩ := two b
    by_cases m : Many G r b
    · exact ⟨i,j,h,fun n => (n m).elim⟩
    by_cases ex : ∃ t, Active G r b t
    · obtain ⟨t,ht⟩ := ex
      refine ⟨t,t,?_,fun _ => rfl⟩
      intro l hl
      left
      by_contra ne
      exact m ⟨l,t,ne,hl,ht⟩
    · exact ⟨i,i,fun l hl => (ex ⟨l,hl⟩).elim,fun _ => rfl⟩
  choose a b cover same using assign
  let make (p : K → I) := fun e => x (p (G.block e)) e
  have good (p : K → I) : Legal G (make p) :=
    splice G (fun t => x (p t)) (fun t => ok (p t))
  have serve (i : I) (p : K → I) (h : ∀ t, Active G r t i → i = p t) :
      Serves G r i (make p) := by
    intro e he eq
    have active : Active G r (G.block e) i := ⟨e,rfl,he,eq ▸ (good p).1 e⟩
    unfold make at eq
    rw [← h _ active] at eq
    exact srv i e he eq
  refine ⟨make a,make b,good a,good b,?_,?_⟩
  · intro i
    by_cases h : ∃ t, Active G r t i
    · obtain ⟨t,ht⟩ := h
      have unique (u : K) (hu : Active G r u i) : t = u := by
        obtain ⟨e,he,se,ce⟩ := ht
        obtain ⟨f,hf,sf,cf⟩ := hu
        have ef : G.block e = G.block f := by
          by_cases ne : e = f
          · rw [ne]
          · exact G.together (clique i e f se sf ne) ce cf
        exact he.symm.trans (ef.trans hf)
      rcases cover t i ht with ha|hb
      · left; exact serve i a (fun u hu => (unique u hu) ▸ ha)
      · right; exact serve i b (fun u hu => (unique u hu) ▸ hb)
    · left; exact serve i a (fun t ht => (h ⟨t,ht⟩).elim)
  · intro e h
    unfold make
    rw [same _ h]

section Deficit
variable [Fintype I] [DecidableEq I] [DecidableEq C]

/-- If every full system of representatives uses at least two choices
    outside V, a Hall deficit of two exists, provided every S is large. -/
theorem twoLost (S V : I → Finset C)
    (sub : ∀ i, V i ⊆ S i)
    (wide : ∀ i, Fintype.card I ≤ (S i).card)
    (always : ∀ z : I → C, Function.Injective z → (∀ i, z i ∈ S i) →
      ∃ i j, i ≠ j ∧ z i ∉ V i ∧ z j ∉ V j) :
    ∃ J : Finset I, (J.biUnion V).card + 2 ≤ J.card := by
  classical
  by_contra h
  push_neg at h
  let W (i : I) : Finset (C ⊕ Unit) := insert (.inr ()) ((V i).image Sum.inl)
  have hall (J : Finset I) : J.card ≤ (J.biUnion W).card := by
    by_cases j : J.Nonempty
    · obtain ⟨i,hi⟩ := j
      let Z : Finset (C ⊕ Unit) := (J.biUnion V).image Sum.inl
      have inc : insert (Sum.inr ()) Z ⊆ J.biUnion W := by
        intro t ht
        rcases mem_insert.mp ht with a|b
        · subst t
          exact mem_biUnion.mpr ⟨i,hi,mem_insert_self _ _⟩
        · obtain ⟨c,hc,rfl⟩ := mem_image.mp b
          obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hc
          exact mem_biUnion.mpr ⟨u,hu,mem_insert_of_mem (mem_image.mpr ⟨c,hv,rfl⟩)⟩
      have le := card_le_card inc
      have nn : (Sum.inr () : C ⊕ Unit) ∉ Z := by simp [Z]
      rw [card_insert_of_not_mem nn] at le
      have eq : Z.card = (J.biUnion V).card := card_image_of_injective _ Sum.inl_injective
      have := h J
      omega
    · rw [not_nonempty_iff_eq_empty.mp j]
      simp
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' W).mp hall
  have old (i : I) (hi : f i ≠ Sum.inr ()) : ∃ c ∈ V i, Sum.inl c = f i :=
    mem_image.mp ((mem_insert.mp (mem i)).resolve_left hi)
  have value (i : I) : ∃ c ∈ S i, (f i ≠ Sum.inr () → c ∈ V i ∧ Sum.inl c = f i) := by
    by_cases hi : f i = Sum.inr ()
    · have hi' := (show 0 < Fintype.card I from Fintype.card_pos_iff.mpr ⟨i⟩).trans_le (wide i)
      obtain ⟨c,hc⟩ := card_pos.mp hi'
      exact ⟨c,hc,fun t => (t hi).elim⟩
    · obtain ⟨c,hc,he⟩ := old i hi
      exact ⟨c,sub i hc,fun _ => ⟨hc,he⟩⟩
  choose a ha hold using value
  have injOn (i j : I) (hi : f i ≠ Sum.inr ()) (hj : f j ≠ Sum.inr ())
      (eq : a i = a j) : i = j := by
    apply inj
    rw [← (hold i hi).2,← (hold j hj).2,eq]
  by_cases dummy : ∃ i, f i = Sum.inr ()
  · obtain ⟨i,hi⟩ := dummy
    have noti (l : I) (ne : l ≠ i) : f l ≠ Sum.inr () :=
      fun eq => ne (inj (eq.trans hi.symm))
    have lt : ((univ.erase i).image a).card < (S i).card :=
      card_image_le.trans_lt ((card_lt_univ_of_not_mem (not_mem_erase i univ)).trans_le (wide i))
    have fresh : ∃ c ∈ S i, c ∉ (univ.erase i).image a := by
      by_contra hh
      push_neg at hh
      exact (not_le.mpr lt) (card_le_card hh)
    obtain ⟨c,hc,unused⟩ := fresh
    let z := Function.update a i c
    have neq (l : I) (ne : l ≠ i) : a l ≠ c :=
      fun eq => unused (mem_image.mpr ⟨l,mem_erase.mpr ⟨ne,mem_univ _⟩,eq⟩)
    have zi : Function.Injective z := by
      intro u v eq
      by_cases hu : u = i <;> by_cases hv : v = i
      · exact hu.trans hv.symm
      · exact (neq v hv (by simpa [z,hu,hv] using eq.symm)).elim
      · exact (neq u hu (by simpa [z,hu,hv] using eq)).elim
      · exact injOn u v (noti _ hu) (noti _ hv) (by simpa [z,hu,hv] using eq)
    have zs (j : I) : z j ∈ S j := by
      by_cases hj : j = i
      · simpa [z,hj] using hc
      · simpa [z,hj] using ha j
    have only (j : I) (hj : z j ∉ V j) : j = i := by
      by_contra ne
      exact hj (by simpa [z,ne] using (hold j (noti j ne)).1)
    obtain ⟨u,v,ne,hu,hv⟩ := always z zi zs
    exact ne ((only u hu).trans (only v hv).symm)
  · have ne (i : I) : f i ≠ Sum.inr () := fun he => dummy ⟨i,he⟩
    have ai : Function.Injective a := fun _ _ eq => injOn _ _ (ne _) (ne _) eq
    obtain ⟨i,_,_,hi,_⟩ := always a ai ha
    exact hi (hold i (ne i)).1
end Deficit
end LECC.Agreement

#print axioms LECC.Agreement.splice
#print axioms LECC.Agreement.oneIsEnough
#print axioms LECC.Agreement.agreeOnReady
#print axioms LECC.Agreement.delay
#print axioms LECC.Agreement.twoCopies
#print axioms LECC.Agreement.twoLost
