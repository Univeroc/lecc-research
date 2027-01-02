import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card

/- Local arguments for LECC_ROOT_BRANCHES.md.
   I indexes incident branches, C the actual colours. The realization
   of the local hypotheses by a minimum pair on a tree is in the text. -/
namespace LECC.Branches
open Finset
open scoped Classical
variable {I C : Type} [DecidableEq I] [DecidableEq C]

section OneSpare
variable (D : I → Finset C)

def Spare (b : C) : Prop :=
  ∀ S : Finset I, S.card ≤ (S.biUnion D).card ∧
    (b ∈ S.biUnion D → S.card < (S.biUnion D).card)

def Linked (a b : C) : Prop :=
  a = b ∨ ∃ S : Finset I, (S.biUnion D).card = S.card + 1 ∧
    a ∈ S.biUnion D ∧ b ∈ S.biUnion D

/-- The missing term in plain submodularity matters if the middle
    colour occurs in both neighbourhoods but not on their intersection. -/
theorem linked_trans {a b c : C} (middle : Spare D b)
    (h : Linked D a b) (k : Linked D b c) : Linked D a c := by
  rcases h with rfl|⟨S,hs,ha,hb⟩
  · exact k
  rcases k with rfl|⟨T,ht,htb,hc⟩
  · exact Or.inr ⟨S,hs,ha,hb⟩
  have left : S.biUnion D ⊆ (S ∪ T).biUnion D :=
    biUnion_subset_biUnion_of_subset_left D subset_union_left
  have right : T.biUnion D ⊆ (S ∪ T).biUnion D :=
    biUnion_subset_biUnion_of_subset_left D subset_union_right
  have lo := (middle (S ∪ T)).2 (left hb)
  have inc : (S ∩ T).biUnion D ⊆ (S.biUnion D ∩ T.biUnion D) := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨u,(mem_inter.mp hu).1,hx⟩,
      mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩⟩
  have gap : (S ∩ T).card < (S.biUnion D ∩ T.biUnion D).card := by
    by_cases hbi : b ∈ (S ∩ T).biUnion D
    · exact lt_of_lt_of_le ((middle _).2 hbi) (card_le_card inc)
    · have hlt := card_lt_card ((ssubset_iff_of_subset inc).mpr
        ⟨b,mem_inter.mpr ⟨hb,htb⟩,hbi⟩)
      exact lt_of_le_of_lt (middle _).1 hlt
  have sub : (S ∪ T).biUnion D ⊆ (S.biUnion D ∪ T.biUnion D) := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hu with uS|uT
    · exact mem_union_left _ (mem_biUnion.mpr ⟨u,uS,hx⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u,uT,hx⟩)
  have hi := card_le_card sub
  have h1 := card_union_add_card_inter S T
  have h2 := card_union_add_card_inter (S.biUnion D) (T.biUnion D)
  exact Or.inr ⟨S ∪ T,by omega,left ha,right hc⟩
end OneSpare

section TwoLabels
variable {T : I → Finset C} {lab : I → C → Bool} {a b : I → C}

def Uniform (T : I → Finset C) (lab : I → C → Bool) : Prop :=
  ∀ x : I → C, Function.Injective x → (∀ i, x i ∈ T i) →
    ∀ i j, lab i (x i) = lab j (x j)

def Choice (T : I → Finset C) (lab : I → C → Bool)
    (a : I → C) (tag : Bool) : Prop :=
  Function.Injective a ∧ ∀ i, a i ∈ T i ∧ lab i (a i) = tag

/-- A proper subset of the positions must have one spare colour
    among the two given injections. Otherwise it can be copied whole. -/
theorem strict_pairs (u : Uniform T lab)
    (ha : Choice T lab a false) (hb : Choice T lab b true)
    (S : Finset I) (inS : S.Nonempty) {j : I} (out : j ∉ S) :
    S.card < (S.biUnion fun i => ({a i,b i} : Finset C)).card := by
  by_contra h
  let R (i : I) : Finset C := {a i,b i}
  have eq : S.image b = S.biUnion R := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨i,hi,by simp [R]⟩
    · rw [card_image_of_injective _ hb.1]
      exact le_of_not_gt h
  have no (i t : I) (hi : i ∈ S) (ht : t ∉ S) : a i ≠ b t := by
    intro e
    have mem : b t ∈ S.image b := by
      rw [eq,← e]
      exact mem_biUnion.mpr ⟨i,hi,by simp [R]⟩
    obtain ⟨v,hv,hvt⟩ := mem_image.mp mem
    exact ht (hb.1 hvt ▸ hv)
  let x := fun i => if i ∈ S then a i else b i
  have good : Function.Injective x := by
    intro i t ht
    by_cases p : i ∈ S <;> by_cases q : t ∈ S
    · exact ha.1 (by simpa [x,p,q] using ht)
    · exact (no i t p q (by simpa [x,p,q] using ht)).elim
    · exact (no t i q p (by simpa [x,p,q] using ht.symm)).elim
    · exact hb.1 (by simpa [x,p,q] using ht)
  have mem (i : I) : x i ∈ T i := by
    by_cases p : i ∈ S
    · simpa [x,p] using (ha.2 i).1
    · simpa [x,p] using (hb.2 i).1
  obtain ⟨i,hi⟩ := inS
  have imposs := u x good mem i j
  simp [x,hi,out,(ha.2 i).2,(hb.2 j).2] at imposs

/-- At one specified position any colour is possible locally if the
    other positions may use their two witnessed colours. -/
theorem prescribe [Finite I] (u : Uniform T lab)
    (ha : Choice T lab a false) (hb : Choice T lab b true)
    (i : I) (z : C) :
    ∃ x : I → C, Function.Injective x ∧ x i = z ∧
      ∀ t, t ≠ i → x t = a t ∨ x t = b t := by
  let R (t : I) : Finset C := {a t,b t}
  let P (t : I) : Finset C := if t = i then {z} else R t
  have hall (S : Finset I) : S.card ≤ (S.biUnion P).card := by
    by_cases hi : i ∈ S
    · by_cases nn : (S.erase i).Nonempty
      · have sub : (S.erase i).biUnion R ⊆ S.biUnion P := by
          intro y hy
          obtain ⟨t,ht,hy⟩ := mem_biUnion.mp hy
          obtain ⟨ti,ts⟩ := mem_erase.mp ht
          exact mem_biUnion.mpr ⟨t,ts,by simpa [P,ti] using hy⟩
        have gap : (S.erase i).card < (S.biUnion P).card :=
          lt_of_lt_of_le (strict_pairs u ha hb _ nn (not_mem_erase i S)) (card_le_card sub)
        rw [card_erase_of_mem hi] at gap
        omega
      · have hz : z ∈ S.biUnion P := mem_biUnion.mpr ⟨i,hi,by simp [P]⟩
        have he := not_nonempty_iff_eq_empty.mp nn
        have one := congrArg Finset.card he
        rw [card_erase_of_mem hi,card_empty] at one
        have pos := card_pos.mpr ⟨z,hz⟩
        omega
    · have sub : S.image a ⊆ S.biUnion P := by
        intro y hy
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
        have ne : t ≠ i := fun et => hi (et ▸ ht)
        exact mem_biUnion.mpr ⟨t,ht,by simp [P,ne,R]⟩
      have le := card_le_card sub
      rwa [card_image_of_injective _ ha.1] at le
  obtain ⟨x,hx,mx⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp hall
  exact ⟨x,hx,by simpa [P] using mx i,fun t ne => by simpa [P,R,ne] using mx t⟩

omit [DecidableEq C] in
/-- Swapping a single coordinate of an injection to a different label
    would be possible unless the new colour is already used. -/
theorem occupied (u : Uniform T lab) {tag : Bool}
    (ha : Choice T lab a tag) {i j : I} (ne : j ≠ i)
    {z : C} (hz : z ∈ T i) (other : lab i z ≠ tag) :
    ∃ t, a t = z := by
  by_contra h
  push_neg at h
  let x := Function.update a i z
  have inj : Function.Injective x := by
    intro s t eq
    by_cases si : s = i <;> by_cases ti : t = i
    · exact si.trans ti.symm
    · exact (h t (by simpa [x,si,ti] using eq.symm)).elim
    · exact (h s (by simpa [x,si,ti] using eq)).elim
    · exact ha.1 (by simpa [x,si,ti] using eq)
  have mem (t : I) : x t ∈ T t := by
    by_cases ti : t = i
    · simpa [x,ti] using hz
    · simpa [x,ti] using (ha.2 t).1
  exact other (by simpa [x,ne,(ha.2 j).2] using u x inj mem i j)

/-- Every realizable colour at a non-leaf is one of the two witnesses.
    The argument includes arbitrary finite palettes, larger than degree. -/
theorem binary [Finite I] [Nontrivial I]
    (u : Uniform T lab) (ha : Choice T lab a false) (hb : Choice T lab b true)
    (i : I) : T i = {a i,b i} := by
  ext z
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hz
    obtain ⟨j,ji⟩ := exists_ne i
    obtain ⟨x,inj,xi,choices⟩ := prescribe u ha hb i z
    have mem (t : I) : x t ∈ T t := by
      by_cases ti : t = i
      · subst t; rwa [xi]
      · rcases choices t ti with eq|eq
        · rw [eq]; exact (ha.2 t).1
        · rw [eq]; exact (hb.2 t).1
    have uniform (t : I) : lab t (x t) = lab i z := by
      nth_rewrite 1 [← xi]
      exact u x inj mem t i
    cases labz : lab i z with
    | false =>
      left
      obtain ⟨s,hs⟩ := occupied u hb ji hz (by simp [labz])
      obtain ⟨l,ls⟩ := exists_ne s
      obtain ⟨t,ht⟩ := occupied u ha ls (hb.2 s).1 (by simp [(hb.2 s).2])
      by_cases ti : t = i
      · exact (ti ▸ ht.trans hs : a i = z).symm
      · rcases choices t ti with ht'|ht'
        · exact (ti (inj (ht'.trans (ht.trans (hs.trans xi.symm))))).elim
        · have err := uniform t
          simp [ht',labz,(hb.2 t).2] at err
    | true =>
      right
      obtain ⟨s,hs⟩ := occupied u ha ji hz (by simp [labz])
      obtain ⟨l,ls⟩ := exists_ne s
      obtain ⟨t,ht⟩ := occupied u hb ls (ha.2 s).1 (by simp [(ha.2 s).2])
      by_cases ti : t = i
      · exact (ti ▸ ht.trans hs : b i = z).symm
      · rcases choices t ti with ht'|ht'
        · have err := uniform t
          simp [ht',labz,(ha.2 t).2] at err
        · exact (ti (inj (ht'.trans (ht.trans (hs.trans xi.symm))))).elim
  · rintro (rfl|rfl)
    · exact (ha.2 i).1
    · exact (hb.2 i).1
end TwoLabels

section Rectangles
-- The type W is already restricted to the feasible middle values.
variable {W : Type} {P Q P' Q' P'' Q'' : Set W}

def Cut (P Q : Set W) : Prop :=
  (∃ w, w ∉ P) ∧ (∃ w, w ∉ Q) ∧ ∀ w, w ∈ P ∨ w ∈ Q

theorem partner (h : Cut P Q) (k : Cut P Q')
    (family : Q = Q' ∨ Disjoint Q Q') : Q = Q' := by
  obtain ⟨w,hw⟩ := h.1
  exact family.resolve_right (fun d => Set.disjoint_left.mp d
    ((h.2.2 w).resolve_left hw) ((k.2.2 w).resolve_left hw))

theorem complementary (h : Cut P Q) (k : Cut P' Q')
    (p : Disjoint P P') (q : Disjoint Q Q') :
    P' = Q ∧ P = Q' ∧ P' = Pᶜ := by
  have one : P' = Q := by
    ext w
    exact ⟨fun a => (h.2.2 w).resolve_left (fun b => Set.disjoint_left.mp p b a),
      fun a => (k.2.2 w).resolve_right (Set.disjoint_left.mp q a)⟩
  have two : P = Q' := by
    ext w
    exact ⟨fun a => (k.2.2 w).resolve_left (Set.disjoint_left.mp p a),
      fun a => (h.2.2 w).resolve_right (fun b => Set.disjoint_left.mp q b a)⟩
  refine ⟨one,two,?_⟩
  ext w
  exact ⟨fun a b => Set.disjoint_left.mp p b a,
    fun b => (show w ∈ Q from (h.2.2 w).resolve_left b) |> fun c => one.symm ▸ c⟩

/-- Once the first rectangle is disjoint from two others on both
    sides, those other rectangles have the same identifying sets. -/
theorem no_third (h : Cut P Q) (k : Cut P' Q') (l : Cut P'' Q'')
    (p1 : Disjoint P P') (q1 : Disjoint Q Q')
    (p2 : Disjoint P P'') (q2 : Disjoint Q Q'') :
    P' = P'' ∧ Q' = Q'' := by
  obtain ⟨a,b,_⟩ := complementary h k p1 q1
  obtain ⟨c,d,_⟩ := complementary h l p2 q2
  exact ⟨a.trans c.symm,b.symm.trans d⟩
end Rectangles

end LECC.Branches

#print axioms LECC.Branches.linked_trans
#print axioms LECC.Branches.strict_pairs
#print axioms LECC.Branches.prescribe
#print axioms LECC.Branches.occupied
#print axioms LECC.Branches.binary

#print axioms LECC.Branches.partner
#print axioms LECC.Branches.complementary
#print axioms LECC.Branches.no_third
