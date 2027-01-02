import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card

/- An alternative proof of the local rigidity in LECC_ROOT_UNIQUE.md.
   D contains all extendable colours of each child. Matchings need not
   be known in advance, and the two requested colours need not admit
   a second ordering. No assertion about arbitrary graphs is assumed. -/
namespace LECC.Single
open Finset
open scoped Classical

variable {I C : Type} [DecidableEq I] [DecidableEq C]
variable {D : I → Finset C} {a b y : I → C} {c : C}

def MatchAt (D : I → Finset C) (c : C) (x : I → C) : Prop :=
  Function.Injective x ∧ ∀ i, x i ∈ D i ∧ x i ≠ c

def Sealed (D : I → Finset C) (b : I → C) (c : C) : Prop :=
  ∀ x, MatchAt D c x → ∀ i, x i ≠ b i

def Tight (D : I → Finset C) (a : I → C) (c : C) (S : Finset I) : Prop :=
  ∀ t ∈ S, ∀ z ∈ D t, z = c ∨ z ∈ S.image a

omit [DecidableEq I] in
theorem sameImage {S : Finset I} (h : Tight D a c S)
    (ha : MatchAt D c a) (hy : MatchAt D c y) :
    S.image y = S.image a := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun t ht => (h t ht _ (hy.2 t).1).resolve_left (hy.2 t).2
  · rw [card_image_of_injective _ ha.1,card_image_of_injective _ hy.1]

/-- A forbidden old colour has a Hall witness which omits its position. -/
theorem witness [Finite I] (ha : MatchAt D c a) (hb : ∀ i, b i ∈ D i)
    (rigid : Sealed D b c) (i : I) :
    ∃ S, i ∉ S ∧ Tight D a c S ∧ (b i = c ∨ b i ∈ S.image a) := by
  by_cases eq : b i = c
  · exact ⟨∅,not_mem_empty _,by simp [Tight],Or.inl eq⟩
  let P (t : I) := if t = i then ({b i} : Finset C) else (D t).erase c
  have lose : ¬ ∀ S : Finset I, S.card ≤ (S.biUnion P).card := by
    intro ok
    obtain ⟨x,inj,hx⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp ok
    have xi : x i = b i := by simpa [P] using hx i
    apply rigid x ⟨inj,?_⟩ i xi
    intro t
    by_cases ti : t = i
    · rw [ti,xi]; exact ⟨hb i,eq⟩
    · have e : x t ∈ (D t).erase c := by simpa [P,ti] using hx t
      exact (mem_erase.mp e).symm
  push_neg at lose
  obtain ⟨U,loss⟩ := lose
  let S := U.erase i
  have sub : S.image a ⊆ U.biUnion P := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨ti,tu⟩ := mem_erase.mp ht
    exact mem_biUnion.mpr ⟨t,tu,by
      simpa [P,ti] using (mem_erase.mpr (ha.2 t).symm : a t ∈ (D t).erase c)⟩
  have size := card_le_card sub
  rw [card_image_of_injective _ ha.1] at size
  have iu : i ∈ U := by
    by_contra n
    simp [S,erase_eq_of_not_mem n] at size
    omega
  have card : S.card = U.card - 1 := card_erase_of_mem iu
  have exactU : S.image a = U.biUnion P := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ ha.1]; omega)
  refine ⟨S,not_mem_erase _ _,?_,Or.inr ?_⟩
  · intro t ht z hz
    obtain ⟨ti,tu⟩ := mem_erase.mp ht
    by_cases zc : z = c
    · exact Or.inl zc
    · right
      rw [exactU]
      exact mem_biUnion.mpr ⟨t,tu,by
        simpa [P,ti] using (mem_erase.mpr ⟨zc,hz⟩ : z ∈ (D t).erase c)⟩
  · rw [exactU]; exact mem_biUnion.mpr ⟨i,iu,by simp [P]⟩

omit [DecidableEq I] in
theorem sameSide {S : Finset I} (h : Tight D a c S)
    (ha : MatchAt D c a) (hy : MatchAt D c y)
    {i j : I} (e : a i = y j) : i ∈ S ↔ j ∈ S := by
  have t := sameImage h ha hy
  constructor
  · intro hi
    have hj : y j ∈ S.image y := by rw [t,← e]; exact mem_image_of_mem _ hi
    obtain ⟨l,hl,el⟩ := mem_image.mp hj
    exact hy.1 el ▸ hl
  · intro hj
    have hi : a i ∈ S.image a := by rw [← t,e]; exact mem_image_of_mem _ hj
    obtain ⟨l,hl,el⟩ := mem_image.mp hi
    exact ha.1 el ▸ hl

/-- If a colour occurs in two left matchings, its position is the same.
    The union of the two Hall witnesses would otherwise need two more
    distinct old colours, while it can hold at most one. -/
theorem samePosition [Finite I] (ha : MatchAt D c a) (hy : MatchAt D c y)
    (inj : Function.Injective b) (hb : ∀ i, b i ∈ D i)
    (rigid : Sealed D b c) {i j : I} (e : a i = y j) : i = j := by
  by_contra ij
  obtain ⟨S,ni,hs,vs⟩ := witness ha hb rigid i
  obtain ⟨T,nj,ht,vt⟩ := witness ha hb rigid j
  have nti : i ∉ T := fun hi => nj ((sameSide ht ha hy e).mp hi)
  have nsj : j ∉ S := fun hj => ni ((sameSide hs ha hy e).mpr hj)
  let U := S ∪ T
  have ui : i ∉ U := by simp [U,ni,nti]
  have uj : j ∉ U := by simp [U,nj,nsj]
  have su : S.image a ⊆ U.image a := image_subset_image subset_union_left
  have tu : T.image a ⊆ U.image a := image_subset_image subset_union_right
  have sub : (insert i (insert j U)).image b ⊆ insert c (U.image a) := by
    apply image_subset_iff.mpr
    intro t h
    simp only [mem_insert, U, mem_union] at h
    apply mem_insert.mpr
    rcases h with rfl|rfl|ins|int
    · exact vs.imp id (fun m => su m)
    · exact vt.imp id (fun m => tu m)
    · exact (hs t ins _ (hb t)).imp id (fun m => su m)
    · exact (ht t int _ (hb t)).imp id (fun m => tu m)
  have n : i ∉ insert j U := by simp [ij,ui]
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj,card_insert_of_not_mem n,
    card_insert_of_not_mem uj] at bound
  have hi := card_insert_le c (U.image a)
  rw [card_image_of_injective _ ha.1] at hi
  omega

/-- For a changed coordinate of a left matching, neither its new nor
    its previous colour occurs anywhere in the opposite matching. -/
theorem outside [Finite I] (ha : MatchAt D c a) (hy : MatchAt D c y)
    (inj : Function.Injective b) (hb : ∀ i, b i ∈ D i)
    (rigid : Sealed D b c) {i : I} (diff : a i ≠ y i) :
    ∀ t, a i ≠ b t := by
  intro t eq
  obtain ⟨S,_,hs,v⟩ := witness ha hb rigid t
  have m := v.resolve_left (fun e => (ha.2 i).2 (eq.trans e))
  rw [← sameImage hs ha hy,← eq] at m
  obtain ⟨j,_,e⟩ := mem_image.mp m
  have ji := samePosition ha hy inj hb rigid e.symm
  subst j
  exact diff e.symm

/-- A vertex with at least one child uniquely fixes the incoming
    colour over all left witnesses. -/
theorem incoming [Finite I] [Nonempty I]
    (ha : MatchAt D c a) (inj : Function.Injective b) (hb : ∀ i, b i ∈ D i)
    (rigid : Sealed D b c) {z : C} (other : Sealed D b z) : z = c := by
  by_contra ne
  have hit : ∃ i, b i = z := by
    by_contra no
    push_neg at no
    obtain ⟨i⟩ := ‹Nonempty I›
    exact other b ⟨inj,fun t => ⟨hb t,no t⟩⟩ i rfl
  obtain ⟨i,rfl⟩ := hit
  obtain ⟨S,ni,hs,w⟩ := witness ha hb rigid i
  obtain ⟨j,hj,ej⟩ := mem_image.mp (w.resolve_left ne)
  let x := fun t => if t ∈ S then b t else a t
  have no (r t : I) (hr : r ∈ S) (ht : t ∉ S) : b r ≠ a t := by
    intro e
    rcases hs r hr _ (hb r) with eq|mem
    · exact (ha.2 t).2 (e.symm.trans eq)
    · obtain ⟨u,hu,eu⟩ := mem_image.mp mem
      exact ht (ha.1 (eu.trans e) ▸ hu)
  have xi : Function.Injective x := by
    intro r t eq
    by_cases hr : r ∈ S <;> by_cases ht : t ∈ S
    · exact inj (by simpa [x,hr,ht] using eq)
    · exact (no r t hr ht (by simpa [x,hr,ht] using eq)).elim
    · exact (no t r ht hr (by simpa [x,hr,ht] using eq.symm)).elim
    · exact ha.1 (by simpa [x,hr,ht] using eq)
  apply other x ⟨xi,?_⟩ j (by simp [x,hj])
  intro t
  by_cases ht : t ∈ S
  · simp only [x,if_pos ht]
    exact ⟨hb t,fun e => ni (inj e ▸ ht)⟩
  · simp only [x,if_neg ht]
    exact ⟨(ha.2 t).1,fun e => ht (ha.1 (ej.trans e.symm) ▸ hj)⟩

/-- For each child, either its far end is internal and thus its
    colour is fixed by incoming, or it is an ordinary leaf. A leaf
    colour absent from b must equal the colour of the incoming edge
    on the right, since otherwise it could be copied to the right. -/
theorem forced [Finite I]
    (ha : MatchAt D c a) (hy : MatchAt D c y)
    (inj : Function.Injective b) (hb : ∀ i, b i ∈ D i)
    (rigid : Sealed D b c) (right : C)
    (endpoints : ∀ i, a i = y i ∨
      ((∀ t, a i ≠ b t) → a i = right) ∧
      ((∀ t, y i ≠ b t) → y i = right)) :
    a = y := by
  funext i
  by_contra err
  obtain ⟨first,second⟩ := (endpoints i).resolve_left err
  exact err ((first (outside ha hy inj hb rigid err)).trans
    (second (outside hy ha inj hb rigid (Ne.symm err))).symm)

/-- A rooted decomposition, indexed by the incoming edge. J e gives
    the positions of its children. The menus are branch projections,
    computed without imposing the left or right request. -/
structure Shape (E C : Type) where
  J : E → Type
  child : ∀ e, J e → E
  menu : ∀ e, J e → Finset C

namespace Shape
variable {E : Type} (P : Shape E C)

def row (x : E → C) (e : E) (i : P.J e) := x (P.child e i)

def Good (x : E → C) : Prop :=
  ∀ e, MatchAt (P.menu e) (x e) (P.row x e)

/-- This interface is satisfied by rooting the augmented tree at g.
    Left changes may replace whole child branches. Right changes
    are needed only on an ordinary leaf, never at the pinned leaf h. -/
structure Interface (g h : E) (L R : (E → C) → Prop) : Prop where
  covered : ∀ f, f = g ∨ ∃ e i, P.child e i = f
  leftGood : ∀ x, L x → P.Good x
  rightGood : ∀ x, R x → P.Good x
  split : ∀ x y, L x → R y → ∀ f, x f ≠ y f
  terminals : ∀ x y, L x → L y → x g = y g ∧ x h = y h
  plug : ∀ x, L x → ∀ e z, MatchAt (P.menu e) (x e) z →
    ∃ y, L y ∧ ∀ i, P.row y e i = z i
  leaf : ∀ y, R y → ∀ e i, P.child e i ≠ h → ¬Nonempty (P.J (P.child e i)) →
    ∀ z ∈ P.menu e i, z ≠ y e → (∀ t, z ≠ P.row y e t) →
    ∃ y', R y' ∧ y' (P.child e i) = z

variable {P} {g h : E} {L R : (E → C) → Prop}
omit [DecidableEq C] in
theorem sealedAt (q : P.Interface g h L R)
    {x b : E → C} (hx : L x) (hb : R b) (e : E) :
    Sealed (P.menu e) (P.row b e) (x e) := by
  intro row' good i same
  obtain ⟨y,hy,eq⟩ := q.plug _ hx e row' good
  exact q.split _ _ hy hb (P.child e i) ((eq i).trans same)

theorem uniqueSide (finite : ∀ e, Finite (P.J e)) (q : P.Interface g h L R)
    {x y b : E → C} (hx : L x) (hy : L y) (hb : R b) : x = y := by
  classical
  have eq (e : E) (ne : Nonempty (P.J e)) : x e = y e := by
    haveI := finite e
    haveI := ne
    have r := q.rightGood _ hb e
    exact incoming (q.leftGood _ hy e) r.1 (fun i => (r.2 i).1)
      (sealedAt q hy hb e) (sealedAt q hx hb e)
  funext f
  rcases q.covered f with rfl|⟨e,i,rfl⟩
  · exact (q.terminals _ _ hx hy).1
  haveI := finite e
  have left := q.leftGood _ hx e
  have left' := q.leftGood _ hy e
  rw [← eq e ⟨i⟩] at left'
  have right := q.rightGood _ hb e
  suffices v : P.row x e = P.row y e from congrFun v i
  apply forced left left' right.1 (fun t => (right.2 t).1)
    (sealedAt q hx hb e) (b e)
  intro j
  by_cases endp : P.child e j = h
  · left; simp only [row,endp]; exact (q.terminals _ _ hx hy).2
  by_cases more : Nonempty (P.J (P.child e j))
  · exact Or.inl (eq _ more)
  right
  have finalEq (w : E → C) (hw : L w)
      (outside : ∀ t, P.row w e j ≠ P.row b e t) : P.row w e j = b e := by
    by_contra diff
    obtain ⟨v,hv,ev⟩ := q.leaf b hb e j endp more _ ((q.leftGood _ hw e).2 j).1
      diff outside
    exact q.split _ _ hw hv _ ev.symm
  exact ⟨finalEq x hx,finalEq y hy⟩
end Shape
end LECC.Single

#print axioms LECC.Single.sameImage
#print axioms LECC.Single.witness
#print axioms LECC.Single.sameSide
#print axioms LECC.Single.samePosition
#print axioms LECC.Single.outside
#print axioms LECC.Single.incoming
#print axioms LECC.Single.forced
#print axioms LECC.Single.Shape.sealedAt
#print axioms LECC.Single.Shape.uniqueSide
