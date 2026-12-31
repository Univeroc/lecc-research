import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card

/- The internal clique has k edges; i and j are the two shorter arms.
   Only the two stated permissions on exterior colours are used.
   Graph reduction and the source of these permissions are in the paper. -/
namespace LECC.RootTriangle
open Finset
open scoped Classical

variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]

def trim (L : I → Finset C) (i j : I) (x y : C) (e : I) : Finset C :=
  ((if e = j then L e else (L e).erase x) |> fun U =>
    if e = i then U else U.erase y)

omit [Fintype I] in
theorem trim_mem {L : I → Finset C} {i j e : I} {x y c : C} :
    c ∈ trim L i j x y e ↔ c ∈ L e ∧ (e = j ∨ c ≠ x) ∧ (e = i ∨ c ≠ y) := by
  unfold trim
  split_ifs <;> simp_all [and_comm, and_left_comm, and_assoc]

variable (L : I → Finset C) (i j : I) (k : ℕ)
structure Shape : Prop where
  size : Fintype.card I = k
  three : 3 ≤ k
  diff : i ≠ j
  left : (L i).card + 1 = k
  right : (L j).card + 1 = k
  wide : ∀ e, e ≠ i → e ≠ j → (L e).card = k

variable {L i j k}

theorem oneMore (U : Finset C) (x : C) : U.card ≤ (U.erase x).card + 1 := by
  by_cases h : x ∈ U
  · exact (card_erase_add_one h).ge
  · rw [erase_eq_of_not_mem h]; omega

omit [Fintype I] in
theorem parts (L : I → Finset C) (i j : I) (x y : C) (ne : i ≠ j) :
    trim L i j x y i = (L i).erase x ∧ trim L i j x y j = (L j).erase y ∧
    ∀ e, e ≠ i → e ≠ j → trim L i j x y e = ((L e).erase x).erase y := by
  simp [trim,ne,ne.symm]
  intro e h h'
  simp [h,h']

theorem lower (G : Shape L i j k) (x y : C) (e : I) :
    k ≤ (trim L i j x y e).card + 2 := by
  obtain ⟨a,b,d⟩ := parts L i j x y G.diff
  by_cases hi : e = i
  · subst e
    rw [a, ← G.left]
    exact Nat.add_le_add_right (oneMore _ _) 1
  by_cases hj : e = j
  · subst e
    rw [b, ← G.right]
    exact Nat.add_le_add_right (oneMore _ _) 1
  rw [d e hi hj, ← G.wide e hi hj]
  have := oneMore (L e) x
  have := oneMore ((L e).erase x) y
  omega

omit [DecidableEq I] in
theorem inside (L : I → Finset C) (e : I) : L e ⊆ univ.biUnion L :=
  fun _ h => mem_biUnion.mpr ⟨e,mem_univ _,h⟩

omit [DecidableEq C] in
theorem middle (G : Shape L i j k) : ∃ e, e ≠ i ∧ e ≠ j := by
  by_contra h
  push_neg at h
  have sub : (univ : Finset I) ⊆ {i,j} := by
    intro e _
    by_cases he : e = i
    · simp [he]
    · simp [h e he]
  have u := card_le_card sub
  rw [card_univ,G.size,card_insert_of_not_mem (by simp [G.diff]),card_singleton] at u
  have := G.three
  omega

theorem fullSize (G : Shape L i j k) : k ≤ (univ.biUnion L).card := by
  obtain ⟨e,hi,hj⟩ := middle G
  exact (G.wide e hi hj) ▸ card_le_card (inside L e)

omit [Fintype I] [DecidableEq I] in
theorem exactOne {A U : Finset C} {x : C} (h : A.erase x = U)
    (ha : A.card + 1 = k) (hu : U.card + 2 = k) :
    x ∈ A ∧ x ∉ U ∧ A = insert x U := by
  have hx : x ∈ A := by
    by_contra he
    rw [erase_eq_of_not_mem he] at h
    rw [h] at ha
    omega
  rw [← h]
  exact ⟨hx,not_mem_erase _ _, (insert_erase hx).symm⟩

omit [Fintype I] [DecidableEq I] in
theorem exactTwo {A U : Finset C} {x y : C} (h : (A.erase x).erase y = U)
    (ha : A.card = k) (hu : U.card + 2 = k) :
    y ≠ x ∧ x ∉ U ∧ y ∉ U ∧ A = insert x (insert y U) := by
  have h1 := oneMore A x
  have h2 := oneMore (A.erase x) y
  rw [h] at h2
  have hy := exactOne h (k:=k) (by omega) hu
  have hx : x ∈ A := by
    by_contra he
    rw [erase_eq_of_not_mem he] at h2
    rw [erase_eq_of_not_mem he] at h
    omega
  have ny := (mem_erase.mp hy.1).1
  have nx : x ∉ U := by
    rw [← h]
    exact fun hh => not_mem_erase _ _ (mem_erase.mp hh).2
  exact ⟨ny,nx,hy.2.1,by rw [← hy.2.2,insert_erase hx]⟩

/-- One of the two exceptional column/row obstructions. -/
def Column (L : I → Finset C) (i j : I) (y : C) : Prop :=
  y ∉ L i ∧ ∀ e, e ≠ i → e ≠ j → L e = insert y (L i)

/-- Possible obstruction if only a long edge is omitted. -/
def Both (A B : Finset C) (x y : C) : Prop :=
  x ∈ A ∧ y ∈ B ∧ A.erase x = B.erase y

/-- Any failed strict Hall test has exactly one of three forms. -/
theorem properFail (G : Shape L i j k) (x y : C) (S : Finset I)
    (small : S ≠ univ)
    (fail : (S.biUnion (trim L i j x y)).card < S.card) :
    Column L i j y ∨ Column L j i x ∨ Both (L i) (L j) x y := by
  let U := S.biUnion (trim L i j x y)
  have pos : U.card < S.card := fail
  have less := card_lt_card (ssubset_univ_iff.mpr small)
  rw [card_univ,G.size] at less
  obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_lt_of_lt fail)
  have inc (f : I) (hf : f ∈ S) : trim L i j x y f ⊆ U :=
    fun _ hc => mem_biUnion.mpr ⟨f,hf,hc⟩
  have := card_le_card (inc e he)
  have := lower G x y e
  have cnt : U.card + 2 = k := by omega
  have eq (f : I) (hf : f ∈ S) : trim L i j x y f = U :=
    eq_of_subset_of_card_le (inc f hf) (by have := lower G x y f; omega)
  have all (a : I) (ha : a ∉ S) (f : I) (hf : f ≠ a) : f ∈ S := by
    have big : insert a S = univ := by
      apply (card_eq_iff_eq_univ _).mp
      rw [card_insert_of_not_mem ha,G.size]
      omega
    exact (mem_insert.mp (big.symm ▸ mem_univ f : f ∈ insert a S)).resolve_left hf
  obtain ⟨li,lj,lc⟩ := parts L i j x y G.diff
  have li' (hi : i ∈ S) := exactOne (li.symm.trans (eq i hi)) G.left cnt
  have lj' (hj : j ∈ S) := exactOne (lj.symm.trans (eq j hj)) G.right cnt
  have lc' (f : I) (hf : f ∈ S) (fi : f ≠ i) (fj : f ≠ j) :=
    exactTwo ((lc f fi fj).symm.trans (eq f hf)) (G.wide f fi fj) cnt
  obtain ⟨q,qi,qj⟩ := middle G
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · exact Or.inr (Or.inr ⟨(li' hi).1,(lj' hj).1,
        li.symm.trans ((eq i hi).trans ((eq j hj).symm.trans lj))⟩)
    · left
      obtain ⟨ne,_,ny,_⟩ := lc' q (all j hj q qj) qi qj
      refine ⟨?_,?_⟩
      · rw [(li' hi).2.2]
        simp [ne,ny]
      · intro f fi fj
        rw [(lc' f (all j hj f fj) fi fj).2.2.2,(li' hi).2.2]
        ext c
        simp only [mem_insert]
        exact or_left_comm
  · right; left
    have hj := all i hi j G.diff.symm
    obtain ⟨ne,nx,_,_⟩ := lc' q (all i hi q qi) qi qj
    refine ⟨?_,?_⟩
    · rw [(lj' hj).2.2]
      simp [ne.symm,nx]
    · intro f fj fi
      rw [(lc' f (all i hi f fi) fi fj).2.2.2,(lj' hj).2.2]

theorem fullFail (G : Shape L i j k) (x y : C)
    (fail : (univ.biUnion (trim L i j x y)).card < k) :
    let P := univ.biUnion L
    P.card ≤ k + 1 ∧
      ((P.card = k ∧ (x = y ∨ x ∈ P \ L j ∨ y ∈ P \ L i)) ∨
        (x ≠ y ∧ x ∈ P \ L j ∧ y ∈ P \ L i)) := by
  let P := univ.biUnion L
  let U := univ.biUnion (trim L i j x y)
  let M := P \ U
  have lost (c : C) (hc : c ∈ M) : c = x ∨ c = y := by
    obtain ⟨hp,hu⟩ := mem_sdiff.mp hc
    obtain ⟨e,he,hl⟩ := mem_biUnion.mp hp
    by_contra h
    push_neg at h
    exact hu (mem_biUnion.mpr ⟨e,he,trim_mem.mpr ⟨hl,Or.inr h.1,Or.inr h.2⟩⟩)
  have inc : U ⊆ P := by
    intro c hc
    obtain ⟨e,_,h⟩ := mem_biUnion.mp hc
    exact inside L e (trim_mem.mp h).1
  have bound : M ⊆ {x,y} := by
    intro a ha
    simpa using lost a ha
  have cnt : M.card + U.card = P.card := card_sdiff_add_card_eq_card inc
  have le := card_le_card bound
  have pairLe : (insert x ({y} : Finset C)).card ≤ 2 := by
    by_cases h : x = y
    · simp [h]
    · simp [h]
  have size : k ≤ P.card := fullSize G
  have bad : U.card < k := fail
  have left (hn : x ≠ y) (hx : x ∈ M) : x ∈ P \ L j := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨a, fun h => b (mem_biUnion.mpr
      ⟨j,mem_univ _,trim_mem.mpr ⟨h,Or.inl rfl,Or.inr hn⟩⟩)⟩
  have right (hn : x ≠ y) (hy : y ∈ M) : y ∈ P \ L i := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨a, fun h => b (mem_biUnion.mpr
      ⟨i,mem_univ _,trim_mem.mpr ⟨h,Or.inr hn.symm,Or.inl rfl⟩⟩)⟩
  change P.card ≤ k+1 ∧ _
  refine ⟨by omega,?_⟩
  by_cases eq : P.card = k
  · left
    refine ⟨eq,?_⟩
    by_cases hn : x = y
    · exact Or.inl hn
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < M.card by omega)
    rcases lost c hc with a|b
    · exact Or.inr (Or.inl (left hn (a ▸ hc)))
    · exact Or.inr (Or.inr (right hn (b ▸ hc)))
  · right
    have same : M = {x,y} := eq_of_subset_of_card_le bound (by omega)
    have ne : x ≠ y := by
      intro e
      have one : M.card = 1 := by simp [same,e]
      omega
    exact ⟨ne,left ne (by simp [same]),right ne (by simp [same])⟩

def Fits (L : I → Finset C) (i j : I) (x y : C) : Prop :=
  ∃ r : I → C, Function.Injective r ∧ ∀ e, r e ∈ trim L i j x y e

theorem hallStep (G : Shape L i j k) {x y : C} (no : ¬Fits L i j x y) :
    (univ.biUnion (trim L i j x y)).card < k ∨
    Column L i j y ∨ Column L j i x ∨ Both (L i) (L j) x y := by
  unfold Fits at no
  rw [← all_card_le_biUnion_card_iff_existsInjective'] at no
  push_neg at no
  obtain ⟨S,h⟩ := no
  by_cases h' : S = univ
  · left; simpa [h',G.size] using h
  · exact Or.inr (properFail G x y S h' h)

omit [DecidableEq I] in
theorem col_mem (G : Shape L i j k) {y : C} (h : Column L i j y) :
    y ∈ univ.biUnion L \ L i := by
  obtain ⟨q,qi,qj⟩ := middle G
  exact mem_sdiff.mpr ⟨inside L q (by rw [h.2 q qi qj]; simp),h.1⟩

omit [DecidableEq I] in
theorem col_unique (G : Shape L i j k) {x y : C}
    (a : Column L i j x) (b : Column L i j y) : x = y := by
  obtain ⟨q,qi,qj⟩ := middle G
  have mem : x ∈ L q := by simp [a.2 q qi qj]
  rw [b.2 q qi qj] at mem
  exact (mem_insert.mp mem).resolve_right a.1

omit [DecidableEq I] in
theorem col_full (G : Shape L i j k) {x y : C}
    (a : Column L i j y) (b : Column L j i x) : (univ.biUnion L).card ≤ k := by
  obtain ⟨q,qi,qj⟩ := middle G
  rw [← G.wide q qi qj]
  apply card_le_card
  intro c hc
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hc
  by_cases ei : e = i
  · subst e
    rw [a.2 q qi qj]
    exact mem_insert_of_mem he
  by_cases ej : e = j
  · subst e
    rw [b.2 q qj qi]
    exact mem_insert_of_mem he
  rw [a.2 e ei ej] at he
  rw [a.2 q qi qj]
  exact he

omit [DecidableEq I] [DecidableEq C] in
theorem swapped (G : Shape L i j k) : Shape L j i k :=
  ⟨G.size,G.three,G.diff.symm,G.right,G.left,fun e hj hi => G.wide e hi hj⟩

omit [Fintype I] in
theorem fits_swap (L : I → Finset C) (i j : I) (x y : C) :
    Fits L i j x y ↔ Fits L j i y x := by
  have eq : trim L i j x y = trim L j i y x := by
    funext e
    ext c
    rw [trim_mem,trim_mem]
    exact and_congr_right (fun _ => and_comm)
  unfold Fits
  rw [eq]

theorem both_diff {A B : Finset C} {x y : C} (h : Both A B x y) (ne : A ≠ B) :
    x ≠ y ∧ B \ A = {y} := by
  obtain ⟨hx,hy,eq⟩ := h
  have n : x ≠ y := by
    intro xy
    subst y
    exact ne (by rw [← insert_erase hx,eq,insert_erase hy])
  have ny : y ∉ A := by
    intro ha
    have h' : y ∈ A.erase x := mem_erase.mpr ⟨n.symm,ha⟩
    rw [eq] at h'
    exact not_mem_erase _ _ h'
  refine ⟨n,?_⟩
  ext c
  rw [mem_singleton]
  constructor
  · intro hc
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
    by_contra h'
    have hm : c ∈ B.erase y := mem_erase.mpr ⟨h',h1⟩
    rw [← eq] at hm
    exact h2 (mem_erase.mp hm).2
  · rintro rfl
    exact mem_sdiff.mpr ⟨hy,ny⟩

theorem both_eq {A : Finset C} {x y : C} (h : Both A A x y) : x = y := by
  by_contra he
  have hh := mem_erase.mpr ⟨he,h.1⟩
  rw [← h.2.2] at hh
  exact not_mem_erase _ _ hh

/-- The two permissions are encoded separately. In the first two clauses
    choose a colour outside at most two excluded choices on just one side.
    In the last clause at most one choice is forbidden per side. -/
structure Exterior (O : C → C → Prop) : Prop where
  left : ∀ S : Finset C, S.card ≤ 2 → ∃ x y, O x y ∧ x ∉ S
  right : ∀ S : Finset C, S.card ≤ 2 → ∃ x y, O x y ∧ y ∉ S
  join : ∀ a b : C, ∃ x y, O x y ∧ x ≠ a ∧ y ≠ b ∧ x ≠ y

variable {O : C → C → Prop}

omit [DecidableEq C] in
theorem swap_ext (H : Exterior O) : Exterior (fun x y => O y x) := by
  constructor
  · intro S h
    obtain ⟨x,y,o,n⟩ := H.right S h
    exact ⟨y,x,o,n⟩
  · intro S h
    obtain ⟨x,y,o,n⟩ := H.left S h
    exact ⟨y,x,o,n⟩
  · intro a b
    obtain ⟨x,y,o,nx,ny,d⟩ := H.join b a
    exact ⟨y,x,o,ny,nx,d.symm⟩

omit [DecidableEq C] in
theorem one_set (p : C → Prop) (u : ∀ a b, p a → p b → a = b) :
    ∃ S : Finset C, S.card ≤ 1 ∧ ∀ a, p a → a ∈ S := by
  by_cases h : ∃ a, p a
  · obtain ⟨a,ha⟩ := h
    exact ⟨{a},by simp,fun b hb => mem_singleton.mpr (u b a hb ha)⟩
  · exact ⟨∅,by simp,fun b hb => (h ⟨b,hb⟩).elim⟩

theorem smallPalette (G : Shape L i j k) (H : Exterior O)
    (sz : (univ.biUnion L).card = k) : ∃ x y, O x y ∧ Fits L i j x y := by
  have a := card_sdiff_add_card_eq_card (inside L i)
  have b := card_sdiff_add_card_eq_card (inside L j)
  have ai := G.left
  have bj := G.right
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (univ.biUnion L \ L i).card = 1 by omega)
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (univ.biUnion L \ L j).card = 1 by omega)
  obtain ⟨x,y,o,nx,ny,diff⟩ := H.join d c
  have ax : x ∉ univ.biUnion L \ L j := by simp [hd,nx]
  have by' : y ∉ univ.biUnion L \ L i := by simp [hc,ny]
  refine ⟨x,y,o,?_⟩
  by_contra no
  rcases hallStep G no with bad|l|r|t
  · rcases (fullFail G _ _ bad).2 with ⟨_,h⟩|⟨_,h,_⟩
    · exact h.elim diff (fun v => v.elim ax by')
    · exact ax h
  · exact by' (col_mem G l)
  · exact ax (col_mem (swapped G) r)
  · by_cases eq : L i = L j
    · rw [eq] at t
      exact diff (both_eq t)
    · have hy : y ∈ L j \ L i := by simp [(both_diff t eq).2]
      exact by' (mem_sdiff.mpr ⟨inside L j t.2.1,(mem_sdiff.mp hy).2⟩)

theorem sameArms (G : Shape L i j k) (H : Exterior O)
    (sz : k < (univ.biUnion L).card) (eq : L i = L j) :
    ∃ x y, O x y ∧ Fits L i j x y := by
  let S := univ.biUnion L \ L i
  have a : S.card + (L i).card = (univ.biUnion L).card :=
    card_sdiff_add_card_eq_card (inside L i)
  have ai := G.left
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨x,y,o,nx,ny,diff⟩ := H.join c c
  refine ⟨x,y,o,?_⟩
  by_contra no
  rcases hallStep G no with bad|l|r|t
  · obtain ⟨le,h⟩ := fullFail G _ _ bad
    obtain ⟨_,hx,hy⟩ := h.resolve_left (fun he => (ne_of_gt sz) he.1)
    change (univ.biUnion L).card ≤ k + 1 at le
    have small : (S.erase c).card ≤ 1 := by have := card_erase_add_one hc; omega
    rw [← eq] at hx
    exact diff ((card_le_one.mp small) x (mem_erase.mpr ⟨nx,hx⟩)
      y (mem_erase.mpr ⟨ny,hy⟩))
  · have r : Column L j i y := by
      refine ⟨by rw [← eq]; exact l.1,fun e hj hi => ?_⟩
      rw [← eq]; exact l.2 e hi hj
    exact (not_le.mpr sz) (col_full G l r)
  · have l : Column L i j x := by
      refine ⟨by rw [eq]; exact r.1,fun e hi hj => ?_⟩
      rw [eq]; exact r.2 e hj hi
    exact (not_le.mpr sz) (col_full G l r)
  · rw [eq] at t
    exact diff (both_eq t)

theorem differentArms (G : Shape L i j k) (H : Exterior O)
    (sz : k < (univ.biUnion L).card) (ne : L i ≠ L j)
    (noCol : ∀ x, ¬Column L j i x) : ∃ x y, O x y ∧ Fits L i j x y := by
  by_cases le : (univ.biUnion L).card ≤ k+1
  · have p := card_sdiff_add_card_eq_card (inside L i)
    have := G.left
    obtain ⟨x,y,o,hy⟩ := H.right (univ.biUnion L \ L i) (by omega)
    refine ⟨x,y,o,?_⟩
    by_contra no
    rcases hallStep G no with bad|l|r|t
    · obtain ⟨_,_,hm⟩ := (fullFail G _ _ bad).2.resolve_left (fun he => (ne_of_gt sz) he.1)
      exact hy hm
    · exact hy (col_mem G l)
    · exact noCol x r
    · have h : y ∈ L j \ L i := by simp [(both_diff t ne).2]
      exact hy (mem_sdiff.mpr ⟨inside L j t.2.1,(mem_sdiff.mp h).2⟩)
  · obtain ⟨U,cu,hu⟩ := one_set (Column L i j) (fun _ _ => col_unique G)
    obtain ⟨V,cv,hv⟩ := one_set (fun y => L j \ L i = {y})
      (fun _ _ a b => singleton_inj.mp (a.symm.trans b))
    obtain ⟨x,y,o,hy⟩ := H.right (U ∪ V) (by have := card_union_le U V; omega)
    refine ⟨x,y,o,?_⟩
    by_contra no
    rcases hallStep G no with bad|l|r|t
    · exact le (fullFail G _ _ bad).1
    · exact hy (mem_union.mpr (Or.inl (hu y l)))
    · exact noCol x r
    · exact hy (mem_union.mpr (Or.inr (hv y (both_diff t ne).2)))

/-- Given both permissions, some exterior pair has an actual injection
    on all k internal edges, even when all long lists are different. -/
theorem extend (G : Shape L i j k) (H : Exterior O) :
    ∃ x y, O x y ∧ Fits L i j x y := by
  rcases eq_or_lt_of_le (fullSize G) with eq|big
  · exact smallPalette G H eq.symm
  by_cases eq : L i = L j
  · exact sameArms G H big eq
  by_cases h : ∀ x, ¬Column L j i x
  · exact differentArms G H big eq h
  push_neg at h
  obtain ⟨x,hx⟩ := h
  have n (y : C) : ¬Column L i j y := fun hy => (not_le.mpr big) (col_full G hy hx)
  obtain ⟨u,v,o,f⟩ := differentArms (swapped G) (swap_ext H) big (Ne.symm eq) n
  exact ⟨v,u,o,(fits_swap L i j v u).mpr f⟩

end LECC.RootTriangle

#print axioms LECC.RootTriangle.properFail
#print axioms LECC.RootTriangle.fullFail
#print axioms LECC.RootTriangle.extend
