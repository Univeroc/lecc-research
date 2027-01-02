import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
open Finset
open scoped Classical BigOperators

/- Realizing prescribed missing colours on a uniform λ-fold complete
   bipartite graph. Only the local statement is formalized here.
   See LECC_STAR_SCREEN_CUTS.md, section 6.1. -/
namespace LECC.StarPanel

section Decomposition
variable {R C J : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] [DecidableEq J]


/-- A regular bipartite multigraph admits a perfect matching through
    any prescribed edge. M counts parallel edges. -/
theorem through (M : R → C → ℕ) (s : ℕ) (pos : 0 < s)
    (size : Fintype.card R = Fintype.card C)
    (row : ∀ i, ∑ c, M i c = s) (col : ∀ c, ∑ i, M i c = s)
    (d : R) (z : C) (edge : 0 < M d z) :
    ∃ f : R → C, Function.Bijective f ∧ f d = z ∧ ∀ i, 0 < M i (f i) := by
  let A (i : R) : Finset C := if i = d then {z} else univ.filter (fun c => 0 < M i c)
  have hall (S : Finset R) : S.card ≤ (S.biUnion A).card := by
    let N := S.biUnion A
    have bound : (∑ i ∈ S, ∑ c ∈ N, M i c) ≤ N.card * s := by
      rw [sum_comm]
      refine le_trans (sum_le_sum fun c _ => ?_) (le_of_eq (sum_const_nat fun _ _ => rfl))
      exact (sum_le_sum_of_subset (f := fun i => M i c) (subset_univ S)).trans_eq (col c)
    have full (i : R) (hi : i ∈ S) (hne : i ≠ d) : ∑ c ∈ N, M i c = s := by
      rw [← row i]
      apply sum_subset (subset_univ _)
      intro c hc hno
      by_contra h
      apply hno
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      simp only [A,if_neg hne]
      exact mem_filter.mpr ⟨hc,Nat.pos_of_ne_zero h⟩
    change S.card ≤ N.card
    by_contra h
    have bad : N.card < S.card := lt_of_not_ge h
    by_cases hd : d ∈ S
    · have hz : z ∈ N := mem_biUnion.mpr ⟨d,hd,by simp [A]⟩
      have keep : 0 < ∑ c ∈ N, M d c :=
        edge.trans_le (single_le_sum (fun c _ => Nat.zero_le (M d c)) hz)
      have eq : (∑ i ∈ S.erase d, ∑ c ∈ N, M i c) = (S.erase d).card * s :=
        sum_const_nat fun i hi => full i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      rw [← sum_erase_add S _ hd,eq,card_erase_of_mem hd] at bound
      have hle := Nat.mul_le_mul_right s (show N.card ≤ S.card - 1 by omega)
      omega
    · have eq : (∑ i ∈ S, ∑ c ∈ N, M i c) = S.card * s :=
        sum_const_nat fun i hi => full i hi (fun h => hd (h ▸ hi))
      rw [eq] at bound
      exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right bad pos)) bound
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have he : f d = z := by simpa only [A,if_pos rfl,mem_singleton] using ha d
  refine ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,size⟩,he,?_⟩
  intro i
  by_cases hi : i = d
  · rwa [hi,he]
  · have := ha i
    simp only [A,if_neg hi] at this
    exact (mem_filter.mp this).2

/-- The copy of the prescribed dummy row removed in each column is
    fixed in advance. Each real row has the specified multiplicities. -/
theorem splitRows (size : Fintype.card R = Fintype.card C)
    (d : R) (z : J → C) (S : Finset J) (M : R → C → ℕ)
    (row : ∀ i, ∑ c, M i c = S.card) (col : ∀ c, ∑ i, M i c = S.card)
    (dummy : ∀ c, M d c = ∑ j ∈ S, if z j = c then 1 else 0) :
    ∃ f : J → R → C, (∀ j ∈ S, Function.Bijective (f j) ∧ f j d = z j) ∧
      ∀ i c, M i c = ∑ j ∈ S, if f j i = c then 1 else 0 := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨fun j _ => z j,by simp,?_⟩
    intro i c
    simp only [sum_empty]
    have eq := row i
    rw [card_empty] at eq
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp eq c (mem_univ _)
  | @insert a S ha ih =>
    simp only [card_insert_of_not_mem ha] at row col
    have edge : 0 < M d (z a) := by
      rw [dummy,sum_insert ha,if_pos rfl]
      omega
    obtain ⟨g,hg,hfix,hpos⟩ :=
      through M (S.card+1) (Nat.succ_pos _) size row col d _ edge
    let W (i : R) (c : C) := if g i = c then (1:ℕ) else 0
    let B (i : R) (c : C) := M i c - W i c
    have sub (i : R) (c : C) : M i c = W i c + B i c := by
      refine (Nat.add_sub_of_le ?_).symm
      simp only [W]
      split
      · rename_i h
        subst c
        exact hpos i
      · exact Nat.zero_le _
    have rows (i : R) : ∑ c, B i c = S.card := by
      have eq := row i
      simp_rw [sub i] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ c, W i c = 1 := by simp [W]
      omega
    have cols (c : C) : ∑ i, B i c = S.card := by
      have eq := col c
      simp_rw [fun i => sub i c] at eq
      rw [sum_add_distrib] at eq
      have one : ∑ i, W i c = 1 := by
        obtain ⟨j,rfl⟩ := hg.2 c
        simp [W, hg.1.eq_iff]
      omega
    have chosen (c : C) : B d c = ∑ j ∈ S, if z j = c then 1 else 0 := by
      have eq := dummy c
      rw [sub,sum_insert ha] at eq
      simp only [W,hfix] at eq
      exact Nat.add_left_cancel eq
    obtain ⟨f,hf,heq⟩ := ih B rows cols chosen
    let x (j : J) := if j = a then g else f j
    refine ⟨x,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa only [x,if_pos rfl] using And.intro hg hfix
      · have ne : j ≠ a := fun h => ha (h ▸ hj)
        simpa only [x,if_neg ne] using hf j hj
    · intro i c
      rw [sub,heq,sum_insert ha,show x a = g by simp [x]]
      refine congrArg (W i c + ·) (sum_congr rfl ?_)
      intro j hj
      have ne : j ≠ a := fun h => ha (h ▸ hj)
      simp only [x,if_neg ne]
end Decomposition

section Panel
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C]
    [DecidableEq I] [DecidableEq B] [DecidableEq C]

/-- Split the colours available at a left vertex into one equal part
    per parallel copy. -/
theorem splitPalette (I B : Type) [Fintype I] [Fintype B]
    (size : Fintype.card C = Fintype.card I * Fintype.card B + 1) (a : C) :
    ∃ D : B → Finset C, (∀ b, (D b).card = Fintype.card I) ∧
      ∀ c, (∑ b, if c ∈ D b then (1:ℕ) else 0) = if c = a then 0 else 1 := by
  let A := univ.erase a
  have hsize : Fintype.card (I × B) = Fintype.card {c // c ∈ A} := by
    rw [Fintype.card_prod,Fintype.card_coe,
      show A = univ.erase a by rfl,card_erase_of_mem (mem_univ _),card_univ,size]
    omega
  let e := Fintype.equivOfCardEq hsize
  let colour (i : I) (b : B) := (e (i,b)).val
  let D (b : B) := univ.image (fun i => colour i b)
  have inj {i j : I} {b t : B} (he : colour i b = colour j t) : (i,b) = (j,t) :=
    e.injective (Subtype.ext he)
  refine ⟨D,?_,?_⟩
  · intro b
    have hi : Function.Injective (fun i => colour i b) :=
      fun _ _ h => congrArg Prod.fst (inj h)
    simp only [D,card_image_of_injective _ hi,card_univ]
  · intro c
    by_cases hc : c = a
    · subst c
      have miss (b : B) : a ∉ D b := by
        intro h
        obtain ⟨i,_,hi⟩ := mem_image.mp h
        exact (mem_erase.mp (e (i,b)).property).1 hi
      simp [miss]
    · obtain ⟨⟨i,b⟩,hb⟩ := e.surjective ⟨c,mem_erase.mpr ⟨hc,mem_univ _⟩⟩
      have val : colour i b = c := congrArg Subtype.val hb
      have mem (t : B) : c ∈ D t ↔ t = b := by
        constructor
        · intro ht
          obtain ⟨j,_,hj⟩ := mem_image.mp ht
          exact congrArg Prod.snd (inj (hj.trans val.symm))
        · rintro rfl
          exact mem_image.mpr ⟨i,mem_univ _,val⟩
      simp [mem,hc]

/-- No repeated colour among the incidences at a fixed left or right vertex. -/
def Proper (f : I → I → B → C) : Prop :=
  (∀ i, Function.Injective (fun p : I × B => f i p.1 p.2)) ∧
  (∀ j, Function.Injective (fun p : I × B => f p.1 j p.2))

/-- Prescribed missing symbols with equal left and right multiplicities
    can be realized simultaneously, including parallel copies. -/
theorem realize (B : Type) [Fintype B] [DecidableEq B]
    (size : Fintype.card C = Fintype.card I * Fintype.card B + 1)
    (l r : I → C)
    (balanced : ∀ c, (univ.filter (fun i => l i = c)).card =
        (univ.filter (fun j => r j = c)).card) :
    ∃ f : I → I → B → C, Proper f ∧ ∀ i j b, f i j b ≠ l i ∧ f i j b ≠ r j := by
  choose D ds dh using fun i => splitPalette I B size (l i)
  let R := Option (I × B)
  let M : R → C → ℕ :=
    fun v c => match v with
    | none => (univ.filter (fun i => r i = c)).card
    | some (i,b) => if c ∈ D i b then 1 else 0
  have sz : Fintype.card R = Fintype.card C := by
    simp only [R,Fintype.card_option,Fintype.card_prod,size]
  have rwgt (v : R) : ∑ c, M v c = (univ : Finset I).card := by
    cases v with
    | none =>
      simp only [M,card_filter]
      rw [sum_comm]
      simp
    | some p =>
      obtain ⟨i,b⟩ := p
      simp only [M,← card_filter,filter_mem_eq_inter,univ_inter,ds,card_univ]
  have cwgt (c : C) : ∑ v, M v c = (univ : Finset I).card := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [M,dh]
    rw [← balanced c,card_filter]
    rw [← sum_add_distrib]
    simpa only [mul_one] using sum_const_nat (s := (univ : Finset I))
      (f := fun i => (if l i = c then (1:ℕ) else 0) + (if c = l i then 0 else 1))
      (m := 1) (by
        intro i _
        by_cases h : l i = c
        · simp [h]
        · simp [h,Ne.symm h])
  have dm (c : C) : M none c = ∑ i, if r i = c then 1 else 0 := card_filter _ _
  obtain ⟨x,hx,hm⟩ := splitRows sz none r univ M rwgt cwgt dm
  let f (i j : I) (b : B) := x j (some (i,b))
  have each (i : I) (c : C) :
      (univ.filter (fun p : I × B => f i p.1 p.2 = c)).card =
      if c = l i then 0 else 1 := by
    rw [card_filter,Fintype.sum_prod_type,sum_comm,← dh i c]
    apply sum_congr rfl
    intro b _
    exact (hm (some (i,b)) c).symm
  have hit (i j : I) (b : B) :
      (j,b) ∈ univ.filter (fun p : I × B => f i p.1 p.2 = f i j b) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · rintro i ⟨j,b⟩ ⟨k,t⟩ eq
    by_contra ne
    have two : 1 < (univ.filter (fun p : I × B => f i p.1 p.2 = f i j b)).card :=
      one_lt_card.mpr ⟨(j,b),hit i j b,(k,t),mem_filter.mpr ⟨mem_univ _,eq.symm⟩,ne⟩
    rw [each] at two
    split at two <;> omega
  · rintro j ⟨i,b⟩ ⟨k,t⟩ eq
    exact Option.some.inj ((hx j (mem_univ _)).1.1 eq)
  · intro i j b
    constructor
    · intro eq
      have pos := card_pos.mpr ⟨(j,b),hit i j b⟩
      rw [each,if_pos eq] at pos
      exact Nat.lt_irrefl _ pos
    · intro he
      have impossible : some (i,b) = (none : R) :=
        (hx j (mem_univ _)).1.1 (he.trans (hx j (mem_univ _)).2.symm)
      contradiction
end Panel

section Boundary
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- none stands for no external edge or an external colour outside C. -/
def count (a : I → Option C) (c : C) : ℕ :=
  (univ.filter fun i => a i = some c).card

omit [Fintype I] in
/-- A mixed boundary may impose repetitions. Complete the partially
    specified colour labels to a requested vector of multiplicities. -/
theorem complete [Nonempty C] (a : I → Option C) (S : Finset I) (m : C → ℕ)
    (sum : ∑ c, m c = S.card)
    (lower : ∀ c, (S.filter fun i => a i = some c).card ≤ m c) :
    ∃ l : I → C, (∀ i ∈ S, ∀ c, a i = some c → l i = c) ∧
      ∀ c, (S.filter fun i => l i = c).card = m c := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    obtain ⟨d⟩ := ‹Nonempty C›
    refine ⟨fun _ => d,by simp,?_⟩
    intro c
    rw [card_empty] at sum
    simp only [filter_empty,card_empty]
    exact ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp sum c (mem_univ _)).symm
  | @insert x S hx ih =>
    rw [card_insert_of_not_mem hx] at sum
    let q (c : C) := (S.filter fun i => a i = some c).card
    have base (c : C) : q c ≤ m c :=
      (card_le_card (filter_subset_filter (fun i => a i = some c)
        (subset_insert x S))).trans (lower c)
    have pick : ∃ z, q z < m z ∧ ∀ c, a x = some c → z = c := by
      cases h : a x with
      | some c =>
        have lo := lower c
        rw [filter_insert,if_pos h,card_insert_of_not_mem
          (fun hi => hx (mem_filter.mp hi).1)] at lo
        exact ⟨c,lo,fun _ he => Option.some.inj he⟩
      | none =>
        have small : ∑ c, q c ≤ S.card := by
          simp only [q,card_filter]
          rw [sum_comm,card_eq_sum_ones S]
          apply sum_le_sum
          intro i _
          cases ha : a i with
          | none => simp
          | some c => simp
        have ex : ∃ z, q z < m z := by
          by_contra hn
          push_neg at hn
          have := sum_le_sum (s := univ) (fun c _ => hn c)
          omega
        obtain ⟨z,hz⟩ := ex
        exact ⟨z,hz,fun _ he => by contradiction⟩
    obtain ⟨z,hz,hfix⟩ := pick
    let m' (c : C) := m c - if z = c then 1 else 0
    have step (c : C) : m c = (if z = c then 1 else 0) + m' c := by
      simp only [m']
      split
      · rename_i h
        subst c
        omega
      · omega
    have total : ∑ c, m' c = S.card := by
      have eq : (∑ c, m c) = ∑ c, ((if z = c then 1 else 0) + m' c) :=
        sum_congr rfl (fun c _ => step c)
      rw [sum_add_distrib,sum] at eq
      simp only [sum_ite_eq,mem_univ,if_pos] at eq
      omega
    have le (c : C) : q c ≤ m' c := by
      have := base c
      simp only [m']
      split
      · rename_i h
        subst c
        omega
      · omega
    obtain ⟨l,hl,he⟩ := ih m' total le
    let f (i : I) := if i = x then z else l i
    have same (i : I) (hi : i ∈ S) : f i = l i := if_neg (show i ≠ x from fun h => hx (h ▸ hi))
    refine ⟨f,?_,?_⟩
    · intro i hi c hc
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [f,if_pos rfl] using hfix c hc
      · rw [same i hi]
        exact hl i hi c hc
    · intro c
      have sub : (S.filter fun i => f i = c) = (S.filter fun i => l i = c) :=
        filter_congr fun i hi => by rw [same i hi]
      rw [filter_insert,show f x = z by simp [f],sub,step c]
      split
      · rw [card_insert_of_not_mem (fun h => hx (mem_filter.mp h).1),he,Nat.add_comm]
      · rw [he,Nat.zero_add]

theorem chooseLabels [Nonempty C] (a b : I → Option C)
    (ok : ∑ c, max (count a c) (count b c) ≤ Fintype.card I) :
    ∃ l r : I → C, (∀ i c, a i = some c → l i = c) ∧
      (∀ j c, b j = some c → r j = c) ∧
      ∀ c, (univ.filter (fun i => l i = c)).card =
        (univ.filter (fun j => r j = c)).card := by
  obtain ⟨z⟩ := ‹Nonempty C›
  let m (c : C) := max (count a c) (count b c)
  let q (c : C) := m c + if z = c then Fintype.card I - ∑ t, m t else 0
  have sum : (∑ c, q c) = (univ : Finset I).card := by
    simp only [q,sum_add_distrib,sum_ite_eq,mem_univ,if_pos,card_univ]
    exact Nat.add_sub_of_le ok
  have le (c : C) : max (count a c) (count b c) ≤ q c := Nat.le_add_right _ _
  obtain ⟨l,hl,el⟩ := complete a univ q sum fun c => (le_max_left _ _).trans (le c)
  obtain ⟨r,hr,er⟩ := complete b univ q sum fun c => (le_max_right _ _).trans (le c)
  exact ⟨l,r,fun i => hl i (mem_univ _),fun j => hr j (mem_univ _),
    fun c => (el c).trans (er c).symm⟩

omit [DecidableEq I] in
/-- The same counting argument also reads a colouring back from q
    compressed vertices on each side. -/
theorem budget (a b : I → Option C) (q : ℕ) (e : C → ℕ)
    (edges : (∑ c, e c) + Fintype.card I = Fintype.card C * q)
    (left : ∀ c, count a c + e c ≤ q)
    (right : ∀ c, count b c + e c ≤ q) :
    ∑ c, max (count a c) (count b c) ≤ Fintype.card I := by
  have total : ∑ c, (max (count a c) (count b c) + e c) ≤ Fintype.card C * q := by
    refine le_trans (sum_le_sum (g := fun _ => q) fun c _ => ?_) (le_of_eq ?_)
    · show max (count a c) (count b c) + e c ≤ q
      have := left c
      have := right c
      omega
    · exact (sum_const_nat (fun _ _ => rfl)).trans (by rw [card_univ])
  rw [sum_add_distrib,← edges,Nat.add_comm] at total
  exact Nat.add_le_add_iff_left.mp total

variable {B : Type} [Fintype B]

omit [DecidableEq I] [Fintype C] in
theorem capacity (a : I → Option C) (f : I → I → B → C)
    (hi : ∀ i, Function.Injective (fun p : I × B => f i p.1 p.2))
    (ha : ∀ i j t, a i ≠ some (f i j t)) (c : C) :
    count a c + (∑ i, ∑ j, ∑ t, if f i j t = c then 1 else 0) ≤ Fintype.card I := by
  rw [count,card_filter,← sum_add_distrib,← card_univ,card_eq_sum_ones]
  apply sum_le_sum
  intro i _
  rw [← Fintype.sum_prod_type' (fun j t => if f i j t = c then (1:ℕ) else 0),
    ← card_filter]
  split
  · rename_i h
    have emp : (univ.filter (fun p : I × B => f i p.1 p.2 = c)) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro p hp
      exact ha i p.1 p.2 (h.trans (congrArg some (mem_filter.mp hp).2.symm))
    rw [emp,card_empty,Nat.add_zero]
  · rw [Nat.zero_add]
    exact card_le_one.mpr (fun _ h _ h' => hi i
      ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))

/-- Exact boundary test. The type B indexes parallel edges, I indexes
    each bank and C precisely the shared palette. -/
theorem profile_iff (B : Type) [Fintype B] [DecidableEq B]
    (size : Fintype.card C = Fintype.card I * Fintype.card B + 1)
    (a b : I → Option C) :
    (∃ f : I → I → B → C, Proper f ∧
      ∀ i j t, a i ≠ some (f i j t) ∧ b j ≠ some (f i j t)) ↔
      ∑ c, max (count a c) (count b c) ≤ Fintype.card I := by
  constructor
  · rintro ⟨f,hf,hok⟩
    let e (c : C) := ∑ i, ∑ j, ∑ t, if f i j t = c then (1:ℕ) else 0
    apply budget a b (Fintype.card I) e
    · have re (i j : I) : ∑ c, ∑ t, (if f i j t = c then (1:ℕ) else 0) =
          Fintype.card B := by
        rw [sum_comm]
        simp
      have row (i : I) : (∑ c, ∑ j, ∑ t, if f i j t = c then (1:ℕ) else 0) =
          Fintype.card I * Fintype.card B := by
        rw [sum_comm]
        rw [sum_const_nat (fun j _ => re i j),card_univ]
      simp only [e]
      rw [sum_comm]
      rw [sum_const_nat (fun i _ => row i),card_univ,size,Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_comm (Fintype.card I * Fintype.card B) (Fintype.card I)]
    · exact capacity a f hf.1 (fun i j t => (hok i j t).1)
    · intro c
      simp only [e]
      rw [sum_comm]
      exact capacity b (fun j i => f i j) hf.2 (fun j i t => (hok i j t).2) c
  · intro ok
    letI : Nonempty C := Fintype.card_pos_iff.mp (by rw [size]; omega)
    obtain ⟨l,r,hl,hr,bal⟩ := chooseLabels a b ok
    obtain ⟨f,hf,ha⟩ := realize B size l r bal
    refine ⟨f,hf,?_⟩
    intro i j t
    exact ⟨fun h => (ha i j t).1 (hl i _ h).symm,
      fun h => (ha i j t).2 (hr j _ h).symm⟩

/-- Sufficient interface from the smaller graph. Only the per-colour
    capacities at q vertices per side and the total edge count are used. -/
theorem readBack (B : Type) [Fintype B] [DecidableEq B]
    (size : Fintype.card C = Fintype.card I * Fintype.card B + 1)
    (a b : I → Option C) (q : ℕ) (e : C → ℕ)
    (edges : (∑ c, e c) + Fintype.card I = Fintype.card C * q)
    (left : ∀ c, count a c + e c ≤ q)
    (right : ∀ c, count b c + e c ≤ q) :
    ∃ f : I → I → B → C, Proper f ∧
      ∀ i j t, a i ≠ some (f i j t) ∧ b j ≠ some (f i j t) :=
  (profile_iff B size a b).mpr (budget a b q e edges left right)
end Boundary

#print axioms through
#print axioms splitRows
#print axioms realize
#print axioms budget
#print axioms profile_iff
#print axioms readBack

end LECC.StarPanel
