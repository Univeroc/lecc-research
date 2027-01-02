import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
The counting argument for two independently colored sides.
A state is its exact set of successful requests. The input about switching
is local to one side, with no optimality assumption and no second side.
In a graph this input is obtained from the two-color paths.
-/

namespace LECC.PortRequests
open Finset
variable {I : Type} [DecidableEq I] {k : ℕ}

abbrev Ticket (I : Type) := Σ _ : I, ℕ

def Blocked (ok : Finset I → Prop) (S : Finset I) (i : I) : Prop :=
  i ∉ S ∧ ¬ ∃ V, ok V ∧ insert i S ⊆ V

structure Side (I : Type) [DecidableEq I] (k : ℕ) where
  a : I → ℕ
  ok : Finset I → Prop
  route : Finset I → Ticket I → Ticket I
  change : ∀ S, ok S → ∀ z : Ticket I, Blocked ok S z.1 → z.2 < a z.1 →
    (route S z).1 ∈ S ∧ (route S z).2 < k - a (route S z).1 ∧
    ok (insert z.1 (S.erase (route S z).1))
  inject : ∀ S, ok S → ∀ z w : Ticket I,
    Blocked ok S z.1 → z.2 < a z.1 →
    Blocked ok S w.1 → w.2 < a w.1 → route S z = route S w → z = w

def Best (A B : Side I k) (S T : Finset I) : Prop :=
  A.ok S ∧ B.ok T ∧ ∀ S' T', A.ok S' → B.ok T' → (S' ∪ T').card ≤ (S ∪ T).card

theorem Best.symm {A B : Side I k} {S T : Finset I} (h : Best A B S T) :
    Best B A T S := by
  refine ⟨h.2.1, h.1, fun T' S' ht hs => ?_⟩
  rw [union_comm T' S', union_comm T S]
  exact h.2.2 S' T' hs ht

theorem Best.block {A B : Side I k} {S T : Finset I} (h : Best A B S T)
    {i : I} (hi : i ∉ S ∪ T) : Blocked A.ok S i := by
  refine ⟨fun hS => hi (mem_union_left _ hS), ?_⟩
  rintro ⟨V,hV,sub⟩
  have incl : insert i (S ∪ T) ⊆ V ∪ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hm
    · exact mem_union_left _ (sub (mem_insert_self _ _))
    rcases mem_union.mp hm with hS | hT
    · exact mem_union_left _ (sub (mem_insert_of_mem hS))
    · exact mem_union_right _ hT
  have bad := le_trans (card_le_card incl) (h.2.2 V T hV h.2.1)
  rw [card_insert_of_notMem hi] at bad
  omega

theorem Best.exchange {A B : Side I k} {S T : Finset I} (h : Best A B S T)
    (z : Ticket I) (hi : z.1 ∉ S ∪ T) (hz : z.2 < A.a z.1) :
    let j := (A.route S z).1
    let S' := insert z.1 (S.erase j)
    j ∈ S \ T ∧ j ∉ S' ∪ T ∧ Best A B S' T ∧ T \ S' = T \ S := by
  let j := (A.route S z).1
  let S' := insert z.1 (S.erase j)
  obtain ⟨hj, -, good⟩ := A.change S h.1 z (h.block hi) hz
  have hjs : j ∈ S := hj
  have hjU : j ∈ S ∪ T := mem_union_left _ hjs
  have hne : j ≠ z.1 := fun e => hi (e ▸ hjU)
  have hit : z.1 ∉ T := fun e => hi (mem_union_right _ e)
  have gp : A.ok S' := good
  have ht : j ∉ T := by
    intro jt
    have sub : insert z.1 (S ∪ T) ⊆ S' ∪ T := by
      intro x hx
      simp only [S', mem_insert, mem_union, mem_erase] at *
      grind
    have bad := le_trans (card_le_card sub) (h.2.2 S' T gp h.2.1)
    rw [card_insert_of_notMem hi] at bad
    omega
  have eq : S' ∪ T = insert z.1 ((S ∪ T).erase j) := by
    ext x
    simp only [S', mem_union, mem_insert, mem_erase]
    grind
  have ce : (S' ∪ T).card = (S ∪ T).card := by
    rw [eq, card_insert_of_notMem (fun e => hi (mem_of_mem_erase e)),
      card_erase_add_one hjU]
  refine ⟨mem_sdiff.mpr ⟨hjs, ht⟩, ?_, ⟨gp, h.2.1, ?_⟩, ?_⟩
  · change j ∉ S' ∪ T
    rw [eq]
    simp [hne]
  · intro v w hv hw
    change (v ∪ w).card ≤ (S' ∪ T).card
    rw [ce]
    exact h.2.2 v w hv hw
  · change T \ S' = T \ S
    ext x
    simp only [S', mem_sdiff, mem_insert, mem_erase]
    grind

theorem ticketCount (A : Side I k) (S U P : Finset I) (ok : A.ok S)
    (blocked : ∀ i ∈ U, Blocked A.ok S i)
    (target : ∀ z : Ticket I, z.1 ∈ U → z.2 < A.a z.1 → (A.route S z).1 ∈ P) :
    ∑ i ∈ U, A.a i ≤ ∑ j ∈ P, (k - A.a j) := by
  have bound : (U.sigma fun i => range (A.a i)).card ≤
      (P.sigma fun j => range (k - A.a j)).card := by
    apply card_le_card_of_injOn (A.route S)
    · intro z hz
      obtain ⟨hu,hc⟩ := mem_sigma.mp hz
      have he := mem_range.mp hc
      exact mem_sigma.mpr ⟨target z hu he,
        mem_range.mpr (A.change S ok z (blocked _ hu) he).2.1⟩
    · intro z hz w hw h
      obtain ⟨hu,hc⟩ := mem_sigma.mp hz
      obtain ⟨hv,hd⟩ := mem_sigma.mp hw
      exact A.inject S ok z w (blocked _ hu) (mem_range.mp hc)
        (blocked _ hv) (mem_range.mp hd) h
  simpa only [card_sigma, card_range] using bound

variable [Fintype I]

theorem firstSide (A B : Side I k) (S T : Finset I) (h : Best A B S T)
    (comp : ∀ i, A.a i + B.a i = k) :
    (S ∪ T)ᶜ.card * k ≤ ∑ j ∈ S \ T, B.a j := by
  classical
  let D := (S ∪ T)ᶜ
  let U := univ.filter (fun i : I =>
    ∃ T', Best A B S T' ∧ S \ T' = S \ T ∧ i ∉ S ∪ T')
  have memU (i : I) : i ∈ U ↔
      ∃ T', Best A B S T' ∧ S \ T' = S \ T ∧ i ∉ S ∪ T' := by simp [U]
  have sub : D ⊆ U := by
    intro i hi
    exact (memU i).mpr ⟨T,h,rfl,mem_compl.mp hi⟩
  have HB (i : I) (hi : i ∈ D) : i ∉ T ∪ S := by
    rw [union_comm]
    exact mem_compl.mp hi
  have bnd := ticketCount B T D (U \ D) h.2.1
    (fun i hi => h.symm.block (HB i hi)) (by
      intro z hz hv
      obtain ⟨hs,hm,hb,he⟩ := h.symm.exchange z (HB _ hz) hv
      have hn : (B.route T z).1 ∉ D := by
        intro hh
        exact HB _ hh (mem_union_left _ (mem_sdiff.mp hs).1)
      rw [union_comm] at hm
      exact mem_sdiff.mpr ⟨(memU _).mpr ⟨_,hb.symm,he,hm⟩,hn⟩)
  have up := ticketCount A S U (S \ T) h.1 (by
      intro i hi
      obtain ⟨_,hh,_,hu⟩ := (memU i).mp hi
      exact hh.block hu) (by
      intro z hz hv
      obtain ⟨_,hh,he,hu⟩ := (memU _).mp hz
      rw [← he]
      exact (hh.exchange z hu hv).1)
  have aux (i : I) : k - A.a i = B.a i := by have := comp i; omega
  have aux' (i : I) : k - B.a i = A.a i := by have := comp i; omega
  simp only [aux] at up
  simp only [aux'] at bnd
  have count : D.card * k = (∑ i ∈ D, A.a i) + ∑ i ∈ D, B.a i := by
    rw [← sum_add_distrib]
    simp [comp]
  change D.card * k ≤ _
  calc
    D.card * k = _ := count
    _ ≤ (∑ i ∈ D, A.a i) + ∑ i ∈ U \ D, A.a i := Nat.add_le_add_left bnd _
    _ = ∑ i ∈ U, A.a i := by rw [add_comm, sum_sdiff sub]
    _ ≤ _ := up

theorem bothSides (A B : Side I k) (S T : Finset I) (h : Best A B S T)
    (comp : ∀ i, A.a i + B.a i = k) :
    (S ∪ T)ᶜ.card * k ≤ ∑ j ∈ S \ T, B.a j ∧
    (S ∪ T)ᶜ.card * k ≤ ∑ j ∈ T \ S, A.a j := by
  refine ⟨firstSide A B S T h comp, ?_⟩
  rw [union_comm]
  exact firstSide B A T S h.symm (fun i => (Nat.add_comm _ _).trans (comp i))

#print axioms Best.exchange
#print axioms ticketCount
#print axioms bothSides
end LECC.PortRequests
