import LECC_SEED_DIAGONAL
/-!
# A color with nonzero multiplicity in a block
-/
namespace LECC.SeedPoles
open Finset

variable {n : Nat}
abbrev Palette (n : Nat) := Fin n → Finset ℕ

def freq (P : Palette n) (c : ℕ) : R := ∑ i, if c ∈ P i then 1 else 0
def Detected (P : Palette n) := ∃ c, freq P c ≠ 0

theorem byLength {P : Palette n} (h : (∑ i, ((P i).card : R)) ≠ 0) : Detected P := by
  let S := univ.biUnion P
  have aux (i : Fin n) : (∑ c ∈ S, (if c ∈ P i then 1 else 0 : R)) = ((P i).card : R) := by
    rw [sum_boole]
    have he : {c ∈ S | c ∈ P i} = P i := by
      ext c
      exact mem_filter.trans ⟨fun z => z.2, fun h => ⟨mem_biUnion.mpr ⟨i,mem_univ _,h⟩,h⟩⟩
    rw [he]
  by_contra hn
  have hall (c : ℕ) : freq P c = 0 := by
    by_contra bad
    exact hn ⟨c,bad⟩
  apply h
  simp only [← aux]
  rw [sum_comm]
  exact sum_eq_zero (fun c _ => hall c)

theorem byShort {P : Palette n} (x : Fin n) (small : (P x).card = 2)
    (full : ∀ i, i ≠ x → (P i).card = 3) : Detected P := by
  apply byLength
  rw [sum_eq_single x]
  · rw [small]
    decide +kernel
  · intro i _ ne; rw [full i ne]; decide +kernel
  · simp

theorem bySingle {P : Palette 1} (h : (P 0).Nonempty) : Detected P := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  unfold freq
  rw [Fin.sum_univ_one,ite_eq_left hc]
  decide +kernel

theorem byOutside {P : Palette (n+2)} {c : ℕ} (hit : c ∈ P 0 ∨ c ∈ P 1)
    (miss : ∀ i : Fin (n+2), 2 ≤ i.val → c ∉ P i) : Detected P := by
  have aux (i : Fin n) : (if c ∈ P i.succ.succ then (1 : R) else 0) = 0 :=
    ite_eq_right (miss _ (by simp))
  refine ⟨c,?_⟩
  unfold freq
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [aux,sum_const_zero,add_zero]
  change ((if c ∈ P 0 then 1 else 0 : R) + (if c ∈ P 1 then 1 else 0)) ≠ 0
  by_cases h0 : c ∈ P 0
  · by_cases h1 : c ∈ P 1
    · rw [ite_eq_left h0,ite_eq_left h1]; decide +kernel
    · rw [ite_eq_left h0,ite_eq_right h1]; decide +kernel
  · rw [ite_eq_right h0,ite_eq_left (hit.resolve_left h0)]; decide +kernel

theorem byPrivate {P : Palette (n+2)} (x y : ℕ) (full : (P 0).card = 3)
    (h : ∀ i : Fin (n+2), 2 ≤ i.val → ∀ c ∈ P 0, c ∈ P i → c = x ∨ c = y) :
    Detected P := by
  have ne : ¬ P 0 ⊆ {x,y} := by
    intro sub
    have le := card_le_card sub
    have bound := card_insert_le x ({y} : Finset ℕ)
    rw [card_singleton] at bound
    omega
  obtain ⟨c,hc,exc⟩ := not_subset.mp ne
  apply byOutside (Or.inl hc)
  intro i hi member
  exact exc (by simpa using h i hi c hc member)

theorem byBundle {P : Palette 4} {S : Finset ℕ}
    (p0 : (P 0).card = 3) (p1 : (P 1).card = 3)
    (hs : S.card = 3) (two : P 2 = S) (three : P 3 = S) : Detected P := by
  have em (c : ℕ) (hc : c ∉ S) : ∀ i : Fin (2+2), 2 ≤ i.val → c ∉ P i := by
    intro i hi
    change Fin 4 at i
    have e : i = 2 ∨ i = 3 := by omega
    rcases e with rfl|rfl <;> simp [two,three,hc]
  by_cases a : P 0 ⊆ S
  · by_cases b : P 1 ⊆ S
    · have e0 := eq_of_subset_of_card_le a (le_of_eq (hs.trans p0.symm))
      have e1 := eq_of_subset_of_card_le b (le_of_eq (hs.trans p1.symm))
      obtain ⟨c,hc⟩ := card_pos.mp (show 0 < S.card by omega)
      refine ⟨c,?_⟩
      have he : ∀ i, P i = S := by
        intro i
        have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases d with rfl|rfl|rfl|rfl <;> assumption
      simp only [freq,he,ite_eq_left hc,sum_const,card_univ,Fintype.card_fin]
      decide +kernel
    · obtain ⟨c,hc,out⟩ := not_subset.mp b
      exact byOutside (Or.inr hc) (em c out)
  · obtain ⟨c,hc,out⟩ := not_subset.mp a
    exact byOutside (Or.inl hc) (em c out)

variable {I : Type} [Fintype I] [DecidableEq I] {N : I → ℕ} {A : I → I → R}
  {B : Block (fun i => Fin (N i))} {Z : (i : I) → Fin (N i)} {gain : I → R}

theorem Transfer.single (h : Transfer A B Z gain) {i : I}
    (row : HasRow A (delta i)) {L : (i : I) → Palette (N i)} (w : Detected (L i)) :
    ¬ ∀ c, Kills B (col L c) :=
  excludeUnit row h.blocks w

#print axioms byLength
#print axioms byShort
#print axioms bySingle
#print axioms byOutside
#print axioms byPrivate
#print axioms byBundle
#print axioms Transfer.single
end LECC.SeedPoles
