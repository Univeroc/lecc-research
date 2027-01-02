import LECC_U3_DIFF_RECTANGLE
import LECC_STAR_PORTS

/-!
Strict reduction of a K_(k-1,k) fragment with arbitrary overlapping row sets.
An injection σ labels the columns that actually have an exterior arm.
The ordinary arm colors need not be given as a separate injection.
-/
namespace U3DiffOverlap.Shrink

open Finset LECC.Ports
open U3DiffOverlap.Rectangle

variable {k h r : ℕ} {I V D : Type}

abbrev Node (k : ℕ) := Fin (k-1) ⊕ Fin k

def edge (e : Cell k) : Sym2 (Node k) := s(Sum.inl e.1, Sum.inr e.2)

def attach (σ : I → Fin k) (i : I) : Node k := Sum.inr (σ i)

/-- The original port colors are respected. -/
theorem fit_inner (σ : I → Fin k) (inj : Function.Injective σ)
    (x : I → ℕ) (w : Cell k → ℕ) (proper : Rectangle.Proper w)
    (avoid : ∀ i e, σ i = e.2 → w e ≠ x i) : Fits edge (attach σ) x w := by
  refine ⟨?_, ?_, ?_⟩
  · rintro a b ⟨ne, v, ha, hb⟩ eq
    apply ne
    apply proper _ _ _ eq
    cases v with
    | inl b =>
      simp [edge] at ha hb
      exact Or.inl (ha.symm.trans hb)
    | inr i =>
      simp [edge] at ha hb
      exact Or.inr (ha.symm.trans hb)
  · exact fun _ _ ne eq => (ne (inj (Sum.inr.inj eq))).elim
  · intro i e mem
    simp [edge, attach] at mem
    exact (avoid i e mem).symm

/-- All internal rows use the whole ordinary palette. Each color therefore
misses exactly one column and can occur on at most one actual arm. -/
theorem ordinary_distinct (g : D → Sym2 V) (o : I → V) (σ : I → Fin k)
    (inj : Function.Injective σ)
    (s : (D ⊕ I) ⊕ Cell k → ℕ) (hr : LECC.General.Proper (join g o edge (attach σ)) s)
    (bd : ∀ e, s e < k) : Function.Injective (fun i => s (.inl (.inr i))) := by
  let A := fun (b : Fin (k-1)) (i : Fin k) => s (.inr (b,i))
  have row (b) : Function.Injective (A b) := by
    intro i j eq
    by_contra ne
    exact hr (.inr (b,i)) (.inr (b,j))
      ⟨by simpa using ne, Sum.inr (Sum.inl b), by simp [join,edge],
        by simp [join,edge]⟩ eq
  have col (i) : Function.Injective (fun b => A b i) := by
    intro b c eq
    by_contra ne
    exact hr (.inr (b,i)) (.inr (c,i))
      ⟨by simpa using ne, Sum.inr (Sum.inr i), by simp [join,edge],
        by simp [join,edge]⟩ eq
  have forbid (b) (i) : A b (σ i) ≠ s (.inl (.inr i)) := by
    exact hr (.inr (b,σ i)) (.inl (.inr i)) ⟨by simp, Sum.inr (Sum.inr (σ i)),
      by simp [join,edge], by simp [join,attach]⟩
  have full (b) : (univ.image (A b)) = range k := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨t, _, rfl⟩ := mem_image.mp hc
      exact mem_range.mpr (bd _)
    · rw [card_image_of_injective _ (row b), card_univ, Fintype.card_fin, card_range]
  intro i j same
  let a := s (.inl (.inr i))
  have hit (b) : ∃ t, A b t = a := by
    have hm : a ∈ univ.image (A b) := by
      rw [full]
      exact mem_range.mpr (bd _)
    obtain ⟨t, _, ht⟩ := mem_image.mp hm
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice hit
  have htInj : Function.Injective t := by
    intro b c eq
    apply col (t b)
    exact (ht b).trans ((eq.symm ▸ ht c).symm)
  have all : (univ.image t) = univ.erase (σ i) := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨b, _, rfl⟩ := mem_image.mp hp
      exact mem_erase.mpr ⟨fun eq => forbid b i (eq ▸ ht b), mem_univ _⟩
    · rw [card_image_of_injective _ htInj, card_erase_of_mem (mem_univ _),
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  apply inj
  by_contra ne
  have hm : σ j ∈ univ.image t := by
    rw [all]
    exact mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩
  obtain ⟨b, _, eq⟩ := mem_image.mp hm
  exact forbid b j ((show A b (σ j) = a from eq ▸ ht b).trans same)

variable [Fintype I]

/-- Fill missing ports by distinct, entirely new names. The full list of ports is
needed only temporarily, to apply the rectangle theorem. -/
theorem pad (σ : I → Fin k) (inj : Function.Injective σ)
    (E : Fin k → Finset ℕ) (P : I → Finset ℕ) (x : I → ℕ) :
    ∃ y : Fin k → ℕ, (∀ i, y (σ i) = x i) ∧
      score (fun i => P i \ E (σ i)) x + (k - Fintype.card I) ≤ (names E y).card := by
  classical
  let T := (univ.biUnion E) ∪ (univ.image x)
  let M := T.sup id
  let fresh := fun j : Fin k => M + 1 + j.val
  have fresh_inj : Function.Injective fresh := by
    intro a b eq
    unfold fresh at eq
    exact Fin.ext (by omega)
  have new (j) : fresh j ∉ T := by
    intro mem
    have le : fresh j ≤ M := le_sup (f := id) mem
    unfold fresh at le
    omega
  let y := Function.extend σ x fresh
  have on (i) : y (σ i) = x i := inj.extend_apply x fresh i
  let absent := (univ.image σ)ᶜ
  have off (j) (hj : j ∈ absent) : y j = fresh j := by
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact mem_compl.mp hj (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  let A := (univ.filter (fun i => x i ∈ P i \ E (σ i))).image x
  let B := absent.image fresh
  have seen : A ⊆ univ.image x := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro c ha hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact new j (mem_union.mpr (Or.inr (seen ha)))
  have sub : A ∪ B ⊆ names E y := by
    intro c hc
    rcases mem_union.mp hc with ha|hb
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have miss := (mem_sdiff.mp (mem_filter.mp hi).2).2
      exact mem_image.mpr ⟨σ i, mem_filter.mpr ⟨mem_univ _, by rw [on]; exact miss⟩, on i⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      have miss : y j ∉ E j := by
        rw [off j hj]
        exact fun hm => new j (mem_union.mpr (Or.inl
          (mem_biUnion.mpr ⟨j, mem_univ _, hm⟩)))
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, miss⟩, off j hj⟩
  have le := card_le_card sub
  have cnt : B.card = k - Fintype.card I := by
    unfold B absent
    rw [card_image_of_injective _ fresh_inj, card_compl, Fintype.card_fin,
      card_image_of_injective _ inj, card_univ]
  rw [card_union_of_disjoint disj, cnt] at le
  exact ⟨y, on, le⟩

def cut (σ : I → Fin k) (E : Fin k → Finset ℕ) (P : I → Finset ℕ)
    (r : ℕ) (i : I) : Finset ℕ :=
  if r ≤ k - Fintype.card I then P i else P i \ E (σ i)

/-- Exactly the score hypothesis used by LECC.Ports.strict. -/
theorem extend_score (σ : I → Fin k) (inj : Function.Injective σ)
    (E : Fin k → Finset ℕ) (P : I → Finset ℕ) (x : I → ℕ)
    (good : r - (k - Fintype.card I) ≤ score (cut σ E P r) x) :
    ∃ y : Fin k → ℕ, (∀ i, y (σ i) = x i) ∧ r ≤ (names E y).card := by
  obtain ⟨y, on, le⟩ := pad σ inj E P x
  refine ⟨y, on, ?_⟩
  by_cases few : r ≤ k - Fintype.card I
  · omega
  · have eq : cut σ E P r = fun i => P i \ E (σ i) := by
      funext i
      rw [cut, ite_eq_right few]
    rw [eq] at good
    omega

theorem internal_test (hk : 2 ≤ k) (σ : I → Fin k) (inj : Function.Injective σ)
    (P : I → Finset ℕ) (J : Cell k → Finset ℕ)
    (U : Fin (k-1) → Finset ℕ) (C : Fin k → Finset ℕ)
    (sizeU : ∀ b, (U b).card = h) (sizeC : ∀ i, (C i).card + h = k)
    (apart : ∀ b i, Disjoint (U b) (C i))
    (inc : ∀ e, U e.1 ∪ C e.2 ⊆ J e) :
    Extends edge (attach σ) P J (cut σ (remainder C) P (h + (common C).card))
      (h + (common C).card - (k - Fintype.card I)) := by
  intro x _ good
  obtain ⟨y, on, many⟩ := extend_score σ inj (remainder C) P x good
  obtain ⟨w, hw, aw⟩ := rectangle y U C hk sizeU sizeC apart many
  refine ⟨w, fit_inner σ inj x w hw ?_, fun e => inc e (aw e).1⟩
  intro i e eq
  rw [← on i, eq]
  exact (aw e).2

theorem cut_enough (σ : I → Fin k) (inj : Function.Injective σ)
    (E : Fin k → Finset ℕ) (P : I → Finset ℕ)
    (room : ∀ i, (E i).card + r = k) (ports : ∀ i, k ≤ (P i).card) (i : I) :
    k ≤ (cut σ E P r i).card + (Fintype.card I - (r - (k - Fintype.card I))) := by
  have d := Fintype.card_le_of_injective σ inj
  rw [Fintype.card_fin] at d
  have cap := ports i
  unfold cut
  split
  · omega
  · have le := card_le_card_sdiff_add_card (s := P i) (t := E (σ i))
    have eq := room (σ i)
    omega

variable [Fintype D]

/-- One genuine application of the smaller-edge hypothesis, for any outside graph,
arbitrary shared exterior endpoints, and any subset of the k columns used as ports. -/
theorem strict_reduction (hk : 2 ≤ k)
    (g : D → Sym2 V) (nl : ∀ e, ¬(g e).IsDiag)
    (o : I → V) (σ : I → Fin k) (inj : Function.Injective σ)
    (smaller : Smaller k (Fintype.card ((D ⊕ I) ⊕ Cell k)))
    (s : (D ⊕ I) ⊕ Cell k → ℕ)
    (hr : LECC.General.Proper (join g o edge (attach σ)) s) (bd : ∀ e, s e < k)
    (L : D → Finset ℕ) (P : I → Finset ℕ) (J : Cell k → Finset ℕ)
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (U : Fin (k-1) → Finset ℕ) (C : Fin k → Finset ℕ)
    (sizeU : ∀ b, (U b).card = h) (sizeC : ∀ i, (C i).card + h = k)
    (apart : ∀ b i, Disjoint (U b) (C i))
    (inc : ∀ e, U e.1 ∪ C e.2 ⊆ J e) :
    ∃ c, LECC.General.Proper (join g o edge (attach σ)) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  have : Nonempty (Cell k) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let r := h + (common C).card
  have room (i) : (remainder C i).card + r = k := by
    have le := card_le_card (common_sub C i)
    have eq := sizeC i
    unfold remainder r
    rw [card_sdiff_of_subset (common_sub C i)]
    omega
  have inside := internal_test hk σ inj P J U C sizeU sizeC apart inc
  have ord := ordinary_distinct g o σ inj s hr bd
  refine LECC.Ports.strict smaller nl hr bd ord large ports inside ?_ ?_
    (cut_enough σ inj (remainder C) P room ports)
  · intro i
    unfold cut
    split
    · exact Subset.rfl
    · exact sdiff_subset
  · have bound := room ⟨0, by omega⟩
    unfold r at bound
    omega

theorem removed (k : ℕ) (D I : Type) [Fintype D] [Fintype I] :
    Fintype.card ((D ⊕ I) ⊕ Cell k) = Fintype.card (D ⊕ I) + (k-1)*k := by
  simp [Cell, Fintype.card_sum, Fintype.card_prod]

#print axioms fit_inner
#print axioms ordinary_distinct
#print axioms pad
#print axioms extend_score
#print axioms internal_test
#print axioms cut_enough
#print axioms strict_reduction
#print axioms removed

end U3DiffOverlap.Shrink
