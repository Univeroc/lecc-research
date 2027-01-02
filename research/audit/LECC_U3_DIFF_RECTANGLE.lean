import LECC_U3_DIFF_COLUMNS
import LECC_U3_DIFF_OVERLAP
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
The full rectangle theorem, using the numeral assigned to a color only internally.
The edge lists and the port colors are arbitrary natural-number names, including zero.
The conclusion concerns the original names.
-/
namespace U3DiffOverlap.Rectangle

open Finset Columns

variable {k q h : ℕ}

abbrev Cell (k : ℕ) := Fin (k-1) × Fin k
abbrev Symbol := ℕ ⊕ ℕ

def Meets (a b : Cell k) : Prop := a.1 = b.1 ∨ a.2 = b.2

def Proper {C : Type*} (w : Cell k → C) : Prop :=
  ∀ a b, Meets a b → w a = w b → a = b

/-- Distinct actual names at the unhit positions. -/
def names (E : Fin k → Finset ℕ) (x : Fin k → ℕ) : Finset ℕ :=
  (univ.filter (fun i => x i ∉ E i)).image x

/-- Give all names in N the first consecutive positive numbers. -/
noncomputable def code (N : Finset ℕ) (c : ℕ) : ℕ :=
  if h : c ∈ N then (N.equivFin ⟨c,h⟩).val + 1 else N.card + c + 1

theorem positive (N : Finset ℕ) (c : ℕ) : 1 ≤ code N c := by
  unfold code
  split <;> omega

theorem injective (N : Finset ℕ) : Function.Injective (code N) := by
  intro a b eq
  unfold code at eq
  split at eq <;> split at eq
  · rename_i ha hb
    have v : N.equivFin ⟨a,ha⟩ = N.equivFin ⟨b,hb⟩ := Fin.ext (Nat.succ.inj eq)
    exact congrArg Subtype.val (N.equivFin.injective v)
  · rename_i ha _
    have := (N.equivFin ⟨a,ha⟩).isLt
    omega
  · rename_i _ hb
    have := (N.equivFin ⟨b,hb⟩).isLt
    omega
  · omega

theorem initial_segment (N : Finset ℕ) (t : ℕ) (pos : 1 ≤ t) (le : t ≤ N.card) :
    ∃ c ∈ N, code N c = t := by
  let n : Fin N.card := ⟨t-1, by omega⟩
  let a := N.equivFin.symm n
  refine ⟨a.val, a.property, ?_⟩
  rw [code, dite_eq_left a.property]
  change (N.equivFin (N.equivFin.symm n)).val + 1 = t
  rw [Equiv.apply_symm_apply]
  exact Nat.sub_add_cancel pos

variable (E : Fin k → Finset ℕ) (x : Fin k → ℕ)

noncomputable def veto (i : Fin k) : ℕ :=
  if x i ∈ E i then 0 else code (names E x) (x i)

noncomputable def banned (q : ℕ) (i : Fin k) : Symbol :=
  if x i ∈ E i then Sum.inl (x i) else Sum.inr (min (veto E x i) q)

/-- Candidate symbols before possibly dropping an arbitrary entry when q = 0. -/
noncomputable def allowed (q : ℕ) (i : Fin k) : Finset Symbol :=
  ((E i).disjSum (Icc 1 q)).erase (banned E x q i)

theorem enough (size : ∀ i, (E i).card + q = k) (i : Fin k) :
    k-1 ≤ (allowed E x q i).card := by
  rw [allowed, card_erase_eq_ite, card_disjSum, Nat.card_Icc]
  have := size i
  split <;> omega

theorem missing (hk : 2 ≤ k) (none : ∀ c, ∃ i, c ∉ E i)
    (many : q ≤ (names E x).card) (v : Symbol) : ∃ i, v ∉ allowed E x q i := by
  cases v with
  | inl c =>
    obtain ⟨i, hi⟩ := none c
    exact ⟨i, fun hv => hi (inl_mem_disjSum.mp (mem_erase.mp hv).2)⟩
  | inr t =>
    by_cases valid : t ∈ Icc 1 q
    · obtain ⟨pos, le⟩ := mem_Icc.mp valid
      obtain ⟨c, hc, eq⟩ := initial_segment (names E x) t pos (le.trans many)
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have free := (mem_filter.mp hi).2
      have ban : banned E x q i = Sum.inr t := by
        rw [banned, ite_eq_right free, veto, ite_eq_right free, eq, min_eq_left le]
      exact ⟨i, fun hv => (mem_erase.mp hv).1 ban.symm⟩
    · exact ⟨⟨0, by omega⟩, fun hv => valid (inr_mem_disjSum.mp (mem_erase.mp hv).2)⟩

/-- Construct one symbol at every cell, with no row or column repetition. -/
theorem arrange (hk : 2 ≤ k) (size : ∀ i, (E i).card + q = k)
    (none : ∀ c, ∃ i, c ∉ E i) (many : q ≤ (names E x).card) :
    ∃ A : Cell k → Symbol, Proper A ∧ ∀ e, A e ∈ allowed E x q e.2 := by
  classical
  have choices (i) : ∃ S ⊆ allowed E x q i, S.card = k-1 :=
    exists_subset_card_eq (enough E x size i)
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice choices
  have right (v) : (occ P v).card ≤ k-1 := by
    obtain ⟨i, hi⟩ := missing E x hk none many v
    have strict : occ P v ⊂ univ := by
      refine ⟨subset_univ _, fun rev => hi ((hP i).1 ?_)⟩
      exact (mem_occ (P := P)).mp (rev (mem_univ i))
    have h := card_lt_card strict
    rw [card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨W, hW⟩ := decompose (k-1) P (fun i => (hP i).2) right
  refine ⟨fun e => W e.1 e.2, ?_, fun e => (hP e.2).1 (hW.member e.1 e.2)⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ meet eq
  change W a i = W b j at eq
  change a = b ∨ i = j at meet
  rcases meet with h|h
  · subst b
    exact Prod.ext rfl (hW.row a eq)
  · subst j
    exact Prod.ext (hW.col i eq) rfl

def number : Symbol → ℕ
  | Sum.inl _ => 0
  | Sum.inr t => t

theorem real_ok {c : ℕ} {i : Fin k} (hv : Sum.inl c ∈ allowed E x q i) :
    c ∈ E i ∧ c ≠ x i := by
  have hc := inl_mem_disjSum.mp (mem_erase.mp hv).2
  refine ⟨hc, ?_⟩
  rintro rfl
  apply (mem_erase.mp hv).1
  rw [banned, ite_eq_left hc]

theorem virtual_ok {t : ℕ} {i : Fin k} (hv : Sum.inr t ∈ allowed E x q i) :
    1 ≤ t ∧ t ≤ q ∧ t ≠ min (veto E x i) q := by
  obtain ⟨pos, top⟩ := mem_Icc.mp (inr_mem_disjSum.mp (mem_erase.mp hv).2)
  refine ⟨pos, top, ?_⟩
  by_cases hit : x i ∈ E i
  · rw [veto, ite_eq_left hit]
    omega
  · intro eq
    apply (mem_erase.mp hv).1
    rw [banned, ite_eq_right hit, eq]

def virtuals (A : Cell k → Symbol) : Finset (Cell k) :=
  univ.filter (fun e => 1 ≤ number (A e))

theorem virtual_eq {A : Cell k → Symbol} {e : Cell k} (he : e ∈ virtuals A) :
    A e = Sum.inr (number (A e)) := by
  have h := (mem_filter.mp he).2
  cases eq : A e with
  | inl _ => simp [eq, number] at h
  | inr _ => rfl

def grid (q : ℕ) (A : Cell k → Symbol) (proper : Proper A)
    (allowedA : ∀ e, A e ∈ allowed E x q e.2) :
    Grid (Cell k) (Fin (k-1)) (Fin k) where
  edges := virtuals A
  row := Prod.fst
  col := Prod.snd
  num := fun e => number (A e)
  q := q
  pos := fun _ he => (mem_filter.mp he).2
  top := by
    intro e he
    have hm := allowedA e
    rw [virtual_eq he] at hm
    exact (virtual_ok E x hm).2.1
  unique := by
    intro a ha b hb meet eq
    exact proper a b meet ((virtual_eq ha).trans
      ((congrArg Sum.inr eq).trans (virtual_eq hb).symm))

variable (P : Fin (k-1) → Finset ℕ)

/-- Fill exactly the virtual cells by original row colors. -/
theorem fill (A : Cell k → Symbol) (proper : Proper A)
    (allowedA : ∀ e, A e ∈ allowed E x q e.2)
    (size : ∀ b, (P b).card = q) (apart : ∀ b i, Disjoint (P b) (E i)) :
    ∃ f : Cell k → ℕ,
      (∀ e ∈ virtuals A, f e ∈ P e.1 ∧ f e ≠ x e.2) ∧
      ∀ a ∈ virtuals A, ∀ b ∈ virtuals A, Meets a b → f a = f b → a = b := by
  let G := grid E x q A proper allowedA
  let N := names E x
  let L := fun b => (P b).image (code N)
  have lengths (b) : (L b).card = G.q := by
    unfold L
    rw [card_image_of_injective _ (injective N), size]
    rfl
  have pos (b) (c) (hc : c ∈ L b) : 1 ≤ c := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hc
    exact positive N u
  have miss (e) (he : e ∈ G.edges) :
      G.num e ≠ min (veto E x (G.col e)) G.q := by
    have hm := allowedA e
    rw [virtual_eq (A := A) he] at hm
    exact (virtual_ok E x hm).2.2
  obtain ⟨g, hg⟩ := Grid.solve_rows G L (veto E x) lengths pos miss
  have choices : ∀ e : Cell k, ∃ c, e ∈ virtuals A →
      c ∈ P e.1 ∧ code N c = g e ∧ c ≠ x e.2 := by
    intro e
    by_cases he : e ∈ virtuals A
    · obtain ⟨c, hc, eq⟩ := mem_image.mp (hg.allowed e he)
      refine ⟨c, fun _ => ⟨hc, eq, ?_⟩⟩
      intro same
      have outside : x e.2 ∉ E e.2 := fun h =>
        disjoint_left.mp (apart e.1 e.2) hc (same.symm ▸ h)
      apply hg.avoids e he
      change g e = veto E x e.2
      rw [veto, ite_eq_right outside, ← eq, same]
    · exact ⟨0, fun h => (he h).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice choices
  refine ⟨f, fun e he => ⟨(hf e he).1, (hf e he).2.2⟩, ?_⟩
  intro a ha b hb meet eq
  exact hg.proper a ha b hb meet
    ((hf a ha).2.1.symm.trans ((congrArg (code N) eq).trans (hf b hb).2.1))

/-- Normalized rectangle: P may include all colors common to the original columns. -/
theorem normalized (hk : 2 ≤ k) (sizeP : ∀ b, (P b).card = q)
    (sizeE : ∀ i, (E i).card + q = k) (none : ∀ c, ∃ i, c ∉ E i)
    (apart : ∀ b i, Disjoint (P b) (E i)) (many : q ≤ (names E x).card) :
    ∃ w : Cell k → ℕ, Proper w ∧ ∀ e, w e ∈ P e.1 ∪ E e.2 ∧ w e ≠ x e.2 := by
  obtain ⟨A, hA, allow⟩ := arrange E x hk sizeE none many
  obtain ⟨f, hf, pf⟩ := fill E x P A hA allow sizeP apart
  let w : Cell k → ℕ := fun e => Sum.elim id (fun _ => f e) (A e)
  have spec (e) : w e ≠ x e.2 ∧
      ((A e = Sum.inl (w e) ∧ w e ∈ E e.2) ∨
       (e ∈ virtuals A ∧ w e = f e ∧ w e ∈ P e.1)) := by
    have hm := allow e
    cases eq : A e with
    | inl c =>
      rw [eq] at hm
      obtain ⟨hc, ne⟩ := real_ok E x hm
      have val : w e = c := by simp [w, eq]
      exact ⟨val ▸ ne, Or.inl ⟨by rw [val], val ▸ hc⟩⟩
    | inr t =>
      rw [eq] at hm
      have pos := (virtual_ok E x hm).1
      have active : e ∈ virtuals A := mem_filter.mpr ⟨mem_univ _, by
        rw [eq]
        exact pos⟩
      have val : w e = f e := by simp [w, eq]
      obtain ⟨hc, ne⟩ := hf e active
      exact ⟨val ▸ ne, Or.inr ⟨active, val, val ▸ hc⟩⟩
  refine ⟨w, ?_, ?_⟩
  · intro a b meet eq
    rcases (spec a).2 with ⟨ra, ea⟩|⟨va, fa, pa⟩ <;>
      rcases (spec b).2 with ⟨rb, eb⟩|⟨vb, fb, pb⟩
    · exact hA a b meet (ra.trans ((congrArg Sum.inl eq).trans rb.symm))
    · exact (disjoint_left.mp (apart b.1 a.2) pb (eq ▸ ea)).elim
    · exact (disjoint_left.mp (apart a.1 b.2) pa (eq.symm ▸ eb)).elim
    · exact pf a va b vb meet (fa.symm.trans (eq.trans fb))
  · intro e
    refine ⟨mem_union.mpr ?_, (spec e).1⟩
    rcases (spec e).2 with r|v
    · exact Or.inr r.2
    · exact Or.inl v.2.2

variable (U : Fin (k-1) → Finset ℕ) (C : Fin k → Finset ℕ)

def common : Finset ℕ := (univ.biUnion C).filter (fun c => ∀ i, c ∈ C i)

def remainder (i : Fin k) : Finset ℕ := C i \ common C

theorem common_sub (i : Fin k) : common C ⊆ C i :=
  fun _ hc => (mem_filter.mp hc).2 i

theorem remainder_empty (hk : 2 ≤ k) (c : ℕ) : ∃ i, c ∉ remainder C i := by
  by_contra no
  push Not at no
  have all (i) : c ∈ C i := (mem_sdiff.mp (no i)).1
  let j : Fin k := ⟨0, by omega⟩
  exact (mem_sdiff.mp (no j)).2 (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨j, mem_univ _, all j⟩, all⟩)

/-- The full Theorem 1. No matching, numbering, assignment of rows or interior
coloring is assumed. Row palettes may overlap, as may column palettes. -/
theorem rectangle (hk : 2 ≤ k) (sizeU : ∀ b, (U b).card = h)
    (sizeC : ∀ i, (C i).card + h = k) (apart : ∀ b i, Disjoint (U b) (C i))
    (many : h + (common C).card ≤ (names (remainder C) x).card) :
    ∃ w : Cell k → ℕ, Proper w ∧ ∀ e, w e ∈ U e.1 ∪ C e.2 ∧ w e ≠ x e.2 := by
  let Q := fun b => U b ∪ common C
  let r := h + (common C).card
  have lenQ (b) : (Q b).card = r := by
    have disj : Disjoint (U b) (common C) :=
      Disjoint.mono_right (common_sub C ⟨0, by omega⟩) (apart b _)
    rw [show Q b = U b ∪ common C from rfl, card_union_of_disjoint disj, sizeU]
  have lenE (i) : (remainder C i).card + r = k := by
    have le := card_le_card (common_sub C i)
    have s := sizeC i
    unfold remainder r
    rw [card_sdiff_of_subset (common_sub C i)]
    omega
  have disj (b i) : Disjoint (Q b) (remainder C i) := by
    rw [disjoint_left]
    intro c hc hm
    obtain ⟨hC, hN⟩ := mem_sdiff.mp hm
    rcases mem_union.mp hc with hU|hT
    · exact disjoint_left.mp (apart b i) hU hC
    · exact hN hT
  obtain ⟨w, hw, aw⟩ := normalized (remainder C) x Q hk lenQ lenE
    (remainder_empty C hk) disj many
  refine ⟨w, hw, fun e => ⟨mem_union.mpr ?_, (aw e).2⟩⟩
  rcases mem_union.mp (aw e).1 with hQ|hE
  · rcases mem_union.mp hQ with hU|hT
    · exact Or.inl hU
    · exact Or.inr (common_sub C e.2 hT)
  · exact Or.inr (mem_sdiff.mp hE).1

#print axioms injective
#print axioms initial_segment
#print axioms missing
#print axioms arrange
#print axioms fill
#print axioms normalized
#print axioms rectangle

end U3DiffOverlap.Rectangle
