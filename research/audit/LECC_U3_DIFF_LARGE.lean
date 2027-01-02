import LECC_U3_DIFF_REALIZE

/-! Bipartite decomposition with a full active palette. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {I : Type} {n : ℕ} {P : Finset ℕ} {x : Word n} {L : Lists n}
    {b : Row n} {i : Col n} {a : ℕ} {w : Cell n → ℕ}
    {D : I → Finset ℕ} {F : Col n → I → ℕ}

def allCols (n : ℕ) (_ : Row n) : Finset (Col n) := univ

theorem all_used (size : ∀ r, (D r).card = n+1) (sol : Columns.Board D F)
    (r : I) (m : a ∈ D r) : ∃ j, F j r = a := by
  have eq : univ.image (fun j => F j r) = D r := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z mz
      obtain ⟨j,_,rfl⟩ := mem_image.mp mz
      exact sol.member _ _
    rw [card_image_of_injective _ (sol.col r),size,card_univ,Fintype.card_fin]
  rw [← eq] at m
  obtain ⟨j,_,e⟩ := mem_image.mp m
  exact ⟨j,e⟩

theorem reindex (sol : Columns.Board D F)
    (r : Row n → I) (hr : Function.Injective r) (dom : ∀ b, D (r b) = synth L P b)
    (t : Col n → Col n) (ht : Function.Injective t)
    (avoid : ∀ b i, x i ∈ base L b → F (t i) (r b) ≠ code P (x i)) :
    Provisional L x P (allCols n) (fun e => F (t e.2) (r e.1)) := by
  refine ⟨?_,fun b i _ => avoid b i,?_⟩
  · intro b i _
    rw [← dom]
    exact sol.member _ _
  rintro ⟨b,i⟩ _ ⟨d,j⟩ _ meet same
  change b = d ∨ i = j at meet
  rcases meet with rfl|rfl
  · exact Prod.ext rfl (ht (sol.col _ same))
  exact Prod.ext (hr (sol.row _ same)) rfl

theorem Provisional.capacity (pr : Provisional L x P (allCols n) w) (b : Row n) :
    (blank L P (allCols n) w b).card ≤ gap L b := by
  have cap := pr.count b (tokens P (gap L b)) (fun _ _ m => m)
  simpa [token_size,allCols] using cap

theorem Provisional.full (pr : Provisional L x P (allCols n) w)
    (sz : Normalize.lengths L) (ok : ∀ i, free L x b i) :
    Room L x b (blank L P (allCols n) w b) := by
  intro H sub
  rcases H.eq_empty_or_nonempty with e|⟨i,m⟩
  · simp [e]
  have le := (card_le_card sub).trans (pr.capacity b)
  rw [← full_size sz (ok i)] at le
  exact le.trans (card_le_card fun _ h => mem_biUnion.mpr ⟨i,m,h⟩)

theorem large (sz : Normalize.lengths L) (fixed : Fixed L univ)
    (eq : P = palette L x) (big : n < P.card) : Extends L x := by
  have sub : P ⊆ univ.image x := by rw [eq]; exact inter_subset_left
  have count := card_le_card sub
  have up : (univ.image x).card ≤ (univ : Finset (Col n)).card := card_image_le
  rw [card_univ,Fintype.card_fin] at up
  have sizeP : P.card = n+1 := by omega
  have px := eq_of_subset_of_card_le sub (by omega)
  have inj : Function.Injective x := by
    apply Set.injOn_univ.mp
    rw [← coe_univ]
    apply card_image_iff.mp
    rw [← px,card_univ,Fintype.card_fin,sizeP]
  have mem (i) : x i ∈ P := by rw [px]; exact mem_image_of_mem x (mem_univ i)
  let D : Option (Row n) → Finset ℕ := fun
    | none => P.image (code P)
    | some b => synth L P b
  have size (r) : (D r).card = n+1 := by
    cases r
    · exact (card_image_of_injective _ (code.injective P)).trans sizeP
    exact names_size sz _ _
  have bound (z) : (Columns.occ D z).card ≤ n+1 := by
    simpa only [Fintype.card_option,Row,Fintype.card_fin] using
      card_le_univ (Columns.occ D z)
  obtain ⟨F,h⟩ := Columns.decompose (n+1) D size bound
  choose t matchx using fun i => all_used size h none
    (show code P (x i) ∈ D none from mem_image_of_mem (code P) (mem i))
  have ht : Function.Injective t := by
    intro i j e
    apply inj
    apply code.injective P
    rw [← matchx,← matchx,e]
  have avoid (b : Row n) (i) (_ : x i ∈ base L b) : F (t i) (some b) ≠ code P (x i) := by
    rw [← matchx]
    exact fun same => Option.some_ne_none b (h.row _ same)
  have pr := reindex h some (Option.some_injective _) (fun _ => rfl) t ht avoid
  exact pr.actual fixed fun b => pr.full sz fun i => fixed.all b i (eq ▸ mem i)

theorem choose_cols (good : Col n → Col n → Prop) (one : ∀ i, ∃ j, good i j)
    (two : ∀ i j, i ≠ j → ∀ t, good i t ∨ good j t) :
    ∃ g : Equiv.Perm (Col n), ∀ i, good i (g i) := by
  obtain ⟨g,_,h⟩ := row_permutation (n := n+1) ∅ ∅ rfl good (by
    intro i _
    obtain ⟨j,m⟩ := one i
    exact ⟨j,notMem_empty _,m⟩) two (fun _ m => (notMem_empty _ m).elim)
  exact ⟨g,h⟩

theorem pair_cols {a b i j : Col n} {Y : Type} (p : Col n → Y)
    (diff : a ≠ b) (ne : p i ≠ p j) :
    ∃ g : Equiv.Perm (Col n), p (g a) ≠ p (g b) := by
  let good (u v : Col n) := (u = a → p v = p i) ∧ (u = b → p v ≠ p i)
  have one (u) : ∃ v, good u v := by
    by_cases eq : u = b
    · subst u
      exact ⟨j,fun e => (diff e.symm).elim,fun _ => ne.symm⟩
    exact ⟨i,fun _ => rfl,fun e => (eq e).elim⟩
  have two (u v) (d : u ≠ v) (z) : good u z ∨ good v z := by
    by_cases e : p z = p i
    · by_cases h : u = b
      · exact Or.inr ⟨fun _ => e, fun m => (d (h.trans m.symm)).elim⟩
      exact Or.inl ⟨fun _ => e,fun m => (h m).elim⟩
    by_cases h : u = a
    · exact Or.inr ⟨fun m => (d (h.trans m.symm)).elim,fun _ => e⟩
    exact Or.inl ⟨fun m => (h m).elim,fun _ => e⟩
  obtain ⟨g,h⟩ := choose_cols good one two
  exact ⟨g,fun same => (h b).2 rfl (same.symm.trans ((h a).1 rfl))⟩

#print axioms pair_cols
#print axioms reindex
#print axioms large
end U3DiffPrivate.RowCore
end
