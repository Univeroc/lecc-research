import LECC_U3_DIFF_LARGE

/-! The opposite extreme, with no port color in a row core. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L : Lists n}
    {b : Row n} {i : Col n} {w : Cell n → ℕ} {F : Col n → Row n → ℕ}

def NoFault (L : Lists n) (x : Word n) :=
  ∀ b, gap L b = 1 → ∃ i, free L x b i

theorem variation (sz : Normalize.lengths L) (no : NoFault L x)
    (bad : ∀ i, ¬ free L x b i) :
    1 < gap L b ∧ ∃ i j, priv L x b i ≠ priv L x b j := by
  have m : x 0 ∈ avail L b 0 := not_not.mp (bad _)
  have big : 1 < gap L b := by
    have pos := card_pos.mpr (show (avail L b 0).Nonempty from ⟨_,m⟩)
    rw [avail_size sz] at pos
    by_contra! small
    obtain ⟨i,ok⟩ := no b (by omega)
    exact bad i ok
  refine ⟨big,?_⟩
  by_contra! same
  have size := short_size sz x b 0
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < (priv L x b 0).card from by omega)
  apply (mem_avail.mp (mem_priv.mp ma).2).2
  apply mem_base.mpr
  intro i
  rw [same 0 i] at ma
  exact (mem_avail.mp (mem_priv.mp ma).2).1

theorem prefer (fixed : Fixed L univ) (h : Columns.Board (synth L P) F)
    (safe : ∀ b, ∃ i, free L x b i) :
    ∃ g : Equiv.Perm (Col n), ∀ i b, F i b = 1 → free L x b (g i) := by
  let good (i j : Col n) := ∀ b, F i b = 1 → free L x b j
  have one (i) : ∃ j, good i j := by
    by_cases hit : ∃ b, F i b = 1
    · obtain ⟨b,mb⟩ := hit
      obtain ⟨j,ok⟩ := safe b
      exact ⟨j,fun d md => (h.row i (mb.trans md.symm)) ▸ ok⟩
    exact ⟨0,fun b mb => (hit ⟨b,mb⟩).elim⟩
  have two (i j) (ne : i ≠ j) (z) : good i z ∨ good j z := by
    by_cases ok : good i z
    · exact Or.inl ok
    unfold good at ok
    push Not at ok
    obtain ⟨b,mb,no⟩ := ok
    refine Or.inr fun d md => (fixed.one x b d ?_ z).resolve_left no
    intro eq
    subst d
    exact ne (h.col b (mb.trans md.symm))
  exact choose_cols good one two

theorem small (sz : Normalize.lengths L) (fixed : Fixed L univ)
    (empty : palette L x = ∅) (no : NoFault L x) : Extends L x := by
  let D := synth L ∅
  have size (r) : (D r).card = n+1 := names_size sz _ _
  have bound (z) : (Columns.occ D z).card ≤ n+1 := by
    have le := card_le_univ (Columns.occ D z)
    rw [Fintype.card_fin] at le
    omega
  obtain ⟨F,h⟩ := Columns.decompose _ D size bound
  let W (g : Equiv.Perm (Col n)) := fun e : Cell n => F (g.symm e.2) e.1
  have pr (g : Equiv.Perm (Col n)) : Provisional L x ∅ (allCols n) (W g) := by
    refine reindex h id Function.injective_id (fun _ => rfl) g.symm g.symm.injective ?_
    intro b i hit
    have on := (mem_palette.mpr ⟨⟨i,rfl⟩,b,hit⟩ : x i ∈ palette L x)
    rw [empty] at on
    exact (notMem_empty _ on).elim
  have bl (g : Equiv.Perm (Col n)) (b : Row n) (i : Col n)
      (tmp : F i b ∈ tokens ∅ (gap L b)) :
      g i ∈ blank L ∅ (allCols n) (W g) b := by
    apply mem_blank.mpr
    exact Or.inr (by simpa only [W,Equiv.symm_apply_apply] using tmp)
  by_cases safe : ∀ b, ∃ i, free L x b i
  · obtain ⟨g,m⟩ := prefer fixed h safe
    apply (pr g).actual fixed
    intro b
    apply enough_room sz ((pr g).capacity b)
    intro pos
    have tmp := token_one (P := ∅) pos
    obtain ⟨i,eq⟩ := all_used size h b (mem_union.mpr (Or.inr tmp))
    exact Or.inl ⟨_,bl g b i (eq ▸ tmp),m _ _ eq⟩
  push Not at safe
  obtain ⟨b,bad⟩ := safe
  obtain ⟨big,i,j,ne⟩ := variation sz no bad
  have many := big
  rw [← token_size ∅ (gap L b)] at many
  obtain ⟨a,ma,c,mc,diff⟩ := one_lt_card.mp many
  obtain ⟨u,eu⟩ := all_used size h b (mem_union.mpr (Or.inr ma))
  obtain ⟨v,ev⟩ := all_used size h b (mem_union.mpr (Or.inr mc))
  have uv : u ≠ v := fun e => diff (eu.symm.trans ((congrArg (fun r => F r b) e).trans ev))
  obtain ⟨g,pair⟩ := pair_cols (priv L x b) uv ne
  apply (pr g).actual fixed
  intro d
  by_cases eq : b = d
  · subst d
    apply enough_room sz ((pr g).capacity b)
    intro _
    exact Or.inr ⟨_,bl g b u (eu ▸ ma),_,bl g b v (ev ▸ mc),pair⟩
  exact (pr g).full sz (fun t => (fixed.one x b d eq t).resolve_left (bad _))

#print axioms variation
#print axioms prefer
#print axioms small
end U3DiffPrivate.RowCore
end
