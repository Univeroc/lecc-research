import LECC_OMIT_SEPARATE

/-! # Reinsert the entire omitted matching after reserving a true colour -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

def Sol (g : E → Sym2 V) (L : E → Finset ℕ) :=
  ∃ c, Proper g c ∧ ∀ i, c i ∈ L i

structure Missing (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ) (D : Finset E) : Prop where
  size : ∀ i, (L i).card = 3
  gaps : ∀ i, i ∈ D ↔ a ∉ L i
  apart : Matching g D

structure Rows (g : E → Sym2 V) (D A B C : Finset E) : Prop where
  first : Matching g A
  second : Matching g B
  third : Matching g C
  allowed : ∀ i ∈ A ∪ B ∪ C, i ∉ D
  cover : ∀ i, i ∉ D → i ∈ A ∪ B ∪ C

def residual (L : E → Finset ℕ) (a : ℕ) (i : E) := (L i).erase a

theorem Rows.two (row : Rows g D A B C) (M : Missing g L a D)
    (i) (hi : i ∈ B ∪ C) : (residual L a i).card = 2 := by
  have full := row.allowed i (by rw [union_assoc]; exact mem_union_right _ hi)
  have ai := not_not.mp (mt (M.gaps i).mpr full)
  rw [residual,card_erase_of_mem ai,M.size]

theorem Rows.restore (row : Rows g D A B C) (M : Missing g L a D)
    (good : Good g (residual L a) (B ∪ C) c)
    (free : ∀ e ∈ D, Available g L (B ∪ C) c e) : Sol g L := by
  have ex (e) : ∃ t, e ∈ D → t ∈ L e ∧ ∀ j ∈ nb g (B ∪ C) e, t ≠ c j := by
    by_cases he : e ∈ D
    · obtain ⟨t,p⟩ := free _ he
      exact ⟨t,fun _ => p⟩
    exact ⟨0,fun h => False.elim (he h)⟩
  choose v hv using ex
  let d (i) := if i ∈ D then v i else if i ∈ B ∪ C then c i else a
  have atD (i) (hi : i ∈ D) : d i = v i := by simp [d,hi]
  have atH (i) (hi : i ∈ B ∪ C) : d i = c i := by
    have no := row.allowed i (by rw [union_assoc]; exact mem_union_right _ hi)
    simp only [d,ite_eq_right no,ite_eq_left hi]
  have outer (i) (ni : i ∉ D) (nh : i ∉ B ∪ C) : d i = a ∧ i ∈ A := by
    have hit := row.cover i ni
    rw [union_assoc] at hit
    exact ⟨by simp only [d,ite_eq_right ni,ite_eq_right nh],(mem_union.mp hit).resolve_right nh⟩
  have fromD (i j) (hi : i ∈ D) (ij : Adj g i j) : d i ≠ d j := by
    have nj : j ∉ D := fun t => M.apart _ hi _ t ij
    rw [atD _ hi]
    by_cases jh : j ∈ B ∪ C
    · rw [atH _ jh]
      exact (hv i hi).2 j (mem_nb.mpr ⟨jh,ij⟩)
    rw [(outer _ nj jh).1]
    exact fun eq => (M.gaps i).mp hi (eq ▸ (hv i hi).1)
  have fromH (i j) (hi : i ∈ B ∪ C) (nj : j ∉ D) (ij : Adj g i j) : d i ≠ d j := by
    rw [atH _ hi]
    by_cases jh : j ∈ B ∪ C
    · rw [atH _ jh]
      exact good.2 _ hi _ jh ij
    rw [(outer _ nj jh).1]
    exact (mem_erase.mp (good.1 i hi)).1
  refine ⟨d,?_,?_⟩
  · intro i j ij
    by_cases it : i ∈ D
    · exact fromD _ _ it ij
    by_cases jt : j ∈ D
    · exact (fromD _ _ jt (rev ij)).symm
    by_cases ih : i ∈ B ∪ C
    · exact fromH _ _ ih jt ij
    by_cases jh : j ∈ B ∪ C
    · exact (fromH _ _ jh it (rev ij)).symm
    exact False.elim (row.first _ (outer _ it ih).2 _ (outer _ jt jh).2 ij)
  intro i
  by_cases it : i ∈ D
  · rw [atD _ it]
    exact (hv i it).1
  by_cases ih : i ∈ B ∪ C
  · rw [atH _ ih]
    exact (mem_erase.mp (good.1 _ ih)).2
  rw [(outer _ it ih).1]
  exact not_not.mp (mt (M.gaps i).mpr it)

def hard (g : E → Sym2 V) (D H : Finset E) :=
  D.filter fun e => 2 < (nb g H e).card

theorem Rows.easy [Fintype E] (row : Rows g D A B C) (M : Missing g L a D)
    (small : ∀ e ∈ D, (nb g (B ∪ C) e).card ≤ 2) : Sol g L := by
  obtain ⟨c,good⟩ := row.second.solve row.third Subset.rfl (row.two M)
  exact row.restore M good (fun e he => atMostTwo (small _ he) (M.size _) c)

theorem Rows.start [Fintype E] (row : Rows g D A B C) (M : Missing g L a D)
    (gate : ∀ e ∈ hard g D (B ∪ C), Gate g (B ∪ C) e (ρ e) (ξ e) (η e))
    (sep : Separate g (B ∪ C) (hard g D (B ∪ C)) ρ) : Sol g L := by
  obtain ⟨c,good,free⟩ := sep.fill gate row.second row.third rfl
    (M.apart.sub (filter_subset ..)) (row.two M) (fun i _ => M.size i)
  apply row.restore M good
  intro e he
  by_cases high : 2 < (nb g (B ∪ C) e).card
  · exact free _ (mem_filter.mpr ⟨he,high⟩)
  exact atMostTwo (le_of_not_gt high) (M.size _) c

#print axioms Rows.restore
#print axioms Rows.easy
#print axioms Rows.start

end
end LECC.OmitRows
