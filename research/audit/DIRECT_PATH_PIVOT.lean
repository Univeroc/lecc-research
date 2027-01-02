import DIRECT_JOINT_PIVOT
namespace LECC.JointPivot
abbrev Steps := List (Finset ℕ × Finset ℕ)
def reach : Steps → ℕ → ℕ → Prop
  | [], x, z => x = z
  | (s,d)::p, x, z => ∃ y ∈ d, (x = y ∨ x ∉ s ∨ y ∉ s) ∧ reach p y z
def free : Steps → ℕ → ℕ → Prop
  | [], _, _ => False
  | (s,d)::p, x, z =>
    (∃ y ∈ d, (x ∉ s ∨ y ∉ s) ∧ reach p y z) ∨ (x ∈ d ∧ free p x z)
theorem subFree (p : Steps) (x z : ℕ) : free p x z → reach p x z := by
  induction p with
  | nil => simp [free]
  | cons a p ih =>
    obtain ⟨s,d⟩ := a
    rintro (⟨y,m,h,r⟩|⟨m,h⟩)
    · exact ⟨y,m,.inr h,r⟩
    · exact ⟨x,m,.inl rfl,ih h⟩
theorem offFree (p : Steps) (x z : ℕ) (ne : x ≠ z) : reach p x z → free p x z := by
  induction p with
  | nil => simp [reach,ne]
  | cons a p ih =>
    obtain ⟨s,d⟩ := a
    rintro ⟨y,m,e|h,r⟩
    · subst y
      exact .inr ⟨m,ih r⟩
    · exact .inl ⟨y,m,h,r⟩
def incl (p : Steps) (x y : ℕ) := ∀ z, free p x z → free p y z
theorem liftIncl (s d : Finset ℕ) (p : Steps) (x y : ℕ)
    (h : y ∉ s ∨ (x ∈ s ∧ (x ∉ d ∨ (y ∈ d ∧ incl p x y)))) :
    incl ((s,d)::p) x y := by
  intro z hz
  rcases h with out|⟨inside,ord⟩
  · obtain ⟨b,m,_,r⟩ := subFree _ _ _ hz
    exact .inl ⟨b,m,.inl out,r⟩
  rcases hz with ⟨b,m,e,r⟩|⟨m,r⟩
  · exact .inl ⟨b,m,.inr (e.resolve_left (not_not.mpr inside)),r⟩
  obtain ⟨my,i⟩ := ord.resolve_left (not_not.mpr m)
  exact .inr ⟨my,i z r⟩
theorem nested (p : Steps) (x y : ℕ) : incl p x y ∨ incl p y x := by
  induction p with
  | nil => left; simp [incl,free]
  | cons a p ih =>
    obtain ⟨s,d⟩ := a
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · by_cases mx : x ∈ d
        · by_cases my : y ∈ d
          · rcases ih with h|h
            · exact .inl (liftIncl _ _ _ _ _ (.inr ⟨hx,.inr ⟨my,h⟩⟩))
            · exact .inr (liftIncl _ _ _ _ _ (.inr ⟨hy,.inr ⟨mx,h⟩⟩))
          · exact .inr (liftIncl _ _ _ _ _ (.inr ⟨hy,.inl my⟩))
        · exact .inl (liftIncl _ _ _ _ _ (.inr ⟨hx,.inl mx⟩))
      · exact .inl (liftIncl _ _ _ _ _ (.inl hy))
    · exact .inr (liftIncl _ _ _ _ _ (.inl hx))
theorem jointPaths {I : Type} (p : I → Steps) (W : Finset ℕ) (ne : W.Nonempty)
    (rank : ℕ → ℕ) (incoming : ∀ i x, x ∈ W → ∃ y ∈ W, reach (p i) y x)
    (order : ∀ i x y, x ∈ W → y ∈ W → rank x ≤ rank y → incl (p i) y x) :
    ∃ x ∈ W, ∀ i, reach (p i) x x :=
  joint W ne (fun i => reach (p i)) (fun i => free (p i)) rank
    (fun i => subFree (p i)) (fun i => offFree (p i)) incoming order
#print axioms nested
#print axioms jointPaths
end LECC.JointPivot
namespace LECC.JointPivot
open scoped Classical
theorem onePath (p : Steps) (W : Finset ℕ) (ne : W.Nonempty)
    (incoming : ∀ x ∈ W, ∃ y ∈ W, reach p y x) :
    ∃ x ∈ W, reach p x x := by
  let B (x : ℕ) := W.filter (free p x)
  obtain ⟨x,hx,mx⟩ := W.exists_max_image (fun a => (B a).card) ne
  refine ⟨x,hx,?_⟩
  obtain ⟨y,hy,h⟩ := incoming x hx
  by_cases e : y = x
  · subst y
    exact h
  apply subFree
  have f := offFree p y x e h
  rcases nested p y x with i|i
  · exact i x f
  have sub : B x ⊆ B y := by
    intro z hz
    obtain ⟨m,r⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨m,i z r⟩
  have eq := Finset.eq_of_subset_of_card_le sub (mx y hy)
  have mem : x ∈ B y := Finset.mem_filter.mpr ⟨hx,f⟩
  rw [← eq] at mem
  exact (Finset.mem_filter.mp mem).2
#print axioms onePath
end LECC.JointPivot
