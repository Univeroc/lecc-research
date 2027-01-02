import LECC_HOLE_WALL

/-! # Walking from a neighbour of the original hole to the next such neighbour -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

def Saturated (g : E → Sym2 V) (e : E) (T X : Finset E) :=
  ∀ i ∈ X, ∀ y ∈ g i, y ∉ g e → ∀ j ∈ T, y ∈ g j → j ∈ X

structure Strand (g : E → Sym2 V) (e : E) (T : Finset E) (u : V) (f : E)
    (i : E) (x : V) (X : Finset E) : Prop where
  sub : X ⊆ T
  first : f ∈ X
  last : i ∈ X
  whereAt : x ∈ g i
  anchor : ∀ z ∈ X, ∀ y ∈ g z, y ∈ g e → z = f ∧ y = u ∨ z = i ∧ y = x
  front : x ∉ g e → ∀ z ∈ X, x ∈ g z → z = i
  innerClosed : ∀ z ∈ X, ∀ y ∈ g z, y ∉ g e → y ≠ x → ∀ j ∈ T, y ∈ g j → j ∈ X
  follow : ∀ Y, Saturated g e T Y → f ∈ Y → X ⊆ Y
  rewind : ∀ Y, Saturated g e T Y → i ∈ Y → X ⊆ Y

omit [Fintype E] in
theorem Strand.beginning (ue : u ∈ g e) (hf : f ∈ T) (eq : g f = s(u,x)) (ox : x ∉ g e) :
    Strand g e T u f f x {f} := by
  refine ⟨singleton_subset_iff.mpr hf,mem_singleton_self _,mem_singleton_self _,
    by simp [eq],?_,?_,?_,?_,?_⟩
  · intro z hz y yz ye
    obtain rfl := mem_singleton.mp hz
    rw [eq,Sym2.mem_iff] at yz
    exact .inl ⟨rfl,yz.resolve_right fun h => ox (h ▸ ye)⟩
  · exact fun _ _ hz _ => mem_singleton.mp hz
  · intro z hz y yz oy yx
    obtain rfl := mem_singleton.mp hz
    rw [eq,Sym2.mem_iff] at yz
    have yu := yz.resolve_right yx
    subst y
    exact (oy ue).elim
  · exact fun _ _ fy => singleton_subset_iff.mpr fy
  · exact fun _ _ fy => singleton_subset_iff.mpr fy

theorem Strand.advance (P : Strand g e (lanes g L e c) u f i x X)
    (A : Span g L k e c) (ox : x ∉ g e) (hj : j ∈ lanes g L e c)
    (nj : j ∉ X) (eq : g j = s(x,y)) (xy : x ≠ y) :
    Strand g e (lanes g L e c) u f j y (insert j X) := by
  have xj : x ∈ g j := by simp [eq]
  have yj : y ∈ g j := by simp [eq]
  refine ⟨insert_subset hj P.sub,mem_insert_of_mem P.first,mem_insert_self ..,yj,?_,?_,?_,?_,?_⟩
  · intro z hz w wz we
    rcases mem_insert.mp hz with rfl|hz
    · rw [eq,Sym2.mem_iff] at wz
      exact .inr ⟨rfl,wz.resolve_left fun h => ox (h ▸ we)⟩
    exact .inl ((P.anchor _ hz _ wz we).resolve_right fun h => ox (h.2 ▸ we))
  · intro oy z hz yz
    exact (mem_insert.mp hz).resolve_right fun h =>
      nj (P.innerClosed _ h _ yz oy xy.symm _ hj yj)
  · intro z hz w wz ow wy r hr wr
    by_cases wx : w = x
    · subst w
      have ri := A.limit (P.sub P.last) hj hr P.whereAt xj wr (fun h => nj (h ▸ P.last))
      exact ri.elim (fun h => mem_insert_of_mem (h.symm ▸ P.last)) (fun h => mem_insert.mpr (.inl h))
    have zx : z ∈ X := (mem_insert.mp hz).resolve_left fun zj => by
      subst z
      rw [eq,Sym2.mem_iff] at wz
      exact wy (wz.resolve_left wx)
    exact mem_insert_of_mem (P.innerClosed _ zx _ wz ow wx _ hr wr)
  · intro Y full fy
    have sub := P.follow Y full fy
    exact insert_subset (full _ (sub P.last) _ P.whereAt ox _ hj xj) sub
  · intro Y full jy
    exact insert_subset jy (P.rewind _ full (full _ jy _ xj ox _ (P.sub P.last) P.whereAt))

omit [Fintype E] in
theorem Strand.endSeal (P : Strand g e T u f i x X) (xe : x ∈ g e) :
    Saturated g e T X := by
  intro z hz y yz oy
  exact P.innerClosed _ hz _ yz oy (fun eq => oy (eq.symm ▸ xe))

#print axioms Strand.advance

end
end LECC.Hole
