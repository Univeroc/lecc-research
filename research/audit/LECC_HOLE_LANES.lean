import LECC_HOLE_SPACE

/-! # Two rows after removing the starting hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

abbrev lanes (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) :=
  (region g L e c).erase e

structure Span (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (e : E) (c : E → ℕ) : Prop where
  ins : Instance g L k
  base : Near g L e c
  rows : TwoRows g (lanes g L e c)
  simpleEnd : ∀ i, ¬ (g i).IsDiag

theorem laneNe (hi : i ∈ lanes g L e c) : i ≠ e := (mem_erase.mp hi).1
theorem laneIn (hi : i ∈ lanes g L e c) : i ∈ region g L e c := (mem_erase.mp hi).2

theorem Travel.there (r : Travel g L e c i d) (a : Adj g i j)
    (mv : d j ∈ moves g L i d) : j ∈ region g L e c := (r.step a mv).here

theorem Travel.ne (tr : Travel g L e c i d) (base : Near g L e c)
    (ji : j ≠ i) (hi : h ≠ i) (adj : Adj g j h) : d j ≠ d h :=
  (tr.near base).2 j (by simp [ji]) h (by simp [hi]) adj

theorem Span.limit (A : Span g L k e c)
    (hi : i ∈ lanes g L e c) (hj : j ∈ lanes g L e c) (hf : f ∈ lanes g L e c)
    (ui : u ∈ g i) (uj : u ∈ g j) (uf : u ∈ g f) (ne : i ≠ j) : f = i ∨ f = j := by
  obtain ⟨s,W,pr,sz,inside⟩ := A.rows
  by_cases fi : f = i
  · exact .inl fi
  have atU := LECC.PaletteBlocks.atEnd pr inside sz.le hi u
  exact .inr (card_le_one.mp atU f
    (mem_filter.mpr ⟨LECC.PaletteBlocks.mem_nb.mpr ⟨hf,Ne.symm fi,u,ui,uf⟩,uf⟩) j
    (mem_filter.mpr ⟨LECC.PaletteBlocks.mem_nb.mpr ⟨hj,ne,u,ui,uj⟩,uj⟩))

theorem Span.ends (A : Span g L k e c) (ui : u ∈ g i) :
    ∃ v, g i = s(u,v) ∧ v ≠ u := by
  obtain ⟨v,eq⟩ := Sym2.mem_iff_exists.mp ui
  exact ⟨v,eq,fun h => A.simpleEnd i (by simp [eq,h])⟩

theorem Span.direct (A : Span g L k e c) (tr : Travel g L e c i d)
    (eq : g i = s(u,v)) :
    ∃ j ∈ region g L e c, i ≠ j ∧ u ∈ g j ∧ v ∉ g j ∧
      d j ∈ moves g L i d ∧ d j ∉ rim g i d v := by
  obtain ⟨t,tm,tn⟩ := A.ins.gap (e := i) (u := v) (by simp [eq]) d
  have mv := missing A.ins.bad (tr.near A.base) (eq.trans Sym2.eq_swap) tm tn
  obtain ⟨j,ji,uj,rfl⟩ := rimMem.mp mv.2
  exact ⟨j,tr.there ⟨ji.symm,u,by simp [eq],uj⟩ mv.1,ji.symm,uj,
    fun vj => tn (rimMem.mpr ⟨j,ji,vj,rfl⟩),mv.1,tn⟩

theorem Span.directAt (A : Span g L k e c) (tr : Travel g L e c i d)
    (ui : u ∈ g i) :
    ∃ j ∈ region g L e c, i ≠ j ∧ u ∈ g j ∧ d j ∈ moves g L i d := by
  obtain ⟨v,eq,_⟩ := A.ends ui
  obtain ⟨j,hj,ne,uj,_,mv,_⟩ := A.direct tr eq
  exact ⟨j,hj,ne,uj,mv⟩

theorem Span.through (A : Span g L k e c) (tr : Travel g L e c i d)
    (off : u ∉ g e) (ui : u ∈ g i) (uj : u ∈ g j)
    (inJ : j ∈ region g L e c) (ij : i ≠ j) :
    d j ∈ moves g L i d := by
  obtain ⟨h,rh,ih,uh,mv⟩ := A.directAt tr ui
  have live (z) (hz : z ∈ region g L e c) (uz : u ∈ g z) : z ∈ lanes g L e c :=
    mem_erase.mpr ⟨fun eq => off (eq ▸ uz),hz⟩
  have hj := (A.limit (live i tr.here ui) (live j inJ uj) (live h rh uh)
    ui uj uh ij).resolve_left ih.symm
  exact hj ▸ mv

theorem Span.smallAway (A : Span g L k e c) (tr : Travel g L e c i d)
    (ij : ¬ Adj g e i) (ne : i ≠ e) : (moves g L i d).card ≤ 2 := by
  obtain ⟨s,W,pr,sz,inside⟩ := A.rows
  have hi : i ∈ lanes g L e c := mem_erase.mpr ⟨ne,tr.here⟩
  have sub : moves g L i d ⊆ (LECC.PaletteBlocks.nb g (lanes g L e c) i).image d := by
    intro t ht
    obtain ⟨j,hj⟩ := occupied A.ins.bad (tr.near A.base) (mem_filter.mp ht).1
    obtain ⟨a,rfl⟩ := blockerMem.mp hj
    have je : j ≠ e := fun h => ij (h ▸ flip a)
    exact mem_image.mpr ⟨j,LECC.PaletteBlocks.mem_nb.mpr
      ⟨mem_erase.mpr ⟨je,tr.there a ht⟩,a⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (LECC.PaletteBlocks.twoNbr pr inside sz.le hi))

theorem Span.tight (A : Span g L k e c) (tr : Travel g L e c i d)
    (two : (room g L e c i).card = 2) : moves g L i d = room g L e c i :=
  eq_of_subset_of_card_le tr.stays (two.le.trans (A.ins.moveCount (tr.near A.base)))

#print axioms Span.through
#print axioms Span.smallAway

end
end LECC.Hole
