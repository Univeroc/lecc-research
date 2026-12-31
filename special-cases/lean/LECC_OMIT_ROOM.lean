import LECC_OMIT_TAG

/-! # A componentwise sufficient condition with no bound on the total number of omissions -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {p : V → ℕ} {slot : V → Finset V}

theorem Tracked.part (same : Tracked g H slot) (co : Part g H P)
    (ip : i ∈ P) (jp : j ∈ P) (vi : v ∈ g i) (uj : u ∈ g j) :
    slot v = slot u := by
  let Y := P.filter fun x => ∀ z ∈ g x, slot v = slot z
  have iy : i ∈ Y := mem_filter.mpr ⟨ip,same i (co.sub ip) v vi⟩
  have cl : Closed g P Y := by
    intro x hx y hy xy
    obtain ⟨_,z,zx,zy⟩ := xy
    exact mem_filter.mpr ⟨hy,fun w wy => ((mem_filter.mp hx).2 z zx).trans
      (same y (co.sub hy) z zy w wy)⟩
  have sub : P ⊆ Y := co.linked Y (filter_subset ..) ⟨_,iy⟩ cl
  exact (mem_filter.mp (sub jp)).2 u uj

variable [Fintype E]

theorem Rows.byTags (row : Rows g D A B C) (M : Missing g L a D)
    (tag : Tagged g D (B ∪ C) I) (track : Tracked g (B ∪ C) slot)
    (one : ∀ v ∈ I, ∀ u ∈ I, slot v = slot u → v = u) : Sol g L := by
  have req (e) : ∃ r x y, e ∈ hard g D (B ∪ C) →
      Gate g (B ∪ C) e r x y ∧ ∃ u ∈ I, u ∈ g e ∧ u ∈ g r := by
    by_cases he : e ∈ hard g D (B ∪ C)
    · obtain ⟨r,x,y,h⟩ := tag.gate row.second row.third he
      exact ⟨r,x,y,fun _ => h⟩
    exact ⟨e,e,e,fun h => (he h).elim⟩
  choose r x y hr using req
  refine row.start M (ρ := r) (ξ := x) (η := y) (fun e he => (hr e he).1) ?_
  intro P co e he re f hf rf
  obtain ⟨v,vi,ve,vr⟩ := (hr e he).2
  obtain ⟨u,ui,uf,ur⟩ := (hr f hf).2
  have eq := one _ vi _ ui (track.part co re rf vr ur)
  exact M.apart.ends (mem_filter.mp he).1 (mem_filter.mp hf).1 ve (eq.symm ▸ uf)

theorem Plan.solve (pl : Plan g s D p slot I) (M : Missing g L a D)
    (ok : Proper g s) (bd : ∀ i, s i < 3) : Sol g L := by
  obtain ⟨_,_,_,row,tag,track⟩ := pl.strip ok bd
  exact row.byTags M tag track pl.apart

variable [Fintype V]

theorem Tait.room (G : Tait g s) (M : Missing g L a D)
    (sub : T ⊆ D) (r : Room g s D T) : Sol g L := by
  obtain ⟨_,_,_,pl⟩ := G.arrange M.apart sub r
  exact pl.solve M G.ok G.bd

theorem Tait.fourPerRegion (G : Tait g s) (M : Missing g L a D)
    (small : ∀ v, (region g D v ∩ tips g D).card ≤ 4) : Sol g L :=
  G.room M (T := markedTwo s D) (filter_subset ..)
    fun v => G.smallRoom M.apart sealArea (small v)

/-- The ordinary witness is cubic. Each component after removing the omitted
matching meets at most four of its endpoints, counted by vertex. -/
theorem fourTerminals (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < 3)
    (full : ∀ v k, k < 3 → ∃ i, v ∈ g i ∧ s i = k)
    (sz : ∀ i, (L i).card = 3)
    (ind : ∀ i, a ∉ L i → ∀ j, a ∉ L j → ¬Adj g i j)
    (small : ∀ v, (region g (omitted L a) v ∩ tips g (omitted L a)).card ≤ 4) :
    ∃ c, Proper g c ∧ ∀ i, c i ∈ L i :=
  (show Tait g s from ⟨nl,ok,bd,full⟩).fourPerRegion (D := omitted L a) (a := a)
    ⟨sz,by simp [omitted],
      fun i hi j hj => ind i (mem_filter.mp hi).2 j (mem_filter.mp hj).2⟩ small

#print axioms Rows.byTags
#print axioms Plan.solve
#print axioms Tait.room
#print axioms Tait.fourPerRegion
#print axioms fourTerminals

end
end LECC.OmitRows
