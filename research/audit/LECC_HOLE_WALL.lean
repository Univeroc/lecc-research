import LECC_HOLE_LANES

/-! # Frozen colours at the far end of an edge -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

def wall (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) (x : V) :=
  ((starAt g x) \ region g L e c).image c

theorem wallMem : t ∈ wall g L e c x ↔
    ∃ z, z ∉ region g L e c ∧ x ∈ g z ∧ c z = t := by
  simp [wall,starAt,and_comm,and_assoc]

theorem Travel.notWall (r : Travel g L e c i d) (base : Near g L e c)
    (hj : j ∈ region g L e c) (ji : j ≠ i) (xj : x ∈ g j) :
    d j ∉ wall g L e c x := by
  intro mem
  obtain ⟨z,out,xz,eq⟩ := wallMem.mp mem
  have zi : z ≠ i := fun h => out (h.symm ▸ r.here)
  have zj : z ≠ j := fun h => out (h.symm ▸ hj)
  exact r.ne base zi ji ⟨zj,x,xz,xj⟩ ((r.away out).trans eq)

theorem Travel.safe (r : Travel g L e c i d) (xi : x ∈ g i) (ht : t ∈ room g L e c i) :
    t ∉ wall g L e c x := by
  intro mem
  obtain ⟨z,out,xz,eq⟩ := wallMem.mp mem
  have iz : i ≠ z := fun h => out (h ▸ r.here)
  exact out ((roomMem.mp ht).2 z ⟨iz,x,xi,xz⟩ eq)

theorem Span.coreWall (A : Span g L k e c) (tr : Travel g L e c i d)
    (xi : x ∈ g i) (off : x ∉ g e) : core g L i d ⊆ wall g L e c x := by
  intro t ht
  obtain ⟨z,zi,xz,rfl⟩ := rimMem.mp (A.ins.coreSub (tr.near A.base) xi ht)
  have out : z ∉ region g L e c :=
    fun hz => (mem_sdiff.mp ht).2 (A.through tr off xi xz hz zi.symm)
  exact wallMem.mpr ⟨z,out,xz,(tr.away out).symm⟩

theorem Span.roomEq (A : Span g L k e c) (tr : Travel g L e c i d)
    (xi : x ∈ g i) (off : x ∉ g e) : moves g L i d = room g L e c i := by
  refine Subset.antisymm tr.stays ?_
  intro t ht
  by_contra n
  exact tr.safe xi ht (A.coreWall tr xi off (mem_sdiff.mpr ⟨(roomMem.mp ht).1,n⟩))

theorem Span.sameWall (A : Span g L k e c) (hi : i ∈ region g L e c)
    (xy : g i = s(x,y)) (ox : x ∉ g e) (oy : y ∉ g e) :
    wall g L e c x ⊆ wall g L e c y := by
  obtain ⟨d,tr⟩ := regionMem.mp hi
  have nx : i ≠ e := fun eq => ox (eq ▸ (show x ∈ g i by simp [xy]))
  have no : ¬ Adj g e i := by
    rintro ⟨_,u,ue,ui⟩
    rw [xy,Sym2.mem_iff] at ui
    exact ui.elim (fun h => ox (h ▸ ue)) (fun h => oy (h ▸ ue))
  have two := A.smallAway tr no nx
  refine Subset.trans ?_ (A.coreWall tr (by simp [xy]) oy)
  intro t ht
  obtain ⟨z,out,xz,eq⟩ := wallMem.mp ht
  have zi : z ≠ i := fun h => out (h.symm ▸ tr.here)
  have ti : t ∈ L i := A.ins.rimSub (tr.near A.base) two (show x ∈ g i by simp [xy])
    (rimMem.mpr ⟨z,zi,xz,(tr.away out).trans eq⟩)
  exact mem_sdiff.mpr ⟨ti,fun mv => tr.safe (show x ∈ g i by simp [xy]) (tr.stays mv) ht⟩

theorem Span.nonmove (A : Span g L k e c) (tr : Travel g L e c i d)
    (li : i ∈ lanes g L e c) (hj : j ∈ region g L e c) (a : Adj g i j)
    (no : d j ∉ moves g L i d) : (moves g L i d).card ≤ 2 := by
  obtain ⟨s,W,pr,sz,inside⟩ := A.rows
  have sub : moves g L i d ⊆ ((nbr g (region g L e c) i).erase j).image d := by
    intro t ht
    obtain ⟨z,hz⟩ := occupied A.ins.bad (tr.near A.base) (mem_filter.mp ht).1
    obtain ⟨iz,rfl⟩ := blockerMem.mp hz
    have zj : z ≠ j := fun eq => no (eq ▸ ht)
    exact mem_image.mpr ⟨z,mem_erase.mpr ⟨zj,nbrMem.mpr ⟨tr.there iz ht,iz⟩⟩,rfl⟩
  have cut : nbr g (region g L e c) i ⊆
      insert e (LECC.PaletteBlocks.nb g (lanes g L e c) i) := by
    intro z hz
    obtain ⟨live,iz⟩ := nbrMem.mp hz
    by_cases ze : z = e
    · exact mem_insert.mpr (.inl ze)
    exact mem_insert_of_mem (LECC.PaletteBlocks.mem_nb.mpr ⟨mem_erase.mpr ⟨ze,live⟩,iz⟩)
  have lt := card_erase_lt_of_mem (nbrMem.mpr ⟨hj,a⟩)
  have le := (card_le_card cut).trans (card_insert_le ..)
  have up := LECC.PaletteBlocks.twoNbr pr inside sz.le li
  have hit := (card_le_card sub).trans card_image_le
  omega

theorem Span.moveOfFar (A : Span g L k e c) (tr : Travel g L e c i d)
    (off : x ∉ g e) (xi : x ∈ g i) (ui : u ∈ g i) (uj : u ∈ g j)
    (hj : j ∈ region g L e c) (ij : i ≠ j) (safe : d j ∉ wall g L e c x) :
    d j ∈ moves g L i d := by
  have li : i ∈ lanes g L e c := mem_erase.mpr ⟨fun eq => off (eq ▸ xi),tr.here⟩
  by_contra no
  have two := A.nonmove tr li hj ⟨ij,u,ui,uj⟩ no
  have mem := A.ins.rimSub (tr.near A.base) two ui (rimMem.mpr ⟨j,ij.symm,uj,rfl⟩)
  exact safe (A.coreWall tr xi off (mem_sdiff.mpr ⟨mem,no⟩))

#print axioms Span.roomEq
#print axioms Span.sameWall
#print axioms Span.moveOfFar

end
end LECC.Hole
