import LECC_OMIT_STRIP

/-! # Every three-neighbour request actually arises at a receiving end -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

def fan (g : E → Sym2 V) (H : Finset E) (v : V) := H.filter fun i => v ∈ g i

theorem fanOne (nf : ¬twice g H v) : (fan g H v).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  obtain ⟨ih,vi⟩ := mem_filter.mp hi
  obtain ⟨jh,vj⟩ := mem_filter.mp hj
  exact nf ⟨_,ih,_,jh,ne,vi,vj⟩

theorem fanBoth (eq : g e = s(v,u)) :
    nb g H e ⊆ fan g H v ∪ fan g H u := by
  intro i hi
  obtain ⟨ih,_,x,xe,xi⟩ := mem_nb.mp hi
  rw [eq,Sym2.mem_iff] at xe
  rcases xe with rfl|rfl
  · exact mem_union_left _ (mem_filter.mpr ⟨ih,xi⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨ih,xi⟩)

theorem needTwice (n : 2 < (nb g H e).card) : ∃ v ∈ g e, twice g H v := by
  obtain ⟨⟨v,u⟩,h⟩ := Sym2.mk_surjective (g e)
  change s(v,u) = g e at h
  by_contra! none
  have x := fanOne (none v (by rw [← h]; simp))
  have y := fanOne (none u (by rw [← h]; simp))
  have le := (card_le_card (fanBoth (H := H) h.symm)).trans (card_union_le ..)
  omega

theorem Tagged.gate (tag : Tagged g D (B ∪ C) I)
    (mb : Matching g B) (mc : Matching g C)
    (he : e ∈ hard g D (B ∪ C)) :
    ∃ r x y, Gate g (B ∪ C) e r x y ∧ ∃ u ∈ I, u ∈ g e ∧ u ∈ g r := by
  obtain ⟨ed,big⟩ := mem_filter.mp he
  obtain ⟨v,ve,vt⟩ := needTwice big
  obtain ⟨nv,u,ui,ue⟩ := tag e ed v ve vt
  have ne : v ≠ u := fun h => nv (h.symm ▸ ui)
  have low := fanOne (show ¬twice g (B ∪ C) u from fun h => (tag e ed u ue h).1 ui)
  have sub := fanBoth (H := B ∪ C) ((Sym2.mem_and_mem_iff ne).mp ⟨ve,ue⟩)
  obtain ⟨x,xh,y,yh,xy,vx,vy⟩ := vt
  have left : fan g (B ∪ C) v ⊆ {x,y} := by
    intro j hj
    obtain ⟨jh,vj⟩ := mem_filter.mp hj
    rw [mem_insert,mem_singleton]
    by_contra! no
    exact mb.noTriple mc jh xh yh ⟨no.1,v,vj,vx⟩ ⟨no.2,v,vj,vy⟩ ⟨xy,v,vx,vy⟩
  have pos : 0 < (fan g (B ∪ C) u).card := by
    have two := card_le_card left
    rw [card_pair xy] at two
    have le := (card_le_card sub).trans (card_union_le ..)
    omega
  obtain ⟨r,hr⟩ := card_pos.mp pos
  obtain ⟨rh,ur⟩ := mem_filter.mp hr
  have one (j) (hj : j ∈ fan g (B ∪ C) u) : j = r := card_le_one.mp low _ hj _ hr
  refine ⟨r,x,y,⟨rh,⟨u,ue,ur,fun j jh uj => one j (mem_filter.mpr ⟨jh,uj⟩)⟩,
    xh,yh,⟨xy,v,vx,vy⟩,⟨v,ve,vx,vy⟩,?_⟩,u,ui,ue,ur⟩
  intro i hi
  exact mem_insert.mpr ((mem_union.mp (sub hi)).symm.imp (one i) (fun h => left h))

#print axioms needTwice
#print axioms Tagged.gate

end
end LECC.OmitRows
