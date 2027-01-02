import LECC_HOLE_TIGHT

/-!
# A simultaneous replacement on a closed set of single-option edges

The only closure here is among edges listing b but not a. Double-option
neighbours can lie on either side of the boundary.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

def side (L : E → Finset ℕ) (b a : ℕ) (i : E) : Prop :=
  b ∈ L i ∧ a ∉ L i

structure Patch (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ)
    (S : Finset E) : Prop where
  side : ∀ i ∈ S, Junction.side L b a i
  close : ∀ i ∈ S, ∀ j, Adj g i j → Junction.side L b a j → j ∈ S

def shift (L : E → Finset ℕ) (a b : ℕ) (S : Finset E) (i : E) : Finset ℕ :=
  if i ∈ S then insert a ((L i).erase b) else L i

def Touch (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ) (S : Finset E) : Prop :=
  ∃ i ∈ S, ∃ j, Adj g i j ∧ side L a b j

omit [Fintype E] in
theorem shiftIn (h : i ∈ S) :
    shift L a b S i = insert a ((L i).erase b) := ite_eq_left h

omit [Fintype E] in
theorem shiftOut (h : i ∉ S) : shift L a b S i = L i := ite_eq_right h

omit [Fintype E] in
theorem Patch.size (H : Patch g L a b S) (i : E) :
    (shift L a b S i).card = (L i).card := by
  by_cases h : i ∈ S
  · obtain ⟨bi,ai⟩ := H.side i h
    rw [shiftIn h,card_insert_of_notMem (fun c => ai (mem_erase.mp c).2),
      card_erase_add_one bi]
  · rw [shiftOut h]

omit [Fintype E] in
theorem Patch.cross (H : Patch g L a b S) (sz : ∀ e, (L e).card = k)
    (ij : Adj g i j) (hi : i ∈ S) (hj : j ∉ S) :
    (shift L a b S i \ shift L a b S j).card ≤ (L i \ L j).card := by
  rw [shiftOut hj]
  by_cases aj : a ∈ L j
  · apply card_le_card
    rw [shiftIn hi]
    intro x hx
    obtain ⟨t,nt⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp t with rfl | xmem
    · exact False.elim (nt aj)
    exact mem_sdiff.mpr ⟨(mem_erase.mp xmem).2,nt⟩
  · have bj : b ∉ L j := fun h => hj (H.close i hi j ij ⟨h,aj⟩)
    rw [card_sdiff_comm (show (shift L a b S i).card = (L j).card by rw [H.size,sz,sz]),
        card_sdiff_comm (show (L i).card = (L j).card by rw [sz,sz])]
    apply card_le_card
    rw [shiftIn hi]
    intro x hx
    obtain ⟨xj,nx⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨xj,fun xi => nx (mem_insert_of_mem
      (mem_erase.mpr ⟨fun h => bj (h ▸ xj),xi⟩))⟩

omit [Fintype E] in
theorem Patch.closer (H : Patch g L a b S) (sz : ∀ e, (L e).card = k) :
    Closer g L (shift L a b S) := by
  intro i j ij
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · apply card_le_card
      rw [shiftIn hi,shiftIn hj]
      intro x hx
      obtain ⟨xi,nj⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp xi with rfl | xi
      · exact False.elim (nj (mem_insert_self ..))
      obtain ⟨xb,xi⟩ := mem_erase.mp xi
      exact mem_sdiff.mpr ⟨xi,fun xj => nj (mem_insert_of_mem (mem_erase.mpr ⟨xb,xj⟩))⟩
    exact H.cross sz ij hi hj
  by_cases hj : j ∈ S
  · rw [card_sdiff_comm (show (shift L a b S i).card = (shift L a b S j).card by
      rw [H.size,H.size,sz,sz]),card_sdiff_comm (show (L i).card = (L j).card by rw [sz,sz])]
    exact H.cross sz (flip ij) hj hi
  rw [shiftOut hi,shiftOut hj]

omit [Fintype E] in
theorem Patch.merge (H : Patch g L a b S) (t : Touch g L a b S) :
    Merge g L (shift L a b S) := by
  obtain ⟨i,hi,j,ij,aj,bj⟩ := t
  obtain ⟨bi,ai⟩ := H.side i hi
  have hj : j ∉ S := fun h => bj (H.side j h).1
  refine ⟨i,j,ij,?_⟩
  rw [shiftIn hi,shiftOut hj]
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨t,nt⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp t with rfl | hm
    · exact False.elim (nt aj)
    exact mem_sdiff.mpr ⟨(mem_erase.mp hm).2,nt⟩
  · intro rev
    have eb := (mem_sdiff.mp (rev (mem_sdiff.mpr ⟨bi,bj⟩))).1
    rcases mem_insert.mp eb with rfl | h
    · exact ai bi
    exact (mem_erase.mp h).1 rfl

theorem Patch.palette (H : Patch g L a b S) (v : V) :
    (pal g (shift L a b S) v).card ≤ (pal g L v).card := by
  by_cases t : ∃ i ∈ S, v ∈ g i
  · obtain ⟨i,hi,vi⟩ := t
    have bmem : b ∈ pal g L v := memPal.mpr ⟨i,vi,(H.side i hi).1⟩
    have sub : pal g (shift L a b S) v ⊆ insert a (pal g L v) := by
      intro x hx
      obtain ⟨j,vj,xj⟩ := memPal.mp hx
      by_cases hj : j ∈ S
      · rw [shiftIn hj] at xj
        rcases mem_insert.mp xj with rfl | hx
        · exact mem_insert_self ..
        exact mem_insert_of_mem (memPal.mpr ⟨j,vj,(mem_erase.mp hx).2⟩)
      rw [shiftOut hj] at xj
      exact mem_insert_of_mem (memPal.mpr ⟨j,vj,xj⟩)
    by_cases ma : a ∈ pal g L v
    · rw [insert_eq_of_mem ma] at sub
      exact card_le_card sub
    have free : b ∉ pal g (shift L a b S) v := by
      intro hm
      obtain ⟨j,vj,bj⟩ := memPal.mp hm
      by_cases hj : j ∈ S
      · rw [shiftIn hj] at bj
        rcases mem_insert.mp bj with rfl | bj
        · exact ma bmem
        exact (mem_erase.mp bj).1 rfl
      rw [shiftOut hj] at bj
      have ij : i ≠ j := fun h => hj (h ▸ hi)
      exact hj (H.close i hi j ⟨ij,v,vi,vj⟩ ⟨bj,fun aj => ma (memPal.mpr ⟨j,vj,aj⟩)⟩)
    have chk : pal g (shift L a b S) v ⊆ (insert a (pal g L v)).erase b :=
      fun x h => mem_erase.mpr ⟨fun e => free (e ▸ h),sub h⟩
    have r := card_le_card chk
    rw [card_erase_of_mem (mem_insert_of_mem bmem),card_insert_of_notMem ma] at r
    exact r
  apply card_le_card
  intro x hx
  obtain ⟨j,vj,hj⟩ := memPal.mp hx
  rw [shiftOut (show j ∉ S from fun hj => t ⟨j,hj,vj⟩)] at hj
  exact memPal.mpr ⟨j,vj,hj⟩

theorem Patch.lighter (H : Patch g L a b S) (low : a < b) (some : S.Nonempty) :
    weight (shift L a b S) < weight L := by
  have less (i) (h : i ∈ S) : (∑ x ∈ shift L a b S i, x) < ∑ x ∈ L i, x := by
    obtain ⟨bi,ai⟩ := H.side i h
    rw [shiftIn h,sum_insert (fun h => ai (mem_erase.mp h).2),← add_sum_erase _ _ bi]
    exact Nat.add_lt_add_right low _
  obtain ⟨i,hi⟩ := some
  refine sum_lt_sum ?_ ⟨i,mem_univ _,less i hi⟩
  intro j _
  by_cases hj : j ∈ S
  · exact (less _ hj).le
  rw [shiftOut hj]

theorem Tight.solvePatch (D : Tight g L s B k) (H : Patch g L a b S)
    (force : Touch g L a b S ∨ (a < b ∧ S.Nonempty)) :
    Sol g (shift L a b S) := by
  apply D.compareLists (H.closer D.size) (fun i => (H.size i).trans (D.size i))
    (fun v => (H.palette v).trans (D.limited v))
  exact force.imp H.merge fun h => H.lighter h.1 h.2

#print axioms Patch.closer
#print axioms Patch.palette
#print axioms Tight.solvePatch

end
end LECC.Hole.Junction
