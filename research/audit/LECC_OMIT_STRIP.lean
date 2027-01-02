import LECC_OMIT_ARRANGE

/-! # Turning a choice of local ordinary rows into a two-row remainder -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable {p : V → ℕ} {slot : V → Finset V}

def twice (g : E → Sym2 V) (H : Finset E) (v : V) :=
  ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ v ∈ g x ∧ v ∈ g y

def Tagged (g : E → Sym2 V) (D H : Finset E) (I : Finset V) :=
  ∀ e ∈ D, ∀ v ∈ g e, twice g H v → v ∉ I ∧ ∃ u ∈ I, u ∈ g e

def Tracked (g : E → Sym2 V) (H : Finset E) (slot : V → Finset V) :=
  ∀ i ∈ H, ∀ v ∈ g i, ∀ u ∈ g i, slot v = slot u

def offset (g : E → Sym2 V) (s : E → ℕ) (p : V → ℕ) (i : E) :=
  (s i + 3 - p (g i).out.1) % 3

theorem Plan.offsetAt (pl : Plan g s D p slot I) (ni : i ∉ D) (vi : v ∈ g i) :
    offset g s p i = (s i + 3 - p v) % 3 := by
  unfold offset
  rw [pl.const i ni _ (Sym2.out_fst_mem _) v vi]

theorem Plan.strip [Fintype E] (pl : Plan g s D p slot I) (ok : Proper g s)
    (bd : ∀ i, s i < 3) : ∃ A B C, Rows g D A B C ∧ Tagged g D (B ∪ C) I ∧
      Tracked g (B ∪ C) slot := by
  let row (k) := line (offset g s p) k \ D
  have mem (i k) : i ∈ row k ↔ offset g s p i = k ∧ i ∉ D := by
    simp [row,line]
  have mat (k) : Matching g (row k) := by
    intro i hi j hj ij
    obtain ⟨ai,ni⟩ := (mem i k).mp hi
    obtain ⟨aj,nj⟩ := (mem j k).mp hj
    obtain ⟨v,vi,vj⟩ := ij.2
    rw [pl.offsetAt ni vi] at ai
    rw [pl.offsetAt nj vj] at aj
    have bi := bd i
    have bj := bd j
    have bp := pl.bound v
    apply ok i j ij
    omega
  have covers (i) : i ∈ row 0 ∪ row 1 ∪ row 2 ↔ i ∉ D := by
    simp only [mem_union,mem]
    have h : offset g s p i < 3 := Nat.mod_lt _ (by decide)
    by_cases id : i ∈ D <;> simp [id]
    omega
  have ends (i) (ih : i ∈ row 1 ∪ row 2) (v) (vi : v ∈ g i) : i ∉ D ∧ s i ≠ p v := by
    have no := (covers i).mp (by rw [union_assoc]; exact mem_union_right _ ih)
    refine ⟨no,?_⟩
    simp only [mem_union,mem,pl.offsetAt no vi] at ih
    omega
  have rows : Rows g D (row 0) (row 1) (row 2) :=
    ⟨mat _,mat _,mat _,fun i => (covers i).mp,fun i => (covers i).mpr⟩
  refine ⟨_,_,_,rows,?_,fun i hi v vi u ui =>
    pl.track i (ends i hi v vi).1 v vi u ui (ends i hi v vi).2⟩
  intro e ed v ve vt
  obtain ⟨x,xh,y,yh,ne,vx,vy⟩ := vt
  have tx := ends x xh v vx
  have ty := ends y yh v vy
  have ex : s e ≠ s x := ok e x ⟨fun h => tx.1 (h ▸ ed),v,ve,vx⟩
  have ey : s e ≠ s y := ok e y ⟨fun h => ty.1 (h ▸ ed),v,ve,vy⟩
  have xy : s x ≠ s y := ok x y ⟨ne,v,vx,vy⟩
  have e3 := bd e
  have x3 := bd x
  have y3 := bd y
  have p3 := pl.bound v
  exact pl.high e ed v ve (by omega)

#print axioms Plan.strip

end
end LECC.OmitRows
