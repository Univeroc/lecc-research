import LECC_OMIT_FOOT

/-! # Every two-row region has room for at most two missing ends -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

variable [Fintype E]

def after (s : E → ℕ) (D : Finset E) (k : ℕ) := univ.filter fun i => i ∉ D ∧ s i ≠ k

theorem mem_after : i ∈ after s D k ↔ i ∉ D ∧ s i ≠ k := by
  simp [after]

abbrev Others (k a b : ℕ) := k < 3 ∧ a < 3 ∧ b < 3 ∧ k ≠ a ∧ k ≠ b ∧ a ≠ b

theorem otherRows (h : k < 3) : ∃ a b, Others k a b := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  exact ⟨0,1,by decide⟩

theorem Others.either (other : Others k a b) (lt3 : t < 3) (ne : t ≠ k) :
    t = a ∨ t = b := by unfold Others at other; omega

theorem Tait.afterPair (G : Tait g s) (other : Others k a b) (D : Finset E) :
    after s D k = (line s a \ D) ∪ (line s b \ D) := by
  ext i
  simp only [mem_after,mem_union,mem_sdiff,line,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨di,ne⟩
    exact (other.either (G.bd i) ne).imp (fun e => ⟨e,di⟩) (fun e => ⟨e,di⟩)
  rintro (⟨e,di⟩|⟨e,di⟩) <;> refine ⟨di,?_⟩ <;> unfold Others at other <;> omega

variable [Fintype V]

theorem Tait.twoFeet (G : Tait g s) (other : Others k a b)
    (eq : J = area g (after s D k) v) :
    (foot g s D a J).card + (foot g s D b J).card ≤ 2 := by
  have split := G.afterPair other D
  have cl : Seal g (after s D k) J := eq.symm ▸ sealArea (g := g) (H := after s D k) (v := v)
  have row (c) (cs : line s c \ D ⊆ after s D k) (c3 : c < 3) :=
    G.parity (D := D) c3 (show Seal g (line s c \ D) J from
      fun _ h => cl _ (cs h))
  have x := row a (by rw [split]; exact subset_union_left) other.2.1
  have y := row b (by rw [split]; exact subset_union_right) other.2.2.1
  have tree : J.card ≤ (inside g (after s D k) J).card + 1 := by rw [eq]; exact areaTree ..
  rw [split,inside,filter_union] at tree
  have sum := card_union_le (inside g (line s a \ D) J) (inside g (line s b \ D) J)
  unfold inside at x y sum
  omega

theorem Tait.twoTips (G : Tait g s) (k3 : k < 3)
    (eq : J = area g (after s D k) v) (all : ∀ e ∈ D, ∀ u ∈ J, u ∈ g e → s e ≠ k) :
    (J ∩ tips g D).card ≤ 2 := by
  obtain ⟨a,b,o⟩ := otherRows k3
  have sub : J ∩ tips g D ⊆ foot g s D a J ∪ foot g s D b J := by
    intro u hu
    obtain ⟨uj,t⟩ := mem_inter.mp hu
    obtain ⟨e,he,ue⟩ := mem_tips.mp t
    rcases o.either (G.bd e) (all _ he _ uj ue) with aa | bb
    · exact mem_union_left _ (mem_foot.mpr ⟨uj,e,he,ue,aa⟩)
    exact mem_union_right _ (mem_foot.mpr ⟨uj,e,he,ue,bb⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (G.twoFeet o eq))

#print axioms Tait.twoFeet
#print axioms Tait.twoTips

end
end LECC.OmitRows
