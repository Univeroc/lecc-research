import LECC_MATCHING_OMISSIONS
import Mathlib.Combinatorics.Hall.Finite

/-! # Terminal choices in arbitrary two-place groups -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

def tips (g : E → Sym2 V) (D : Finset E) : Finset V :=
  D.biUnion fun e => (g e).toFinset

theorem mem_tips : v ∈ tips g D ↔ ∃ e ∈ D, v ∈ g e := by
  simp only [tips,mem_biUnion,Sym2.mem_toFinset]

theorem Matching.double (m : Matching g D) (nl : ∀ i, ¬(g i).IsDiag) :
    (tips g D).card = D.card * 2 := by
  have dis : (D : Set E).PairwiseDisjoint fun i => (g i).toFinset := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ vi vj => ne
      (m.ends hi hj (Sym2.mem_toFinset.mp vi) (Sym2.mem_toFinset.mp vj))
  unfold tips
  rw [card_biUnion dis]
  simp only [fun i => (g i).card_toFinset_of_not_isDiag (nl i),sum_const,smul_eq_mul]

structure Receivers (g : E → Sym2 V) (T : Finset E) (slot : V → Finset V)
    (I : Finset V) : Prop where
  source : I ⊆ tips g T
  receives : ∀ e ∈ T, ∃ v ∈ I, v ∈ g e
  unique : ∀ v ∈ I, ∀ u ∈ I, slot v = slot u → v = u

theorem Matching.receivers (m : Matching g T) (nl : ∀ i, ¬(g i).IsDiag)
    (slot : V → Finset V) (self : ∀ v, v ∈ slot v)
    (cap : ∀ v, (slot v ∩ tips g T).card ≤ 2) :
    ∃ I, Receivers g T slot I := by
  let opt (e : T) := (g e.val).toFinset.image slot
  have hall (J : Finset T) : J.card ≤ (J.biUnion opt).card := by
    have sub : J.image Subtype.val ⊆ T := by
      intro i hi
      obtain ⟨e,_,rfl⟩ := mem_image.mp hi
      exact e.property
    let U (P : Finset V) := P ∩ tips g T
    have fill : tips g (J.image Subtype.val) ⊆ (J.biUnion opt).biUnion U := by
      intro v hv
      obtain ⟨i,hi,vi⟩ := mem_tips.mp hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hi
      have vs : slot v ∈ opt e := mem_image.mpr ⟨v,Sym2.mem_toFinset.mpr vi,rfl⟩
      exact mem_biUnion.mpr ⟨slot v,mem_biUnion.mpr ⟨e,he,vs⟩,
        mem_inter.mpr ⟨self _,mem_tips.mpr ⟨_,e.property,vi⟩⟩⟩
    have le (x) (hx : x ∈ J.biUnion opt) : (U x).card ≤ 2 := by
      obtain ⟨e,_,t⟩ := mem_biUnion.mp hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp t
      exact cap v
    have h := (card_le_card fill).trans (card_biUnion_le_card_mul _ _ 2 le)
    rw [(m.sub sub).double nl,card_image_of_injective J Subtype.val_injective] at h
    omega
  obtain ⟨φ,inj,inOpt⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
  have pr (e : T) : ∃ v, v ∈ g e.val ∧ slot v = φ e := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp (inOpt e)
    exact ⟨v,Sym2.mem_toFinset.mp hv,eq⟩
  choose p hp using pr
  refine ⟨univ.image p,?_,?_,?_⟩
  · intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact mem_tips.mpr ⟨_,e.property,(hp e).1⟩
  · intro e he
    let j : T := ⟨e,he⟩
    exact ⟨p j,mem_image_of_mem p (mem_univ j),(hp j).1⟩
  intro v hv u hu eq
  obtain ⟨e,_,rfl⟩ := mem_image.mp hv
  obtain ⟨f,_,rfl⟩ := mem_image.mp hu
  rw [(hp e).2,(hp f).2] at eq
  exact congrArg p (inj eq)

#print axioms Matching.double
#print axioms Matching.receivers

end
end LECC.OmitRows
