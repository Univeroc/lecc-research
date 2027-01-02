import LECC_HOLE_STRIPPAIR

/-! # Counting distinct forced ends using distinct left leaves of the same colour -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

omit [Fintype E] in
theorem peelExists (H : PathData g N B T c) (m : Forced g N B T t v) :
    ∃ u i, Peel g N B T c u v i t := by
  obtain ⟨i,hi,vi,ci⟩ := m.all c H.good
  obtain ⟨u,x,ends,bu,bx⟩ := H.cut hi
  have xv := H.cut.swap.unique hi (by simp [ends]) vi bx m.right
  exact ⟨u,i,H,m.right,m.single,hi,xv ▸ ends,bu,ci⟩

omit [Fintype E] in
theorem Peel.split (A : Peel g N B T c u v i t) :
    (arms g T u).card ≤ 1 ∨ ∃ w j, Double g N B T c u v w i j t := by
  by_cases one : (arms g T u).card ≤ 1
  · exact .inl one
  have two : ∃ j ∈ T, u ∈ g j ∧ i ≠ j := by
    by_contra no
    apply one
    apply card_le_one.mpr
    have single (f) (hf : f ∈ arms g T u) : i = f :=
      not_not.mp fun ne => no ⟨f,(arm.mp hf).1,(arm.mp hf).2,ne⟩
    exact fun f hf h hh => (single f hf).symm.trans (single h hh)
  obtain ⟨j,hj,uj,ne⟩ := two
  obtain ⟨w,ends,bw⟩ := A.data.dest hj uj A.left
  exact .inr ⟨w,j,A,hj,ends,ne,bw⟩

omit [Fintype E] in
theorem PathData.count (H : PathData g N B T c) (asked : ∀ v ∈ D, Forced g N B T t v) :
    D.card ≤ (leaves g B T c t).card := by
  induction T using Finset.strongInductionOn generalizing D with
  | _ T ih =>
    by_cases emp : D = ∅
    · simp [emp]
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨u,i,A⟩ := peelExists H (asked v hv)
    have ss : rest g T u ⊂ T :=
      (ssubset_iff_of_subset restSub).mpr ⟨i,A.here,fun h => (restMem.mp h).2 A.atU⟩
    have pass (ext : Lift g N (rest g T u) T) (y) (hy : y ∈ D.erase v) :
        Forced g N B (rest g T u) t y :=
      A.other ext (mem_erase.mp hy).1 (asked _ (mem_erase.mp hy).2)
    have dec := card_erase_add_one hv
    rcases A.split with one | ⟨w,j,pair⟩
    · have le := ih _ ss (H.restrict restSub) (pass (A.liftOne one))
      have sub := le.trans (card_le_card A.newLeaves)
      have hu := leafMem.mpr ⟨A.left,one,i,A.here,A.atU,A.col⟩
      have eq := card_erase_add_one hu
      omega
    have fresh : w ∉ D.erase v := fun h => pair.notForced (asked _ (mem_erase.mp h).2)
    have next (y) (hy : y ∈ insert w (D.erase v)) : Forced g N B (rest g T u) t y := by
      rcases mem_insert.mp hy with rfl|hy
      · exact pair.next (asked v hv)
      exact pass (pair.lift (asked v hv)) y hy
    have le := ih _ ss (H.restrict restSub) next
    rw [card_insert_of_notMem fresh,dec] at le
    exact le.trans (card_le_card (A.newLeaves.trans (erase_subset ..)))

#print axioms PathData.count

end Stripe

end
end LECC.Hole
