import LECC_HOLE_REBASE
import LECC_HOLE_LEAST

/-! # Two available holes in every row of a three-row decomposition -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem twoRowsOfPartial (pr : ∀ i ∈ T, ∀ j ∈ T, Adj g i j → s i ≠ s j)
    (sw : W.card = 2) (st : ∀ i ∈ T, s i ∈ W) : TwoRows g T := by
  let n := W.sup id
  let enum := Fintype.equivFin E
  let z (i : E) := if i ∈ T then s i else n + 1 + (enum i).val
  have le (i : E) (hi : i ∈ T) : s i ≤ n := le_sup (f := id) (st i hi)
  refine ⟨z,W,?_,sw,fun i hi => by simpa [z,hi] using st i hi⟩
  intro i j a eq
  unfold z at eq
  split_ifs at eq with hi hj hj
  · exact pr _ hi _ hj a eq
  · have := le i hi; omega
  · have := le j hj; omega
  exact a.1 (enum.injective (Fin.ext (by omega)))

theorem Instance.everyRow (H : Instance g L k) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (mix : MixedZone g L e c)
    (pr : ∀ i ∈ region g L e c, ∀ j ∈ region g L e c, Adj g i j → s i ≠ s j)
    (three : ∀ i ∈ region g L e c, s i < 3) (a : ℕ) (ha : a < 3) :
    2 ≤ ((region g L e c).filter fun j => s j = a).card := by
  let T := (region g L e c).filter fun j => s j ≠ a
  have sub : T ⊆ region g L e c := filter_subset ..
  have sw : ((range 3).erase a).card = 2 := by
    rw [card_erase_of_mem (mem_range.mpr ha),card_range]
  have rows := twoRowsOfPartial (T := T)
    (fun i hi j hj => pr i (sub hi) j (sub hj)) sw
    (fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2,mem_range.mpr (three i (sub hi))⟩)
  refine (H.pairOutside nl base mix rows).trans (card_le_card ?_)
  intro i hi
  obtain ⟨ir,nt⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨ir,not_not.mp fun h => nt (mem_filter.mpr ⟨ir,h⟩)⟩

theorem Instance.rowFromSingle (H : Instance g L 3) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (single : Single g L u e)
    (pr : Proper g s) (three : ∀ i, s i < 3) (a : ℕ) (ha : a < 3) :
    2 ≤ ((region g L e c).filter fun j => s j = a).card := by
  obtain ⟨f,ne,uf,mv⟩ := H.donor base single.1
  have adj : Adj g e f := ⟨ne.symm,u,single.1,uf⟩
  have step : Travel g L e c f (Function.update c e (c f)) := .step .start adj mv
  exact H.everyRow nl base ⟨f,step.here,e,startMem,single.2 _ ne uf⟩
    (fun i _ j _ => pr i j) (fun i _ => three i) a ha

namespace Junction

theorem Least.doubleReach {B : Finset (V × ℕ)} (D : Least g L s B k) (u : V) (e f : E)
    (ue : u ∈ g e) (uf : u ∈ g f) (diff : L e ≠ L f) :
    ∃ i j c t d, Transfer g L u (L e) c i j ∧ Travel g L i c t d ∧
      Travel g L j c t d ∧ Near g L t d ∧ 3 ≤ (moves g L t d).card ∧
      (∀ T, TwoRows g T → 2 ≤ (region g L i c \ T).card) ∧
      region g L i c = region g L j c := by
  obtain ⟨i,j,c,t,d,tr,p,q,near,big⟩ := D.sharedExit u e f ue uf diff
  have mix : MixedZone g L i c := ⟨i,startMem,j,tr.across.1.here,tr.different⟩
  exact ⟨i,j,c,t,d,tr,p,q,near,big,fun _ => D.instanceOf.pairOutside D.loop tr.near mix,
    (tr.across.1.regionEq tr.near).symm⟩

end Junction

#print axioms Instance.everyRow
#print axioms Instance.rowFromSingle
#print axioms Junction.Least.doubleReach

end
end LECC.Hole
