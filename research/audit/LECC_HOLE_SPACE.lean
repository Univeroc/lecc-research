import LECC_HOLE_EXIT
import PaletteBlocks

/-! # Residual lists in the region of one fixed hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

def room (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) (i : E) :=
  (L i).filter fun t => ∀ j, Adj g i j → c j = t → j ∈ region g L e c

theorem roomMem : t ∈ room g L e c i ↔
    t ∈ L i ∧ ∀ j, Adj g i j → c j = t → j ∈ region g L e c := mem_filter

theorem Travel.here (r : Travel g L e c i d) : i ∈ region g L e c :=
  regionMem.mpr ⟨d,r⟩

theorem Travel.away (r : Travel g L e c i d) (out : j ∉ region g L e c) : d j = c j := by
  induction r with
  | start => rfl
  | @step i _ _ prev _ _ ih =>
    have ne : j ≠ i := fun eq => out (eq.symm ▸ prev.here)
    rw [Function.update_of_ne ne,ih]

theorem Travel.stays (r : Travel g L e c i d) :
    moves g L i d ⊆ room g L e c i := by
  intro t ht
  refine roomMem.mpr ⟨(mem_filter.mp ht).1,?_⟩
  intro j ij eq
  by_contra n
  have h : d j ∈ moves g L i d := (show d j = t from (r.away n).trans eq).symm ▸ ht
  exact n (Travel.step r ij h).here

theorem Travel.legal (r : Travel g L e c i d) (base : Near g L e c) (ji : j ≠ i) :
    d j ∈ room g L e c j := by
  have good := r.near base
  refine roomMem.mpr ⟨good.1 _ (by simp [ji]),?_⟩
  intro z jz eq
  by_contra n
  have zi : z ≠ i := fun h => n (h.symm ▸ r.here)
  exact good.2 _ (by simp [ji]) _ (by simp [zi]) jz ((r.away n).trans eq).symm

theorem Travel.get (r : Travel g L e c i d) (base : Near g L e c)
    (ht : t ∈ room g L e c i) (bad : ¬ Sol g L) :
    ∃ j ∈ region g L e c, Adj g i j ∧ d j = t := by
  obtain ⟨j,hj⟩ := occupied bad (r.near base) (roomMem.mp ht).1
  obtain ⟨ij,eq⟩ := blockerMem.mp hj
  refine ⟨j,?_,ij,eq⟩
  by_contra n
  exact n ((roomMem.mp ht).2 j ij ((r.away n).symm.trans eq))

theorem Instance.roomSize (H : Instance g L k) (base : Near g L e c)
    (hi : i ∈ region g L e c) : 2 ≤ (room g L e c i).card := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  exact (H.moveCount (r.near base)).trans (card_le_card r.stays)

theorem Instance.nofit (H : Instance g L k) (base : Near g L e c) :
    ¬ Feasible g (region g L e c) (room g L e c) := by
  rintro ⟨d,ok⟩
  have out (i) (hi : i ∉ region g L e c) : i ∈ univ.erase e :=
    mem_erase.mpr ⟨fun eq => hi (eq.symm ▸ startMem),mem_univ _⟩
  have cross (i j) (hi : i ∈ region g L e c) (hj : j ∉ region g L e c)
      (a : Adj g i j) : d i ≠ c j := by
    intro eq
    exact hj ((roomMem.mp (ok.1 i hi)).2 j a eq.symm)
  apply H.bad
  refine ⟨fun i => if i ∈ region g L e c then d i else c i,?_,?_⟩
  · intro i j a
    dsimp
    split_ifs with hi hj hj
    · exact ok.2 _ hi _ hj a
    · exact cross _ _ hi hj a
    · exact (cross _ _ hj hi (flip a)).symm
    exact base.2 _ (out i hi) _ (out j hj) a
  intro i
  dsimp
  split
  next hi => exact (roomMem.mp (ok.1 i hi)).1
  next hi => exact base.1 i (out i hi)

def TwoRows (g : E → Sym2 V) (X : Finset E) : Prop :=
  ∃ s W, Proper g s ∧ (W : Finset ℕ).card = 2 ∧ ∀ i ∈ X, s i ∈ W

omit [Fintype E] in
theorem TwoRows.shrink (rows : TwoRows g X) (sub : Y ⊆ X) : TwoRows g Y := by
  obtain ⟨s,W,pr,sz,inside⟩ := rows
  exact ⟨s,W,pr,sz,fun i hi => inside i (sub hi)⟩

omit [Fintype E] in
theorem TwoRows.solve (rows : TwoRows g X) (sz : ∀ i ∈ X, 2 ≤ (N i).card) :
    Feasible g X N := by
  obtain ⟨s,W,pr,sw,inside⟩ := rows
  have small (i : E) : ∃ K ⊆ N i, i ∈ X → K.card = W.card := by
    by_cases hi : i ∈ X
    · obtain ⟨K,sub,eq⟩ := exists_subset_card_eq (sz i hi)
      exact ⟨K,sub,fun _ => eq.trans sw.symm⟩
    exact ⟨N i,Subset.rfl,fun h => (hi h).elim⟩
  choose K sub eq using small
  obtain ⟨d,good,_⟩ := LECC.PaletteBlocks.block (L := K) pr sw.le X inside
    eq ∅ (by simp) 0 (by simp)
  exact ⟨d,fun i hi => sub i (good.1 i hi),good.2⟩

theorem Instance.thinAt (H : Instance g L k) (base : Near g L e c)
    (rows : TwoRows g ((region g L e c).erase e)) (ht : t ∈ room g L e c e) :
    ∃ i ∈ region g L e c, Adj g e i ∧ (room g L e c i).card = 2 ∧
      t ∈ room g L e c i := by
  by_contra no
  let N (i : E) := if Adj g e i then (room g L e c i).erase t else room g L e c i
  have large (i) (hi : i ∈ (region g L e c).erase e) : 2 ≤ (N i).card := by
    have ir := (mem_erase.mp hi).2
    have lo := H.roomSize base ir
    unfold N
    split
    next ij =>
      by_cases tm : t ∈ room g L e c i
      · have ne : (room g L e c i).card ≠ 2 := fun eq => no ⟨i,ir,ij,eq,tm⟩
        rw [card_erase_of_mem tm]
        omega
      rwa [erase_eq_of_notMem tm]
    exact lo
  obtain ⟨d,good⟩ := rows.solve large
  have old : Valid g ((region g L e c).erase e) (room g L e c) d := by
    refine ⟨?_,good.2⟩
    intro i hi
    have h := good.1 i hi
    unfold N at h
    split at h
    · exact (mem_erase.mp h).2
    exact h
  apply H.nofit base
  refine ⟨_,old.add ht ?_⟩
  intro i hi
  obtain ⟨ir,ei⟩ := nbrMem.mp hi
  have h := good.1 i (mem_erase.mpr ⟨ei.1.symm,ir⟩)
  rw [show N i = _ from ite_eq_left ei] at h
  exact (mem_erase.mp h).1.symm

#print axioms Instance.nofit
#print axioms Instance.thinAt

end
end LECC.Hole
