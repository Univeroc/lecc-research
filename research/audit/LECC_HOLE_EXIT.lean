import LECC_HOLE_ORBIT

/-!
# A locked orbit forces identical lists, and an exit criterion

The outside is taken from the initial genuine near colouring, regardless
of the new colours chosen on the region. The exit conclusion refers to
a state reachable from that very colouring.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {e f i j : E} {u : V}
  {L : E → Finset ℕ} {c d : E → ℕ} {k : ℕ} {C : Finset ℕ}

def trim (L : E → Finset ℕ) (C : Finset ℕ) (i : E) := L i \ C

theorem Locked.sub (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) : core g L e c ⊆ L i := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  rw [← (K.preserve H r).1]
  exact sdiff_subset

theorem Locked.size (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) : (trim L (core g L e c) i).card = 2 := by
  have sz := H.coreCard K.initial (K.two .start)
  have count := card_sdiff_add_card_eq_card (K.sub H hi)
  rw [H.size] at count
  unfold trim
  omega

theorem Locked.partial (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) :
    Feasible g ((region g L e c).erase i) (trim L (core g L e c)) := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  have ok := r.near K.initial
  have inc : (region g L e c).erase i ⊆ univ.erase i := erase_subset_erase i (subset_univ _)
  refine ⟨d,?_,fun j hj t ht => ok.2 j (inc hj) t (inc ht)⟩
  intro j hj
  refine mem_sdiff.mpr ⟨ok.1 j (inc hj),?_⟩
  intro hjc
  have fr := K.cold H (mem_erase.mp hj).2
  rw [← (K.preserve H r).2] at fr
  exact fr (frozenMem.mpr ⟨(mem_erase.mp hj).1,hjc⟩)

theorem Locked.impossible (K : Locked g L e c) (H : Instance g L k) :
    ¬ Feasible g (region g L e c) (trim L (core g L e c)) := by
  rintro ⟨d,ok⟩
  have out (i) (hi : i ∉ region g L e c) : i ∈ univ.erase e :=
    mem_erase.mpr ⟨fun eq => hi (eq.symm ▸ startMem),mem_univ _⟩
  have cross (i j) (hi : i ∈ region g L e c) (hj : j ∉ region g L e c)
      (a : Adj g i j) : d i ≠ c j := by
    intro eq
    exact (mem_sdiff.mp (ok.1 i hi)).2 (eq.symm ▸ K.border H hi a hj)
  apply H.bad
  refine ⟨fun i => if i ∈ region g L e c then d i else c i,?_,?_⟩
  · intro i j a
    dsimp
    split_ifs with hi hj hj
    · exact ok.2 _ hi _ hj a
    · exact cross _ _ hi hj a
    · exact (cross _ _ hj hi (flip a)).symm
    exact K.initial.2 _ (out i hi) _ (out j hj) a
  intro i
  dsimp
  split_ifs with hi
  · exact (mem_sdiff.mp (ok.1 i hi)).1
  exact K.initial.1 i (out i hi)

theorem Locked.agree (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) (hj : j ∈ region g L e c) (a : Adj g i j) :
    L i = L j := by
  have sub := pinTwo (K.impossible H) (K.partial H hi)
    (fun t ht => (K.size H ht).ge) (fun _ ht => K.lowDegree H ht) hi (nbrMem.mpr ⟨hj,a⟩)
  apply eq_of_subset_of_card_le _ (by rw [H.size,H.size])
  intro z hz
  by_cases h : z ∈ core g L e c
  · exact K.sub H hj h
  exact (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hz,h⟩))).1

theorem Locked.allAgree (K : Locked g L e c) (H : Instance g L k)
    (hi : i ∈ region g L e c) : L e = L i := by
  obtain ⟨d,r⟩ := regionMem.mp hi
  clear hi
  induction r with
  | start => rfl
  | step prev a hm ih =>
    exact ih.trans (K.agree H (regionMem.mpr ⟨_,prev⟩)
      (regionMem.mpr ⟨_,.step prev a hm⟩) a)

theorem Instance.donor (H : Instance g L k) (h : Near g L e c) (ue : u ∈ g e) :
    ∃ f, f ≠ e ∧ u ∈ g f ∧ c f ∈ moves g L e c := by
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp ue
  obtain ⟨x,hx,nx⟩ := H.gap (e := e) (u := v) (by simp [ends]) c
  have hit := missing H.bad h (ends.trans Sym2.eq_swap) hx nx
  obtain ⟨f,nf,uf,rfl⟩ := rimMem.mp hit.2
  exact ⟨f,nf,uf,hit.1⟩

theorem Locked.twin (K : Locked g L e c) (H : Instance g L k) (ue : u ∈ g e) :
    ∃ f, f ≠ e ∧ u ∈ g f ∧ L f = L e := by
  obtain ⟨f,ne,uf,hm⟩ := H.donor K.initial ue
  have a : Adj g e f := ⟨ne.symm,u,ue,uf⟩
  exact ⟨f,ne,uf,(K.allAgree H (regionMem.mpr ⟨_,.step .start a hm⟩)).symm⟩

theorem Instance.exitAt (H : Instance g L k) (h : Near g L e c) (ue : u ∈ g e)
    (single : ∀ f, f ≠ e → u ∈ g f → L f ≠ L e) :
    ∃ i d, Travel g L e c i d ∧ Near g L i d ∧ 3 ≤ (moves g L i d).card := by
  by_contra fail
  have K : Locked g L e c := by
    refine ⟨h,?_⟩
    intro i d r
    by_contra! lt
    exact fail ⟨i,d,r,r.near h,lt⟩
  obtain ⟨f,ne,uf,eq⟩ := K.twin H ue
  exact single f ne uf eq

#print axioms Locked.agree
#print axioms Locked.twin
#print axioms Instance.exitAt

end
end LECC.Hole
