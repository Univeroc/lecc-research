import LECC_SW_STAR_K
open Finset
open scoped Classical
namespace LECC.SWStarK
noncomputable section

/-- Unequal short lists admit a prescribed root row outside the set of
colours used at the small centre. The detachable rows must all be free
to permute in this version. -/
theorem different {I C : Type} [Fintype I] [DecidableEq C] {k : ℕ}
    (B : I → Finset C) (size : ∀ i, (B i).card = k-1)
    (a b : I) (ne : B a ≠ B b)
    (S : Finset C) (cap : Fintype.card I + S.card ≤ k) :
    ∃ z : I → C, Function.Injective z ∧ ∀ i, z i ∈ B i ∧ z i ∉ S := by
  let T (i) := B i \ S
  have hall (J : Finset I) : J.card ≤ (J.biUnion T).card := by
    by_cases top : J = univ
    · subst J
      have big : k ≤ (B a ∪ B b).card := by
        by_contra! small
        have h1 : B a = B a ∪ B b := eq_of_subset_of_card_le subset_union_left
          (by rw [size]; omega)
        have h2 : B b = B a ∪ B b := eq_of_subset_of_card_le subset_union_right
          (by rw [size]; omega)
        exact ne (h1.trans h2.symm)
      have sub : (B a ∪ B b) \ S ⊆ univ.biUnion T := by
        intro x hx
        obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
        rcases mem_union.mp h1 with h|h
        · exact mem_biUnion.mpr ⟨a,mem_univ _,mem_sdiff.mpr ⟨h,h2⟩⟩
        exact mem_biUnion.mpr ⟨b,mem_univ _,mem_sdiff.mpr ⟨h,h2⟩⟩
      have q := (le_card_sdiff S (B a ∪ B b)).trans (card_le_card sub)
      rw [card_univ]
      omega
    by_cases pos : J.Nonempty
    · obtain ⟨i,hi⟩ := pos
      have sub : B i \ S ⊆ J.biUnion T := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
      have h := (le_card_sdiff S (B i)).trans (card_le_card sub)
      have := (card_lt_iff_ne_univ _).mpr top
      rw [size] at h
      omega
    rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨z,hz,fun i => mem_sdiff.mp (hm i)⟩

/-- F j comprises the exchangeable columns seen by missing ordinary row j.
This statement checks the counting threshold, not graph connectivity. -/
theorem commonColumn {R J : Type} [Fintype R] [Fintype J] [DecidableEq R]
    (F : J → Finset R) {d t : ℕ} (pos : 0 < t)
    (size : Fintype.card R = d + (t-1)) (miss : Fintype.card J = t)
    (rows : ∀ j, (F j).card = d)
    (enough : (t-1)*(t-1) < d) :
    ∃ r, ∀ j, r ∈ F j := by
  let L (j : J) := univ \ F j
  have n (j : J) : (L j).card = t-1 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (F j))
    rw [card_univ,size,rows] at h
    dsimp [L]
    omega
  have lim : (univ.biUnion L).card < (univ : Finset R).card := by
    have h := card_biUnion_le (s := univ) (t := L)
    rw [sum_const_nat (fun j _ => n j),card_univ,miss] at h
    have id : t * (t-1) = (t-1)*(t-1) + (t-1) := by
      simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] using (Nat.succ_mul (t-1) (t-1))
    rw [card_univ,size]
    omega
  obtain ⟨r,_,hn⟩ := exists_mem_notMem_of_card_lt_card lim
  exact ⟨r,fun j => by_contra fun no =>
    hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_sdiff.mpr ⟨mem_univ _,no⟩⟩)⟩

#print axioms different
#print axioms commonColumn

/-- Keep m-1 short parallel edges in the smaller instance. Their colours
protect all subsets not containing a, even when many lists are equal.
For every remaining subset we charge only its actual overlap with W. -/
theorem fromPartial {I C : Type} [Fintype I] [DecidableEq C]
    (B : I → Finset C) (a : I) (S W : Finset C) (y : I → C)
    (inj : ∀ i j, i ≠ a → j ≠ a → y i = y j → i = j)
    (fit : ∀ i, i ≠ a → y i ∈ B i ∧ y i ∉ S ∧ y i ∉ W)
    (room : ∀ J : Finset I, a ∈ J →
      J.card + S.card + (J.biUnion B ∩ W).card ≤ (J.biUnion B).card) :
    ∃ b : I → C, Function.Injective b ∧ ∀ i, b i ∈ B i ∧ b i ∉ S ∧ b i ∉ W := by
  let T := fun i => (B i \ W) \ S
  have hall (J : Finset I) : J.card ≤ (J.biUnion T).card := by
    by_cases ha : a ∈ J
    · have sub : ((J.biUnion B) \ W) \ S ⊆ J.biUnion T := by
        intro x hx
        obtain ⟨p,q⟩ := mem_sdiff.mp hx
        obtain ⟨r,s⟩ := mem_sdiff.mp p
        obtain ⟨i,hi,xi⟩ := mem_biUnion.mp r
        exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xi,s⟩,q⟩⟩
      have lim := (le_card_sdiff S ((J.biUnion B) \ W)).trans (card_le_card sub)
      have eq := card_sdiff_add_card_inter (J.biUnion B) W
      have := room J ha
      omega
    have ne (i) (hi : i ∈ J) : i ≠ a := fun h => ha (h ▸ hi)
    apply card_le_card_of_injOn y
    · intro i hi
      obtain ⟨p,q,r⟩ := fit i (ne i hi)
      exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p,r⟩,q⟩⟩
    exact fun i hi j hj => inj i j (ne i hi) (ne j hj)
  obtain ⟨b,hb,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨b,hb,fun i => ?_⟩
  obtain ⟨p,q⟩ := mem_sdiff.mp (hm i)
  exact ⟨(mem_sdiff.mp p).1,q,(mem_sdiff.mp p).2⟩

#print axioms fromPartial

end
end LECC.SWStarK
