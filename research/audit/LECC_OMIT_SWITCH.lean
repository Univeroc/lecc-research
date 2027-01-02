import LECC_OMIT_RESTORE

/-! # Ordinary row switches and the two endpoint slots of a connected piece -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

def change (A B P : Finset E) := (A \ P) ∪ (B ∩ P)

theorem changeSub : change A B P ⊆ A ∪ B :=
  union_subset (sdiff_subset.trans subset_union_left) (inter_subset_left.trans subset_union_right)

theorem changePair (A B P : Finset E) :
    change A B P ∪ change B A P = A ∪ B := by
  ext i
  simp only [change,mem_union,mem_sdiff,mem_inter]
  by_cases t : i ∈ P <;> simp [t,or_comm]

theorem changeOut (n : i ∉ P) : i ∈ change A B P ↔ i ∈ A := by simp [change,n]
theorem changeIn (p : i ∈ P) : i ∈ change A B P ↔ i ∈ B := by simp [change,p]

theorem changeDis (d : Disjoint A B) : Disjoint (change A B P) (change B A P) := by
  apply disjoint_left.mpr
  intro i ia ib
  by_cases t : i ∈ P
  · exact disjoint_left.mp d ((changeIn t).mp ib) ((changeIn t).mp ia)
  exact disjoint_left.mp d ((changeOut t).mp ia) ((changeOut t).mp ib)

theorem Matching.change (m : Matching g A) (n : Matching g B) (cl : Closed g (A ∪ B) P) :
    Matching g (OmitRows.change A B P) := by
  intro i hi j hj ij
  by_cases t : i ∈ P
  · have h := cl i t j (changeSub hj) ij
    exact n i ((changeIn t).mp hi) j ((changeIn h).mp hj) ij
  have h : j ∉ P := fun jp => t (cl j jp i (changeSub hi) (rev ij))
  exact m i ((changeOut t).mp hi) j ((changeOut h).mp hj) ij

theorem Rows.turn (row : Rows g D A B C) (cl : Closed g (A ∪ B) P) :
    Rows g D (change A B P) (change B A P) C := by
  refine ⟨row.first.change row.second cl,
    row.second.change row.first (by rwa [union_comm]),row.third,?_,?_⟩
  · rw [changePair]
    exact row.allowed
  rw [changePair]
  exact row.cover

theorem Rows.rotate (row : Rows g D A B C) : Rows g D B C A := by
  have eq : B ∪ C ∪ A = A ∪ B ∪ C := by rw [union_comm _ A,union_assoc]
  exact ⟨row.second,row.third,row.first,by rw [eq]; exact row.allowed,
    by rw [eq]; exact row.cover⟩

theorem Slots (part : Part g H P) (m : Matching g B) (n : Matching g C)
    (eq : H = B ∪ C) (d : Matching g D)
    (eD : e ∈ D) (fD : f ∈ D) (ne : e ≠ f)
    (er : ∃ v, v ∈ g e ∧ Solo g H r v) (fq : ∃ v, v ∈ g f ∧ Solo g H q v)
    (rp : r ∈ P) (qp : q ∈ P)
    (ip : i ∈ P) (isol : ∃ v, Solo g H i v) : i = r ∨ i = q := by
  obtain ⟨v,ve,rv⟩ := er
  obtain ⟨u,uf,qu⟩ := fq
  have dist : v ≠ u := fun h => ne (d.ends eD fD ve (h.symm ▸ uf))
  by_cases same : r = q
  · subst q
    have cl : Closed g P {r} := by
      intro z hz j hj zj
      rw [mem_singleton] at hz
      subst z
      obtain ⟨_,w,wr,wj⟩ := zj
      rw [(Sym2.mem_and_mem_iff dist).mp ⟨rv.1,qu.1⟩,Sym2.mem_iff] at wr
      apply mem_singleton.mpr
      rcases wr with rfl | rfl
      · exact rv.2 _ (part.sub hj) wj
      exact qu.2 _ (part.sub hj) wj
    exact .inl (mem_singleton.mp
      (part.linked {r} (singleton_subset_iff.mpr rp) (singleton_nonempty _) cl ip))
  have bound (j) (hj : j ∈ P) : (nb g P j).card ≤ 2 :=
    (card_le_card (nbSub (part.sub.trans eq.le))).trans (m.pair n _ (eq.le (part.sub hj)))
  let W := P.filter fun x => (nb g P x).card ≤ 1
  have add (x) (hx : x ∈ P) (one : ∃ v, Solo g H x v) : x ∈ W := by
    obtain ⟨_,s⟩ := one
    exact mem_filter.mpr ⟨hx,(card_le_card (nbSub part.sub)).trans
      (s.leaf m n eq.le (part.sub hx))⟩
  have sub : ({r,q} : Finset E) ⊆ W :=
    insert_subset (add _ rp ⟨v,rv⟩) (singleton_subset_iff.mpr (add _ qp ⟨u,qu⟩))
  have full : W = {r,q} := (eq_of_subset_of_card_le sub
    (by rw [card_pair same]; exact part.linked.tree.leaves bound)).symm
  have here := add _ ip isol
  rw [full,mem_insert,mem_singleton] at here
  exact here

theorem Matching.contact (m : Matching g B) (ib : i ∈ B) (ei : Adj g e i)
    (none : ∀ j ∈ C, ¬Adj g e j) (ec : e ∉ C) :
    ∃ v, Solo g (B ∪ C) i v := by
  obtain ⟨_,v,ve,vi⟩ := ei
  refine ⟨v,vi,?_⟩
  intro j hj vj
  rcases mem_union.mp hj with jb | jc
  · exact m.ends jb ib vj vi
  exact False.elim (none j jc ⟨fun t => ec (t.symm ▸ jc),v,ve,vj⟩)

#print axioms Rows.turn
#print axioms Slots

end
end LECC.OmitRows
