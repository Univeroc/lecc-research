import LECC_OMIT_STAGE

/-! # A simultaneous list extension on two ordinary rows with remote requests -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

def Matching (g : E → Sym2 V) (A : Finset E) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ¬ Adj g i j

theorem Matching.sub (m : Matching g A) (h : B ⊆ A) : Matching g B :=
  fun _ hi _ hj => m _ (h hi) _ (h hj)

theorem Matching.ends (m : Matching g A) (hi : i ∈ A) (hj : j ∈ A)
    (vi : v ∈ g i) (vj : v ∈ g j) : i = j :=
  by_contra fun ne => m _ hi _ hj ⟨ne,v,vi,vj⟩

theorem Matching.neighbours (m : Matching g A) (i : E) :
    (nb g A i).card ≤ 2 := by
  obtain ⟨⟨v,w⟩,eq⟩ := Sym2.mk_surjective (g i)
  change s(v,w) = g i at eq
  let F (u) := A.filter fun j => u ∈ g j
  have atOne (u) : (F u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xs,xu⟩ := mem_filter.mp hx
    obtain ⟨ys,yu⟩ := mem_filter.mp hy
    exact m.ends xs ys xu yu
  have sub : nb g A i ⊆ F v ∪ F w := by
    intro j hj
    obtain ⟨ja,_,u,ui,uj⟩ := mem_nb.mp hj
    rw [← eq,Sym2.mem_iff] at ui
    rcases ui with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨ja,uj⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ja,uj⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (atOne v) (atOne w)))

theorem Matching.pair (m : Matching g A) (n : Matching g B) :
    ∀ i ∈ A ∪ B, (nb g (A ∪ B) i).card ≤ 2 := by
  intro i hi
  rcases mem_union.mp hi with ia | ib
  · refine (card_le_card ?_).trans (n.neighbours i)
    intro j hj
    obtain ⟨z,ij⟩ := mem_nb.mp hj
    exact mem_nb.mpr ⟨(mem_union.mp z).resolve_left fun ja => m i ia j ja ij,ij⟩
  refine (card_le_card ?_).trans (m.neighbours i)
  intro j hj
  obtain ⟨z,ij⟩ := mem_nb.mp hj
  exact mem_nb.mpr ⟨(mem_union.mp z).resolve_right fun jb => n i ib j jb ij,ij⟩

theorem Matching.solve [Fintype E] (m : Matching g A) (n : Matching g B)
    (sub : H ⊆ A ∪ B) (two : ∀ i ∈ H, (K i).card = 2) :
    ∃ c, Good g K H c := by
  let e := Fintype.equivFin E
  let s (i : E) := if i ∈ A then 0 else if i ∈ B then 1 else (e i).val + 2
  have prop : Proper g s := by
    intro i j ij he
    unfold s at he
    split_ifs at he <;> first
      | exact m i (by assumption) j (by assumption) ij
      | exact n i (by assumption) j (by assumption) ij
      | omega
      | exact ij.1 (e.injective (Fin.ext (by omega)))
  have cw (i) (hi : i ∈ H) : s i ∈ ({0,1} : Finset ℕ) := by
    rcases mem_union.mp (sub hi) with ia | ib
    · simp [s,ia]
    by_cases ia : i ∈ A <;> simp [s,ia,ib]
  obtain ⟨c,h,_⟩ := block (L := K) prop (show ({0,1} : Finset ℕ).card ≤ 2 from card_le_two) H cw
    (fun i hi => by simp [two _ hi]) ∅ (by simp) 0 (by simp)
  exact ⟨c,h⟩

theorem Tasks.finish (J : Tasks g L H D S h ρ ξ η) (go : Run g H R S h)
    (pre : Preset L K D S ρ ξ η c p) (two : ∀ j ∈ H, (K j).card = 2) :
    ∃ d, Stage g L K D S S h ρ ξ η p d := by
  let V := S.powerset.filter fun X => ∃ d, Stage g L K D S X h ρ ξ η p d
  have seed : V.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),
    p,J.begin go.toOrder pre⟩⟩
  obtain ⟨X,hx,m⟩ := exists_max_image V Finset.card seed
  obtain ⟨d,P⟩ := (mem_filter.mp hx).2
  by_cases eq : X = S
  · exact ⟨d,eq ▸ P⟩
  have ne : (S \ X).Nonempty := sdiff_nonempty.mpr fun l => eq (Subset.antisymm P.sub l)
  obtain ⟨i,hi,first⟩ := exists_min_image _ h ne
  obtain ⟨si,ni⟩ := mem_sdiff.mp hi
  have past (j) (sj : j ∈ S) (lt : h j < h i) : j ∈ X :=
    by_contra fun nj => lt.not_ge (first j (mem_sdiff.mpr ⟨sj,nj⟩))
  obtain ⟨b,bh⟩ := P.add J go.toOrder pre (fun j hj => two _ (go.sub hj)) si ni past
  have l := m _ (mem_filter.mpr ⟨mem_powerset.mpr bh.sub,b,bh⟩)
  rw [card_insert_of_notMem ni] at l
  omega

theorem Tasks.paint [Fintype E] (J : Tasks g L H D S h ρ ξ η) (go : Run g H R S h)
    (m : Matching g A) (n : Matching g B) (sub : H ⊆ A ∪ B)
    (two : ∀ j ∈ H, (K j).card = 2) :
    ∃ b, Good g K H b ∧ ∀ e ∈ D, Leftover (L e) (b (ρ e)) (b (ξ e)) (b (η e)) := by
  obtain ⟨c,hc⟩ := m.solve n (sdiff_subset.trans sub : H \ S ⊆ A ∪ B)
    (fun _ p => two _ (mem_sdiff.mp p).1)
  obtain ⟨p,pre⟩ := J.preset go.sub two c
  obtain ⟨d,st⟩ := J.finish go pre two
  let b (i) := if i ∈ S then d i else c i
  have hot (i) (hi : i ∈ S) : b i = d i := by simp [b,hi]
  have cold (i) (ni : i ∉ S) : b i = c i := by simp [b,ni]
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases it : i ∈ S
    · rw [hot _ it]
      exact st.good.1 _ it
    rw [cold _ it]
    exact hc.1 _ (mem_sdiff.mpr ⟨hi,it⟩)
  · intro i hi j hj ij
    by_cases it : i ∈ S
    · have jt := go.closed _ it _ hj ij
      rw [hot _ it,hot _ jt]
      exact st.good.2 _ it _ jt ij
    have jt : j ∉ S := fun u => it (go.closed _ u _ hi (rev ij))
    rw [cold _ it,cold _ jt]
    exact hc.2 _ (mem_sdiff.mpr ⟨hi,it⟩) _ (mem_sdiff.mpr ⟨hj,jt⟩) ij
  intro e he
  obtain ⟨i,h0⟩ := J.start _ he
  rw [hot _ i,st.ready _ i h0]
  rcases J.side _ he with ⟨xn,yn⟩ | ⟨xs,ys,_⟩
  · rw [cold _ xn,cold _ yn]
    exact pre.cold _ he yn
  rw [hot _ xs,hot _ ys]
  exact st.saved _ he ys

#print axioms Matching.solve
#print axioms Tasks.paint

end
end LECC.OmitRows
