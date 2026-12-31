import LECC_OMIT_TASKS

/-! # Growing one colouring along the union of the chosen paths -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

structure Stage (g : E → Sym2 V) (L K : E → Finset ℕ) (D S X : Finset E)
    (h : E → ℕ) (ρ ξ η : E → E) (p d : E → ℕ) : Prop where
  sub : X ⊆ S
  initial : ∀ i ∈ S, h i = 0 → i ∈ X
  down : ∀ i ∈ X, ∀ j ∈ S, h j < h i → j ∈ X
  good : Good g K X d
  ready : ∀ i ∈ X, h i = 0 → d i = p i
  saved : ∀ e ∈ D, η e ∈ X → Leftover (L e) (p (ρ e)) (d (ξ e)) (d (η e))

theorem Tasks.begin (J : Tasks g L H D S h ρ ξ η) (ord : Order g S h)
    (pre : Preset L K D S ρ ξ η c p) :
    Stage g L K D S (S.filter fun i => h i = 0) h ρ ξ η p p := by
  refine ⟨filter_subset ..,fun _ hi h0 => mem_filter.mpr ⟨hi,h0⟩,?_,
    ⟨fun i hi => pre.fit i (mem_filter.mp hi).1,?_⟩,fun _ _ _ => rfl,?_⟩
  · intro i hi _ _ lt
    rw [(mem_filter.mp hi).2] at lt
    omega
  · intro i hi j hj ij
    obtain ⟨is,i0⟩ := mem_filter.mp hi
    obtain ⟨js,j0⟩ := mem_filter.mp hj
    exact False.elim (ord.diff _ is _ js ij (i0.trans j0.symm))
  intro e he z
  obtain ⟨es,e0⟩ := mem_filter.mp z
  have h0 := (J.before he es).2
  omega

theorem Stage.pick (P : Stage g L K D S X h ρ ξ η p d)
    (J : Tasks g L H D S h ρ ξ η) (ord : Order g S h)
    (pre : Preset L K D S ρ ξ η c p) (two : ∀ j ∈ S, (K j).card = 2)
    (is : i ∈ S) (n : i ∉ X) (past : ∀ j ∈ S, h j < h i → j ∈ X) :
    ∃ y ∈ K i, (∀ j ∈ X, Adj g i j → y ≠ d j) ∧
      ∀ e ∈ D, η e = i → Leftover (L e) (p (ρ e)) (d (ξ e)) y := by
  have one : (nb g X i).card ≤ 1 := by
    refine (card_le_card ?_).trans (ord.one i is)
    intro x hx
    obtain ⟨hs,ix⟩ := mem_nb.mp hx
    refine mem_filter.mpr ⟨mem_nb.mpr ⟨P.sub hs,ix⟩,?_⟩
    exact lt_of_not_ge fun le =>
      n (P.down _ hs _ is (lt_of_le_of_ne le (ord.diff i is x (P.sub hs) ix)))
  by_cases hit : ∃ e ∈ D, η e = i
  · obtain ⟨e,he,rfl⟩ := hit
    obtain ⟨xs,lt⟩ := J.before he is
    have good := mem_nb.mpr ⟨past _ xs lt,rev (J.pair e he).2.2⟩
    obtain ⟨y,hy,ne,keep⟩ :=
      (pre.warm e he is).extend (J.size _ he) (two _ is) (d (ξ e))
    refine ⟨y,hy,?_,?_⟩
    · intro z hz ez
      rwa [card_le_one.mp one z (mem_nb.mpr ⟨hz,ez⟩) _ good]
    intro f hf eq
    exact J.oneEnd ord he hf is eq.symm ▸ keep
  have avail : ∃ y ∈ K i, ∀ j ∈ X, Adj g i j → y ≠ d j := by
    obtain ⟨y,hy,not⟩ := exists_mem_notMem_of_card_lt_card
      (show ((nb g X i).image d).card < (K i).card by
        rw [two _ is]
        exact (card_image_le.trans one).trans_lt (by decide))
    exact ⟨y,hy,fun j hj ij eq => not (mem_image.mpr ⟨j,mem_nb.mpr ⟨hj,ij⟩,eq.symm⟩)⟩
  obtain ⟨y,hy,safe⟩ := avail
  exact ⟨y,hy,safe,fun e he eq => False.elim (hit ⟨e,he,eq⟩)⟩

theorem Stage.add (P : Stage g L K D S X h ρ ξ η p d)
    (J : Tasks g L H D S h ρ ξ η) (ord : Order g S h)
    (pre : Preset L K D S ρ ξ η c p) (two : ∀ j ∈ S, (K j).card = 2)
    (is : i ∈ S) (n : i ∉ X) (past : ∀ j ∈ S, h j < h i → j ∈ X) :
    ∃ b, Stage g L K D S (insert i X) h ρ ξ η p b := by
  obtain ⟨y,yi,ne,save⟩ := P.pick J ord pre two is n past
  let b (j) := if j = i then y else d j
  have bi : b i = y := by simp [b]
  have keep (j) (hj : j ∈ X) : b j = d j := by
    have ni : j ≠ i := fun eq => n (eq ▸ hj)
    simp [b,ni]
  refine ⟨b,insert_subset is P.sub,fun j js h0 => mem_insert_of_mem (P.initial _ js h0),
    ?_,⟨?_,?_⟩,?_,?_⟩
  · intro j hj z zs lt
    apply mem_insert_of_mem
    rcases mem_insert.mp hj with rfl | t
    · exact past z zs lt
    exact P.down _ t z zs lt
  · intro j hj
    rcases mem_insert.mp hj with rfl | t
    · rwa [bi]
    rw [keep _ t]
    exact P.good.1 _ t
  · intro j hj z hz jz
    rcases mem_insert.mp hj with rfl | t
    · have tx := (mem_insert.mp hz).resolve_left jz.1.symm
      rw [bi,keep _ tx]
      exact ne z tx jz
    rcases mem_insert.mp hz with rfl | u
    · rw [keep _ t,bi]
      exact (ne _ t (rev jz)).symm
    rw [keep _ t,keep _ u]
    exact P.good.2 _ t _ u jz
  · intro j hj h0
    have jx := P.initial j ((insert_subset is P.sub) hj) h0
    exact (keep _ jx).trans (P.ready j jx h0)
  intro e he hz
  rcases mem_insert.mp hz with eq | u
  · subst i
    obtain ⟨xs,lt⟩ := J.before he is
    rw [bi,keep _ (past _ xs lt)]
    exact save _ he rfl
  obtain ⟨xs,lt⟩ := J.before he (P.sub u)
  rw [keep _ (P.down _ u _ xs lt),keep _ u]
  exact P.saved _ he u

#print axioms Stage.add

end
end LECC.OmitRows
