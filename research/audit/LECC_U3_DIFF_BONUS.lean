import LECC_U3_DIFF_MARKS

/-! Count the compensating rows, and use the three palette cases. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L D : Lists n}
    {b : Row n} {i : Col n} {M N H : Finset (Row n)} {y : Row n → Word n}
    {E : Col n → Finset ℕ}

def hits (E : Col n → Finset ℕ) (x : Word n) :=
  univ.filter (fun i => x i ∈ E i)

@[simp] theorem in_hits : i ∈ hits E x ↔ x i ∈ E i := by simp [hits]

theorem Marks.avail (m : Marks L univ M y) (mb : b ∈ M) (i : Col n) :
    y b i ∈ RowCore.avail L b i := by
  rw [m.list b (mem_univ _) (m.single b mb)]; simp

theorem Marks.bounds (m : Marks L univ M y) (fixed : Fixed L univ)
    (eq : P = palette L x)
    (big : n < (Rectangle.names (flags M y) x).card + M.card) :
    repeats P x + (hits (flags M y) x).card ≤ M.card ∧
    repeats P x + (hits (flags M y) x).card ≤ n+1-P.card := by
  let B := active P x
  let H := hits (flags M y) x
  have dis : Disjoint B H := by
    apply disjoint_left.mpr
    intro i mi hit
    obtain ⟨b,mb,e⟩ := mem_image.mp (in_hits.mp hit)
    have a := m.avail mb i
    rw [e] at a
    exact fixed.all b i (eq ▸ mem_active.mp mi) a
  have sub : Rectangle.names (flags M y) x ⊆ P ∪ (B ∪ H)ᶜ.image x := by
    intro a ma
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    by_cases ok : x i ∈ P
    · exact mem_union.mpr (.inl ok)
    refine mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_compl.mpr ?_,rfl⟩))
    exact fun e => (mem_filter.mp mi).2 (in_hits.mp
      ((mem_union.mp e).resolve_left (mt mem_active.mp ok)))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have cap : ((B ∪ H)ᶜ.image x).card ≤ (B ∪ H)ᶜ.card := card_image_le
  have le := card_le_univ (B ∪ H)
  rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis] at cap
  rw [Fintype.card_fin,card_union_of_disjoint dis] at le
  have seen : P ⊆ B.image x := by
    intro p mp
    obtain ⟨i,rfl⟩ := (mem_palette.mp (eq ▸ mp)).1
    exact mem_image.mpr ⟨i,mem_active.mpr mp,rfl⟩
  have ge : P.card ≤ B.card := (card_le_card seen).trans card_image_le
  change B.card - P.card + H.card ≤ M.card ∧ B.card - P.card + H.card ≤ _
  omega

theorem Marks.bonus (m : Marks L univ M y) (fixed : Fixed L univ)
    (eq : P = palette L x)
    (big : n < (Rectangle.names (flags M y) x).card + M.card) :
    ∃ R, R.card = repeats P x ∧ Extra L x R y ∧ Spread P R y := by
  obtain ⟨le,up⟩ := m.bounds fixed eq big
  obtain ⟨H,sub,size,freq⟩ := m.order _ le
  rw [card_univ,Fintype.card_fin,Nat.sub_self,zero_add] at freq
  let B := H.filter fun b => ∃ i, y b i = x i
  have cap : B.card ≤ (hits (flags M y) x).card := by
    have chooseCol (b) : ∃ i, b ∈ B → y b i = x i := by
      by_cases hit : b ∈ B
      · obtain ⟨i,e⟩ := (mem_filter.mp hit).2
        exact ⟨i,fun _ => e⟩
      exact ⟨0,fun m => (hit m).elim⟩
    choose f good using chooseCol
    apply card_le_card_of_injOn f
    · intro b mb
      exact in_hits.mpr (mem_image.mpr ⟨b,sub (mem_filter.mp mb).1,good b mb⟩)
    intro b mb d md e
    by_contra ne
    have a := m.avail (sub (mem_filter.mp mb).1) (f b)
    have c := m.avail (sub (mem_filter.mp md).1) (f d)
    rw [good b mb,e] at a
    rw [good d md] at c
    exact fixed.apart ne a (mem_avail.mp c).1
  have rest : repeats P x ≤ (H \ B).card := by
    rw [card_sdiff_of_subset (show B ⊆ H from filter_subset _ _)]
    omega
  obtain ⟨R,incl,cnt⟩ := exists_subset_card_eq rest
  refine ⟨R,cnt,?_,?_⟩
  · intro b mb
    obtain ⟨bh,no⟩ := mem_sdiff.mp (incl mb)
    refine ⟨m.single b (sub bh),fun i => mem_priv.mpr ⟨?_,m.avail (sub bh) i⟩⟩
    exact fun e => no (mem_filter.mpr ⟨bh,i,e⟩)
  intro b mb a
  exact (freq b (mem_sdiff.mp (incl mb)).1 a).trans up

theorem Marks.solve (hn : 2 ≤ n) (sz : Normalize.lengths L) (fixed : Fixed L univ)
    (m : Marks L univ M y) (big : n < (Rectangle.names (flags M y) x).card + M.card) :
    Extends L x := by
  rcases (palette L x).eq_empty_or_nonempty with eq|ne
  · exact small sz fixed eq (m.nofault big)
  rcases le_or_gt (palette L x).card n with le|gt
  · obtain ⟨R,cnt,ext,spr⟩ := m.bonus fixed rfl big
    exact middle hn sz fixed rfl le ne cnt ext spr
  exact large sz fixed rfl gt

#print axioms Marks.bounds
#print axioms Marks.bonus
#print axioms Marks.solve
end U3DiffPrivate.RowCore
end
