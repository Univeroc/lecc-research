import LECC_U3_DIFF_SMALL

/-! Mark selection before seeing the actual veto word. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L D : Lists n}
    {b : Row n} {i : Col n} {M N H : Finset (Row n)} {y : Row n → Word n}
    {E : Col n → Finset ℕ}

def Peaks (y : Row n → Word n) (b : Row n) (t : ℕ) :=
  ∀ a, (univ.filter (fun i => y b i = a)).card ≤ t

def Sequential (N M : Finset (Row n)) (y : Row n → Word n) :=
  ∀ t ≤ M.card, ∃ H ⊆ M, H.card = t ∧ ∀ b ∈ H, Peaks y b (n - N.card + t)

theorem peaks (y : Row n → Word n) (b : Row n)
    (enough : N.card < (univ.image (y b)).card + M.card) :
    Peaks y b (n - N.card + (M.card+1)) := by
  intro a
  let J := univ.filter (fun i => y b i = a)
  have sub : univ.image (y b) ⊆ insert a (Jᶜ.image (y b)) := by
    intro u mu
    obtain ⟨i,_,rfl⟩ := mem_image.mp mu
    by_cases eq : y b i = a
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_compl.mpr (by simp [J,eq]),rfl⟩))
  have le := (card_le_card sub).trans (card_insert_le _ _)
  have up : (Jᶜ.image (y b)).card ≤ Jᶜ.card := card_image_le
  have cap := card_le_univ J
  rw [Fintype.card_fin] at cap
  rw [card_compl,Fintype.card_fin] at up
  change J.card ≤ _
  omega

theorem Sequential.add (seq : Sequential N M y) (out : b ∉ M)
    (enough : N.card < (univ.image (y b)).card + M.card) :
    Sequential N (insert b M) y := by
  intro t le
  rw [card_insert_of_notMem out] at le
  by_cases low : t ≤ M.card
  · obtain ⟨H,sub,e,h⟩ := seq t low
    exact ⟨H,sub.trans (subset_insert _ _),e,h⟩
  have eq : t = M.card+1 := by omega
  subst t
  refine ⟨_,Subset.rfl,card_insert_of_notMem out,?_⟩
  intro d md
  rcases mem_insert.mp md with rfl|m
  · exact peaks y d enough
  obtain ⟨H,sub,e,h⟩ := seq M.card le_rfl
  have hm := eq_of_subset_of_card_le sub e.ge
  subst H
  intro a
  exact (h d m a).trans (by omega)

def flags (M : Finset (Row n)) (y : Row n → Word n) (i : Col n) :=
  M.image (fun b => y b i)

structure Marks (L : Lists n) (N M : Finset (Row n)) (y : Row n → Word n) : Prop where
  sub : M ⊆ N
  single : ∀ b ∈ M, gap L b = 1
  list : ∀ b ∈ N, gap L b = 1 → ∀ i, avail L b i = {y b i}
  order : Sequential N M y
  stop : ∀ b ∈ N, gap L b = 1 → b ∉ M → (univ.image (y b)).card + M.card ≤ N.card

theorem select_marks (sz : Normalize.lengths L) (N : Finset (Row n)) :
    ∃ M y, Marks L N M y := by
  have get (b : Row n) (i : Col n) : ∃ a, gap L b = 1 → avail L b i = {a} := by
    by_cases eq : gap L b = 1
    · obtain ⟨a,ea⟩ := card_eq_one.mp ((avail_size sz b i).trans eq)
      exact ⟨a,fun _ => ea⟩
    exact ⟨0,fun h => (eq h).elim⟩
  choose y hy using get
  let W := N.powerset.filter fun M => (∀ b ∈ M, gap L b = 1) ∧ Sequential N M y
  have non : W.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,?_⟩⟩
    intro t le
    simp at le
    exact ⟨∅,Subset.rfl,by simp [le],by simp⟩
  obtain ⟨M,m,best⟩ := exists_max_image W card non
  obtain ⟨sub,one,ord⟩ := mem_filter.mp m
  have incl := mem_powerset.mp sub
  refine ⟨M,y,incl,one,fun b _ eq i => hy b i eq,ord,?_⟩
  intro b mb eq out
  by_contra! big
  have new : insert b M ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset mb incl),?_,ord.add out big⟩
    intro d md
    rcases mem_insert.mp md with rfl|l
    · exact eq
    exact one _ l
  have := best _ new
  rw [card_insert_of_notMem out] at this
  omega

theorem Marks.nofault (m : Marks L univ M y)
    (big : n < (Rectangle.names (flags M y) x).card + M.card) : NoFault L x := by
  intro b one
  by_contra! bad
  have eq : x = y b := by
    funext i
    have hit : x i ∈ avail L b i := not_not.mp (bad i)
    rw [m.list b (mem_univ _) one] at hit
    exact mem_singleton.mp hit
  by_cases mb : b ∈ M
  · have empty : Rectangle.names (flags M y) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ma
      obtain ⟨i,mi,_⟩ := mem_image.mp ma
      exact (mem_filter.mp mi).2 (mem_image.mpr ⟨b,mb,congrFun eq.symm i⟩)
    rw [empty,card_empty] at big
    have := card_le_univ M
    rw [Fintype.card_fin] at this
    omega
  have le := m.stop b (mem_univ _) one mb
  rw [card_univ,Fintype.card_fin,← eq] at le
  have sub : Rectangle.names (flags M y) x ⊆ univ.image x :=
    image_mono x (subset_univ _)
  have := card_le_card sub
  omega

#print axioms select_marks
#print axioms Marks.nofault
end U3DiffPrivate.RowCore
end
