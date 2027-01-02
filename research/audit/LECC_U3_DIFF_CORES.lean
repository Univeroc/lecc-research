import LECC_U3_DIFF_RANKS

/-! Core colors and the private-row Hall condition. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x y : Word n} {L : Lists n}
    {b d : Row n} {i j : Col n} {a : ℕ} {R : Finset (Row n)}

def Fixed (L : Lists n) (N : Finset (Row n)) :=
  ∀ b ∈ N, ∀ d ∈ N, b ≠ d → ∀ i j,
    L (b,i) ∩ L (d,i) = L (b,j) ∩ L (d,j)

def base (L : Lists n) (b : Row n) :=
  (L (b,0)).filter (fun c => ∀ i, c ∈ L (b,i))

def avail (L : Lists n) (b : Row n) (i : Col n) :=
  L (b,i) \ base L b

def gap (L : Lists n) (b : Row n) := n+1 - (base L b).card

def free (L : Lists n) (x : Word n) (b : Row n) (i : Col n) := x i ∉ avail L b i

def priv (L : Lists n) (x : Word n) (b : Row n) (i : Col n) :=
  (avail L b i).erase (x i)

def palette (L : Lists n) (x : Word n) :=
  (univ.image x) ∩ (univ.biUnion (base L))

@[simp] theorem mem_base : a ∈ base L b ↔ ∀ i, a ∈ L (b,i) :=
  ⟨fun m => (mem_filter.mp m).2,fun h => mem_filter.mpr ⟨h 0,h⟩⟩

@[simp] theorem mem_avail : a ∈ avail L b i ↔ a ∈ L (b,i) ∧ a ∉ base L b :=
  mem_sdiff

@[simp] theorem mem_priv : a ∈ priv L x b i ↔ a ≠ x i ∧ a ∈ avail L b i :=
  mem_erase

@[simp] theorem mem_palette :
    a ∈ palette L x ↔ (∃ i, x i = a) ∧ ∃ b, a ∈ base L b := by
  simp only [palette,mem_inter,mem_image,mem_univ,true_and,mem_biUnion]

theorem Fixed.common (h : Fixed L univ) (bd : b ≠ d)
    (m : a ∈ L (b,i)) (w : a ∈ L (d,i)) : a ∈ base L b := by
  apply mem_base.mpr
  intro j
  exact (mem_inter.mp ((h b (mem_univ _) d (mem_univ _) bd i j) ▸
    (mem_inter.mpr ⟨m,w⟩ : a ∈ L (b,i) ∩ L (d,i)) : a ∈ L (b,j) ∩ L (d,j))).1

theorem Fixed.apart (h : Fixed L univ) (bd : b ≠ d)
    (m : a ∈ avail L b i) (w : a ∈ L (d,i)) : False :=
  (mem_avail.mp m).2 (h.common bd (mem_avail.mp m).1 w)

theorem Fixed.one (h : Fixed L univ) (x : Word n) (b d : Row n) (ne : b ≠ d)
    (i : Col n) : free L x b i ∨ free L x d i := by
  by_cases m : free L x b i
  · exact Or.inl m
  exact Or.inr (fun w => h.apart ne (not_not.mp m) (mem_avail.mp w).1)

theorem Fixed.all (h : Fixed L univ) (b : Row n) (i : Col n)
    (hit : x i ∈ palette L x) : free L x b i := by
  obtain ⟨d,md⟩ := (mem_palette.mp hit).2
  intro m
  by_cases eq : b = d
  · subst d; exact (mem_avail.mp m).2 md
  exact h.apart eq m (mem_base.mp md i)

theorem sizes (sz : Normalize.lengths L) (b : Row n) :
    (base L b).card + gap L b = n+1 := by
  have le := card_le_card (show base L b ⊆ L (b,0) from fun _ m => mem_base.mp m 0)
  rw [sz] at le
  unfold gap
  omega

theorem avail_size (sz : Normalize.lengths L) (b : Row n) (i : Col n) :
    (avail L b i).card = gap L b := by
  have sub : base L b ⊆ L (b,i) := fun _ m => mem_base.mp m i
  rw [avail,card_sdiff_of_subset sub,sz,gap]

theorem full_size (sz : Normalize.lengths L) (ok : free L x b i) :
    (priv L x b i).card = gap L b := by
  rw [priv,erase_eq_of_notMem ok,avail_size sz]

theorem short_size (sz : Normalize.lengths L) (x : Word n) (b : Row n) (i : Col n) :
    gap L b ≤ (priv L x b i).card + 1 := by
  rw [priv,card_erase_eq_ite,avail_size sz]
  split <;> omega

def Room (L : Lists n) (x : Word n) (b : Row n) (J : Finset (Col n)) :=
  ∀ H ⊆ J, H.card ≤ (H.biUnion (priv L x b)).card

theorem enough_room (sz : Normalize.lengths L) {J : Finset (Col n)}
    (cap : J.card ≤ gap L b)
    (safe : 0 < gap L b →
      (∃ i ∈ J, free L x b i) ∨ ∃ i ∈ J, ∃ j ∈ J, priv L x b i ≠ priv L x b j) :
    Room L x b J := by
  intro H sub
  rcases H.eq_empty_or_nonempty with eq|⟨v,mv⟩
  · simp [eq]
  let W := H.biUnion (priv L x b)
  have each (i) (mi : i ∈ H) : priv L x b i ⊆ W :=
    fun _ ma => mem_biUnion.mpr ⟨i,mi,ma⟩
  have pos := card_pos.mpr (show H.Nonempty from ⟨v,mv⟩)
  have small := card_le_card sub
  by_contra! no
  change W.card < H.card at no
  have rare (i) (mi : i ∈ H) : priv L x b i = W := by
    apply eq_of_subset_of_card_le (each i mi)
    have := short_size sz x b i
    omega
  have bound := card_le_card (each v mv)
  have len := short_size sz x b v
  have pair := safe (by omega)
  have hj : H = J := eq_of_subset_of_card_le sub (by omega)
  subst J
  rcases pair with ⟨i,mi,ok⟩|⟨i,mi,j,mj,ne⟩
  · have got := card_le_card (each i mi)
    rw [full_size sz ok] at got
    omega
  exact ne ((rare i mi).trans (rare j mj).symm)

theorem two_room {J : Finset (Col n)}
    (mi : i ∈ J) (mj : j ∈ J) (size : J.card ≤ 2)
    (ai : y i ∈ priv L x b i) (aj : y j ∈ priv L x b j)
    (diff : y i ≠ y j) : Room L x b J := by
  have ne : i ≠ j := fun h => diff (h ▸ rfl)
  have eq : {i,j} = J := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t mt
      rcases mem_insert.mp mt with rfl|l
      · exact mi
      rw [mem_singleton.mp l]
      exact mj
    rw [card_insert_of_notMem (by simp [ne]),card_singleton]
    exact size
  intro H sub
  have inside : H.image y ⊆ H.biUnion (priv L x b) := by
    intro a ma
    obtain ⟨r,mr,rfl⟩ := mem_image.mp ma
    refine mem_biUnion.mpr ⟨r,mr,?_⟩
    have m := sub mr
    rw [← eq] at m
    rcases mem_insert.mp m with rfl|m
    · exact ai
    rw [mem_singleton.mp m]
    exact aj
  have inj : Set.InjOn y ↑H := by
    intro r mr u mu same
    have rj : r ∈ ({i,j} : Finset _) := eq.symm ▸ sub mr
    have uj : u ∈ ({i,j} : Finset _) := eq.symm ▸ sub mu
    simp at rj uj
    rcases rj with rfl|rfl <;> rcases uj with rfl|rfl <;> first | rfl | exact (diff same).elim | exact (diff same.symm).elim
  have le := card_le_card inside
  rw [card_image_of_injOn inj] at le
  exact le

#print axioms Fixed.common
#print axioms enough_room
#print axioms two_room
end U3DiffPrivate.RowCore
end
