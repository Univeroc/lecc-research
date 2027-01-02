import LECC_U3_DIFF_FLOOD

/-!
# A single family of reference sets for all sparse row obstructions
-/
noncomputable section
namespace U3DiffPrivate

open Finset
open scoped Classical
namespace Profile
namespace Normalize

variable {n : ℕ} {L : Lists n} {N B D : Finset (Row n)} {b r : Row n}
    {i : Col n} {W H R P : Row n → Finset ℕ} {A C : Finset ℕ}
    {x : Word n} {a : ℕ}

def sets (L : Lists n) (B : Finset (Row n)) (W : Row n → Finset ℕ) (i : Col n) :=
  B.biUnion (fun b => L (b,i) \ W b)

def fee (L : Lists n) (B : Finset (Row n)) (W : Row n → Finset ℕ) (x : Word n) :=
  ∑ i, ((sets L B W i).erase (x i)).card

/-- The sole remaining row existence implication after normalization. -/
def Raw (L : Lists n) (N : Finset (Row n)) :=
  ∀ x, ¬ Frequency.Accept L x N →
    ∃ B ⊆ N, B.Nonempty ∧ ∃ W, (∀ b ∈ B, (W b).card = n) ∧ fee L B W x < B.card

def exc (L : Lists n) (B : Finset (Row n)) (W : Row n → Finset ℕ) :=
  univ.filter (fun i => 1 < (sets L B W i).card)

structure Thin (L : Lists n) (N B : Finset (Row n)) (W : Row n → Finset ℕ) : Prop where
  sub : B ⊆ N
  size : ∀ b ∈ B, (W b).card = n
  short : (exc L B W).card < B.card

def lengths (L : Lists n) := ∀ e, (L e).card = n+1

def wide (n s : ℕ) := 4*(s-1) + 2*s ≤ n+1

theorem few (small : fee L B W x < B.card) : (exc L B W).card < B.card := by
  refine lt_of_le_of_lt ?_ small
  unfold exc fee
  rw [card_eq_sum_ones,sum_filter]
  apply sum_le_sum
  intro i _
  split
  next more =>
    by_cases hit : x i ∈ sets L B W i
    · rw [card_erase_of_mem hit]
      omega
    rw [erase_eq_of_notMem hit]
    omega
  exact Nat.zero_le _

theorem Thin.limit (h : Thin L N B W) : (exc L B W).card ≤ N.card - 1 := by
  have top := card_le_card h.sub
  have le := h.short
  omega

theorem Thin.single (h : Thin L N B W) (size : lengths L)
    (mb : b ∈ B) (ok : i ∉ exc L B W) :
    L (b,i) \ W b = sets L B W i ∧ W b ⊆ L (b,i) := by
  have cap : (sets L B W i).card ≤ 1 := le_of_not_gt (fun big =>
    ok (mem_filter.mpr ⟨mem_univ _,big⟩))
  have inc : L (b,i) \ W b ⊆ sets L B W i :=
    fun _ inside => mem_biUnion.mpr ⟨b,mb,inside⟩
  have le := card_le_card inc
  have eq := card_sdiff_add_card_inter (L (b,i)) (W b)
  have sub := card_le_card (show L (b,i) ∩ W b ⊆ W b from inter_subset_right)
  have full := size (b,i)
  have low := h.size b mb
  have eql : L (b,i) ∩ W b = W b :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨eq_of_subset_of_card_le inc (by omega),
    fun z mz => (mem_inter.mp (show z ∈ L (b,i) ∩ W b by rwa [eql])).1⟩

def errors (L : Lists n) (W : Row n → Finset ℕ) (b : Row n) (a : ℕ) :=
  (univ.filter (fun i => L (b,i) \ W b ≠ {a})).card

theorem separate (L : Lists n) (W : Row n → Finset ℕ) (b : Row n)
    {a y : ℕ} (diff : a ≠ y) :
    n+1 ≤ errors L W b a + errors L W b y := by
  let A (z : ℕ) := univ.filter (fun i => L (b,i) \ W b ≠ {z})
  have sub : univ ⊆ A a ∪ A y := by
    intro i _
    by_cases eq : L (b,i) \ W b = {a}
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,
        fun same => diff (singleton_inj.mp (eq.symm.trans same))⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at le
  exact le

theorem errors_equal (same : W b = H b) : errors L W b a = errors L H b a := by
  simp [errors,same]

theorem outsider (ma : a ∈ W b) : n+1 ≤ errors L W b a := by
  have eq : univ.filter (fun i => L (b,i) \ W b ≠ {a}) = univ := by
    ext i
    refine ⟨fun _ => mem_univ _,fun _ => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro same
    have m : a ∈ L (b,i) \ W b := by rw [same]; simp
    exact (mem_sdiff.mp m).2 ma
  unfold errors
  rw [eq,card_univ,Fintype.card_fin]


def varies (L : Lists n) (N : Finset (Row n)) (b : Row n) :=
  ∃ B W D H, Thin L N B W ∧ Thin L N D H ∧ b ∈ B ∧ b ∈ D ∧ W b ≠ H b

def mode (L : Lists n) (N : Finset (Row n)) (b : Row n) (A : Finset ℕ) :=
  (univ.filter (fun i => L (b,i) ≠ A)).card ≤ 2*(N.card-1)

theorem mode_unique (space : wide n N.card) (mb : b ∈ N)
    (h : mode L N b A) (g : mode L N b C) : A = C := by
  by_contra diff
  let bad (Z : Finset ℕ) := univ.filter (fun i => L (b,i) ≠ Z)
  have sub : univ ⊆ bad A ∪ bad C := by
    intro i _
    by_cases eq : L (b,i) = A
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,fun same =>
        diff (eq.symm.trans same)⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,eq⟩))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at le
  have ne := card_pos.mpr ⟨_,mb⟩
  change (bad A).card ≤ _ at h
  change (bad C).card ≤ _ at g
  unfold wide at space
  omega

theorem pair_of_changes (size : lengths L)
    (h : Thin L N B W) (g : Thin L N D H) (mb : b ∈ B) (md : b ∈ D)
    (diff : W b ≠ H b) :
    ∃ a ∉ W b, mode L N b (insert a (W b)) ∧
      ∀ r ∈ B, errors L W r a ≤ 2*(N.card-1) := by
  have outside : ¬ H b ⊆ W b := fun inc => diff
    (eq_of_subset_of_card_le inc ((h.size b mb).trans (g.size b md).symm).le).symm
  obtain ⟨a,ma⟩ := sdiff_nonempty.mpr outside
  obtain ⟨hit,out⟩ := mem_sdiff.mp ma
  let bad := exc L B W ∪ exc L D H
  have small : bad.card ≤ 2*(N.card-1) := by
    have bound := card_union_le (exc L B W) (exc L D H)
    have l := h.limit
    have r := g.limit
    unfold bad
    omega
  have ok (i) (mi : i ∉ bad) :
      L (b,i) = insert a (W b) ∧ ∀ r ∈ B, L (r,i) \ W r = {a} := by
    have left : i ∉ exc L B W := fun yes => mi (mem_union.mpr (.inl yes))
    have right : i ∉ exc L D H := fun yes => mi (mem_union.mpr (.inr yes))
    have xs := h.single size mb left
    have ys := g.single size md right
    have sub : insert a (W b) ⊆ L (b,i) := insert_subset (ys.2 hit) xs.2
    have eq : L (b,i) = insert a (W b) := by
      symm
      apply eq_of_subset_of_card_le sub
      rw [size,card_insert_of_notMem out,h.size b mb]
    refine ⟨eq,?_⟩
    intro r mr
    rw [(h.single size mr left).1,← xs.1,eq]
    ext z
    simp
    grind
  refine ⟨a,out,?_,?_⟩
  · apply le_trans _ small
    apply card_le_card
    intro i mi
    by_contra clean
    exact (mem_filter.mp mi).2 (ok i clean).1
  intro r mr
  apply le_trans _ small
  apply card_le_card
  intro i mi
  by_contra clean
  exact (mem_filter.mp mi).2 ((ok i clean).2 r mr)

theorem variable_row (size : lengths L) (space : wide n N.card) (h : varies L N b) :
    ∃ A : Finset ℕ, A.card = n+1 ∧ ∀ B W, Thin L N B W → b ∈ B →
      ∃ a ∈ A, A.erase a = W b ∧ ∀ r ∈ B, errors L W r a ≤ 2*(N.card-1) := by
  obtain ⟨B,W,D,H,l,r,mb,md,diff⟩ := h
  obtain ⟨a,out,first,_⟩ := pair_of_changes size l r mb md diff
  refine ⟨insert a (W b),by rw [card_insert_of_notMem out,l.size b mb],?_⟩
  intro J F t mj
  have alt : ∃ y ∉ F b, mode L N b (insert y (F b)) ∧
      ∀ v ∈ J, errors L F v y ≤ 2*(N.card-1) := by
    by_cases eq : F b = W b
    · exact pair_of_changes size t r mj md (fun same => diff (eq.symm.trans same))
    exact pair_of_changes size t l mj mb eq
  obtain ⟨y,missing,other,limit⟩ := alt
  rw [mode_unique space (l.sub mb) first other]
  exact ⟨y,mem_insert_self _ _,erase_insert missing,limit⟩

#print axioms variable_row


def References (L : Lists n) (N : Finset (Row n)) (R : Row n → Finset ℕ) :=
  ∀ b, (R b).card = n ∧
    ∀ B W, Thin L N B W → b ∈ B → ¬ varies L N b → R b = W b

theorem references (L : Lists n) (N : Finset (Row n)) : ∃ R, References L N R := by
  have pick (b : Row n) : ∃ A : Finset ℕ, A.card = n ∧
      ∀ B W, Thin L N B W → b ∈ B → ¬ varies L N b → A = W b := by
    by_cases ex : ∃ B W, Thin L N B W ∧ b ∈ B
    · obtain ⟨B,W,h,mb⟩ := ex
      exact ⟨W b,h.size b mb,fun D H g md no => by
        by_contra diff
        exact no ⟨B,W,D,H,h,g,mb,md,diff⟩⟩
    exact ⟨range n,card_range _,fun B W h mb _ => (ex ⟨B,W,h,mb⟩).elim⟩
  choose R ok using pick
  exact ⟨R,ok⟩

def joined (L : Lists n) (N B : Finset (Row n)) :=
  ∃ W, Thin L N B W ∧ ∀ b ∈ B, ¬ varies L N b

theorem smooth (size : lengths L) (ref : References L N R)
    (edge : joined L N B) (mb : b ∈ B) (mr : r ∈ B) (a : ℕ) :
    errors L R b a ≤ errors L R r a + B.card := by
  obtain ⟨W,h,fixed⟩ := edge
  rw [errors_equal ((ref b).2 _ _ h mb (fixed b mb)),
    errors_equal ((ref r).2 _ _ h mr (fixed r mr))]
  let F (c) := univ.filter (fun i => L (c,i) \ W c ≠ {a})
  have sub : F b ⊆ F r ∪ exc L B W := by
    intro i mi
    by_cases hit : i ∈ exc L B W
    · exact mem_union.mpr (.inr hit)
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,?_⟩))
    intro same
    exact (mem_filter.mp mi).2 (((h.single size mb hit).1.trans
      (h.single size mr hit).1.symm).trans same)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left h.short.le _))

theorem fixed_names (size : lengths L) (space : wide n N.card)
    (ref : References L N R) :
    ∃ v : Row n → ℕ, (∀ b ∈ N, v b ∉ R b) ∧
      (∀ b ∈ N, ∀ a, errors L R b a ≤ 2*(N.card-1) → v b = a) ∧
      ∀ B, joined L N B → ∀ b ∈ B, ∀ r ∈ B, v b = v r := by
  have signal : Flood.Signal N (joined L N) R (errors L R) (2*(N.card-1)) (n+1) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · unfold wide at space
      omega
    · rintro B ⟨_,h,_⟩
      exact h.sub
    · exact fun a _ edge _ mb _ mr => smooth size ref edge mb mr a
    · exact fun b _ _ _ diff => separate L R b diff
    exact fun _ _ _ m => outsider m
  exact signal.assign

#print axioms fixed_names


/-- A candidate receives a name that works for every one of its rows. -/
def Compatible (L : Lists n) (N : Finset (Row n)) (P : Row n → Finset ℕ) :=
  (∀ b, (P b).card = n+1) ∧
    ∀ B W, Thin L N B W → ∃ a, common P B a ∧ ∀ b ∈ B, (P b).erase a = W b

theorem normalize (size : lengths L) (space : wide n N.card) :
    ∃ P, Compatible L N P := by
  obtain ⟨R,ref⟩ := references L N
  obtain ⟨v,clean,major,joinedEq⟩ := fixed_names size space ref
  have pick (b : Row n) :
      ∃ A : Finset ℕ, A.card = n+1 ∧ ∀ B W, Thin L N B W → b ∈ B →
        ∃ a ∈ A, A.erase a = W b ∧ (¬ varies L N b → a = v b) ∧
          (varies L N b → ∀ r ∈ B, errors L W r a ≤ 2*(N.card-1)) := by
    by_cases var : varies L N b
    · obtain ⟨A,num,solve⟩ := variable_row size space var
      refine ⟨A,num,?_⟩
      intro B W thin mb
      obtain ⟨a,ma,eq,lim⟩ := solve B W thin mb
      exact ⟨a,ma,eq,fun no => (no var).elim,fun _ => lim⟩
    by_cases inside : b ∈ N
    · have no := clean b inside
      refine ⟨insert (v b) (R b),by rw [card_insert_of_notMem no,(ref b).1],?_⟩
      intro B W thin mb
      exact ⟨v b,mem_insert_self _ _,(erase_insert no).trans ((ref b).2 B W thin mb var),
        fun _ => rfl,fun bad => (var bad).elim⟩
    exact ⟨range (n+1),card_range _,fun _ _ thin mb => (inside (thin.sub mb)).elim⟩
  choose P num row using pick
  refine ⟨P,num,?_⟩
  intro B W h
  have ne : B.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.short)
  obtain ⟨b,mb⟩ := ne
  by_cases var : ∃ t ∈ B, varies L N t
  · obtain ⟨t,mt,yes⟩ := var
    obtain ⟨a,_,_,_,close⟩ := row t B W h mt
    have each (r) (mr : r ∈ B) : a ∈ P r ∧ (P r).erase a = W r := by
      obtain ⟨y,my,eq,fixed,spread⟩ := row r B W h mr
      have same : y = a := by
        have near := close yes r mr
        by_cases changed : varies L N r
        · by_contra diff
          have le := separate L W r diff
          have other := spread changed r mr
          have pos := card_pos.mpr ⟨t,h.sub mt⟩
          unfold wide at space
          omega
        rw [fixed changed]
        apply major r (h.sub mr) a
        rw [errors_equal ((ref r).2 _ _ h mr changed)]
        exact near
      rw [← same]
      exact ⟨my,eq⟩
    exact ⟨a,fun r mr => (each r mr).1,fun r mr => (each r mr).2⟩
  push Not at var
  have allFixed : joined L N B := ⟨W,h,var⟩
  have each (r) (mr : r ∈ B) : v b ∈ P r ∧ (P r).erase (v b) = W r := by
    obtain ⟨y,my,eq,fixed,_⟩ := row r B W h mr
    have same := (fixed (var r mr)).trans (joinedEq B allFixed r mr b mb)
    rw [← same]
    exact ⟨my,eq⟩
  exact ⟨v b,fun r mr => (each r mr).1,fun r mr => (each r mr).2⟩

theorem Compatible.cert (ok : Compatible L N P) (raw : Raw L N) :
    Witnesses L P N := by
  intro x bad
  obtain ⟨B,incl,ne,W,sz,small⟩ := raw x bad
  obtain ⟨a,com,eq⟩ := ok.2 B W ⟨incl,sz,few small⟩
  have same (i) : choices L P B a i = sets L B W i := by
    unfold choices sets
    apply biUnion_congr rfl
    intro b mb
    rw [eq b mb]
  refine ⟨B,incl,ne,a,com,?_⟩
  unfold cost
  simp_rw [same]
  exact small

theorem Compatible.balanced (ok : Compatible L N P) (size : lengths L) : Tags.Balance L P :=
  Tags.balance (fun b i => (size (b,i)).trans (ok.1 b).symm)

theorem localRule (size : lengths L) (space : wide n N.card) (raw : Raw L N) :
    ∃ E m, Local L N E m := by
  obtain ⟨P,h⟩ := normalize size space
  exact Tags.localRule (h.balanced size) (h.cert raw)

theorem leaf (size : lengths L) (space : wide n N.card) (raw : Raw L N) :
    Blocks L N := by
  obtain ⟨P,h⟩ := normalize size space
  exact Tags.leaf (h.balanced size) (h.cert raw)

#print axioms normalize
#print axioms Compatible.cert
#print axioms localRule
#print axioms leaf

end Normalize
end Profile
end U3DiffPrivate
end
