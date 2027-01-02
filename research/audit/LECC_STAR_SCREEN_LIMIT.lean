import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped Classical BigOperators

/- Local interfaces in LECC_STAR_SCREEN_LIMIT.md and LECC_STAR_SCREEN_CUTS.md,
   not a formalization
   of the entire graph construction.  Old colours live in Fin (n+1).
   Colour 0 is the paper's excluded root colour k.  Old colours are
   sent to some c. The additional colour z is none. -/
namespace LECC.StarScreenLimit

section Panels
variable {n : ℕ}
abbrev Hue (n : ℕ) := Fin (n+1)
abbrev Port (n : ℕ) := Fin n

/-- Properness inside a complete bipartite panel. -/
def Latin {I J C : Type} (f : I → J → C) : Prop :=
  (∀ i, Function.Injective (f i)) ∧ (∀ j, Function.Injective (fun i => f i j))

/-- Each external colour is left unused on its own row of the first panel. -/
theorem firstPanel (a : Hue n → Hue n) (ha : Function.Injective a) :
    ∃ f : Hue n → Port n → Hue n, Latin f ∧ ∀ i j, f i j ≠ a i := by
  refine ⟨fun i j => a i + j.succ,⟨?_,?_⟩,?_⟩
  · intro i j j' h
    exact (Fin.succ_injective _) (add_left_cancel h)
  · intro j i i' h
    exact ha (add_right_cancel h)
  · intro i j h
    have h' : a i + j.succ = a i + 0 := h.trans (add_zero _).symm
    exact j.succ_ne_zero (add_left_cancel h')

/-- With a common missing colour, a uniform panel permits arbitrary orders. -/
theorem regularPanel (a b : Port n → Hue n) (c : Hue n)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hca : ∀ i, a i ≠ c) (hcb : ∀ j, b j ≠ c) :
    ∃ f : Port n → Port n → Hue n, Latin f ∧
      ∀ i j, f i j ≠ a i ∧ f i j ≠ b j := by
  refine ⟨fun i j => a i - c + b j,⟨?_,?_⟩,?_⟩
  · intro i j j' h
    exact hb (add_left_cancel h)
  · intro j i i' h
    have hs : a i - c = a i' - c := add_right_cancel h
    exact ha (by simpa using congrArg (fun x => x + c) hs)
  · intro i j
    constructor
    · intro h
      have eq : a i - c + b j = a i - c + c := h.trans (sub_add_cancel _ _).symm
      exact hcb j (add_left_cancel eq)
    · intro h
      have eq : a i - c + b j = 0 + b j := h.trans (zero_add _).symm
      exact hca i (sub_eq_zero.mp (add_right_cancel eq))

/-- Replace a possible 0 on the boundary by the missing old colour
    in the row labels. The actual boundary colours are never changed. -/
theorem virtualLabels (a : Port n → Hue n) (ha : Function.Injective a) :
    ∃ l : Port n → Hue n, Function.Injective l ∧
      (∀ i, l i ≠ 0) ∧ (∀ i, a i ≠ 0 → l i = a i) := by
  have hlt : (univ.image a).card < (univ : Finset (Hue n)).card := by
    rw [card_image_of_injective _ ha,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self n
  have ex : ∃ c, c ∉ univ.image a := by
    by_contra he
    push_neg at he
    exact (not_le.mpr hlt) (card_le_card (fun x _ => he x))
  obtain ⟨c,hc⟩ := ex
  let l := fun i => if a i = 0 then c else a i
  have miss (i) : a i ≠ c := fun he => hc (mem_image.mpr ⟨i,mem_univ _,he⟩)
  refine ⟨l,?_,?_,?_⟩
  · intro i j h
    dsimp [l] at h
    split_ifs at h with hi hj hj
    · exact ha (hi.trans hj.symm)
    · exact (miss _ h.symm).elim
    · exact (miss _ h).elim
    · exact ha h
  · intro i
    dsimp [l]
    split
    · rename_i hi
      intro e
      exact miss i (hi.trans e.symm)
    · assumption
  · intro i hi
    exact if_neg hi

def inside (c : Hue n) : Option (Hue n) := if c = 0 then none else some c

theorem inside_injective : Function.Injective (inside (n := n)) := by
  intro x y h
  unfold inside at h
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact hx.trans hy.symm
    · simp [hx,hy] at h
  · by_cases hy : y = 0
    · simp [hx,hy] at h
    · simpa [hx,hy] using h

/-- Main change-of-list interface.  The two injections need not have
    the same image.  The interior avoids old colour 0. -/
theorem changedPanel (a b : Port n → Hue n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ f : Port n → Port n → Option (Hue n), Latin f ∧
      ∀ i j, f i j ≠ some 0 ∧ f i j ≠ some (a i) ∧ f i j ≠ some (b j) := by
  obtain ⟨l,hl,hl0,hla⟩ := virtualLabels a ha
  obtain ⟨r,hr,hr0,hrb⟩ := virtualLabels b hb
  obtain ⟨g,⟨hg1,hg2⟩,hg⟩ := regularPanel l r 0 hl hr hl0 hr0
  refine ⟨fun i j => inside (g i j),
    ⟨fun i => inside_injective.comp (hg1 i),fun j => inside_injective.comp (hg2 j)⟩,?_⟩
  intro i j
  change inside (g i j) ≠ some 0 ∧ inside (g i j) ≠ some (a i) ∧
    inside (g i j) ≠ some (b j)
  by_cases hz : g i j = 0
  · simp [inside,hz]
  · rw [inside,if_neg hz]
    refine ⟨fun he => hz (Option.some.inj he),?_,?_⟩
    · intro he
      have heq := Option.some.inj he
      exact (hg i j).1 (heq.trans (hla i (heq ▸ hz)).symm)
    · intro he
      have heq := Option.some.inj he
      exact (hg i j).2 (heq.trans (hrb j (heq ▸ hz)).symm)

end Panels

section Parity
variable {V C I : Type} [Fintype V] [Fintype C]

/-- For each colour, v is recorded here precisely if it is missing at v
    on the internal edges.  Each colour class is given by disjoint pairs. -/
noncomputable def gaps (miss : V → C → Prop) (c : C) : Finset V :=
  univ.filter (fun v => miss v c)

theorem oddDeficit (miss : V → C → Prop)
    (odd : Fintype.card V % 2 = 1)
    (pairs : ∀ c, ∃ m : ℕ, m + m + (gaps miss c).card = Fintype.card V)
    (tight : ∑ v : V, (univ.filter (fun c => miss v c)).card = Fintype.card C) :
    ∀ c, ∃! v, miss v c := by
  have min (c) : 1 ≤ (gaps miss c).card := by
    obtain ⟨m,hm⟩ := pairs c
    omega
  have total : ∑ c : C, (gaps miss c).card = Fintype.card C := by
    calc
      _ = ∑ c : C, ∑ v : V, if miss v c then (1:ℕ) else 0 := by
            apply sum_congr rfl
            intro c _
            exact card_filter _ _
      _ = ∑ v : V, ∑ c : C, if miss v c then (1:ℕ) else 0 := sum_comm
      _ = ∑ v : V, (univ.filter (fun c => miss v c)).card := by
            apply sum_congr rfl
            intro v _
            exact (card_filter _ _).symm
      _ = _ := tight
  intro c
  have he : (gaps miss c).card = 1 := by
    by_contra h
    have lt : (∑ _ : C, (1:ℕ)) < ∑ a : C, (gaps miss a).card := by
      apply sum_lt_sum (fun i _ => min i)
      exact ⟨c,mem_univ _,lt_of_le_of_ne (min c) (Ne.symm h)⟩
    rw [total,← card_eq_sum_ones,card_univ] at lt
    exact (Nat.lt_irrefl _ lt)
  obtain ⟨v,hv⟩ := card_eq_one.mp he
  have vh : v ∈ gaps miss c := by rw [hv]; exact mem_singleton_self _
  refine ⟨v,(mem_filter.mp vh).2,?_⟩
  intro w hw
  have wh : w ∈ gaps miss c := mem_filter.mpr ⟨mem_univ _,hw⟩
  rw [hv] at wh
  exact mem_singleton.mp wh

/-- Consequence at the root. Its chosen colours must be distinct, and
    none of them is the colour known to be missing at another vertex. -/
theorem remotePort {V C I : Type}
    (miss : V → C → Prop) (unique : ∀ c, ∃! v, miss v c)
    (a : I → V) (ha : Function.Injective a)
    (m : I → C) (hm : ∀ i, miss (a i) (m i))
    (w : V) (b : C) (hw : miss w b) (hne : ∀ i, a i ≠ w) :
    Function.Injective m ∧ ∀ i, m i ≠ b := by
  constructor
  · intro i j he
    exact ha ((unique (m j)).unique (he ▸ hm i) (hm j))
  · intro i he
    exact hne i ((unique b).unique (he ▸ hm i) hw)

end Parity

section Projection
variable {n : ℕ} {I B W : Type}

/-- The panel's two ordered boundary lists are kept pointwise. -/
def fitted (u v : Port n → Hue n) (f : Port n → Port n → Option (Hue n)) : Prop :=
  Latin f ∧ ∀ i j, f i j ≠ some 0 ∧ f i j ≠ some (u i) ∧ f i j ≠ some (v j)

/-- At a branch where the outgoing colours exhaust all nonzero old
    colours there is no remaining choice in the short list. -/
def joins (u : I → Port n → Hue n) : Prop :=
  ∃ m : I → Hue n, Function.Injective m ∧
    ∀ i, m i ≠ 0 ∧ ∀ j, u i j ≠ m i

/-- The remote record w determines the right sides when the skeleton
    is recoloured. Each front record is kept in full or replaced.
    This statement does not assume that every old completion had
    distinct colours on the right sides of its changed panels. -/
theorem projection
    (ok : I → B → Prop) (left : I → B → Port n → Hue n)
    (right : W → I → Port n → Hue n)
    (leftInj : ∀ i b, ok i b → Function.Injective (left i b))
    (fresh : ∀ i, ∃ b, ok i b ∧ ∀ j, left i b j = j.succ)
    (w : W) (rightInj : ∀ i, Function.Injective (right w i))
    (x : I → B) (hx : ∀ i, ok i (x i))
    (read : I → Prop) (omitted : ∃ i, ¬ read i) :
    ∃ y : I → B, (∀ i, ok i (y i)) ∧ (∀ i, read i → y i = x i) ∧
      (∀ i, ¬ read i → ∀ j, left i (y i) j = j.succ) ∧
      (∃ panels : I → Port n → Port n → Option (Hue n), ∀ i, fitted (left i (y i)) (right w i) (panels i)) ∧
      ¬ joins (fun i => left i (y i)) := by
  choose alt ha hb using fresh
  let y := fun i => if read i then x i else alt i
  have hy (i) : ok i (y i) := by
    dsimp only [y]
    split
    · exact hx i
    · exact ha i
  have unseen (i) (h : ¬read i) (j) : left i (y i) j = j.succ := by
    simpa only [y,if_neg h] using hb i j
  refine ⟨y,hy,fun i h => if_pos h,unseen,?_,?_⟩
  · have existsPanel (i : I) : ∃ p, fitted (left i (y i)) (right w i) p :=
      changedPanel _ _ (leftInj _ _ (hy i)) (rightInj i)
    choose panels hp using existsPanel
    exact ⟨panels,hp⟩
  · rintro ⟨m,_,hm⟩
    obtain ⟨i,hi⟩ := omitted
    obtain ⟨hne,hgap⟩ := hm i
    have covers (a : Hue n) (ha : a ≠ 0) : ∃ j : Port n, j.succ = a := by
      have hpos : a.val ≠ 0 := by
        intro h
        exact ha (Fin.ext h)
      refine ⟨⟨a.val - 1,?_⟩,?_⟩
      · have := a.isLt
        omega
      · apply Fin.ext
        simp only [Fin.val_succ]
        omega
    obtain ⟨j,hj⟩ := covers _ hne
    exact hgap j ((unseen i hi j).trans hj)

end Projection

section Compression
variable {n : ℕ} {C : Type}

/-- Each boundary has n distinct actual colours. A colour outside the
    internal palette can be given an unused label; no port is recoloured. -/
theorem completeLabels (pal : Hue n → C) (hp : Function.Injective pal)
    (a : Port n → C) (ha : Function.Injective a) (c : Hue n)
    (hc : ∀ i, a i ≠ pal c) :
    ∃ l : Port n → Hue n, Function.Injective l ∧
      (∀ i, l i ≠ c) ∧ ∀ i x, a i = pal x → l i = x := by
  let B := (univ : Finset (Hue n)).erase c
  let T (i : Port n) := B.filter (fun x => ∀ y, a i = pal y → x = y)
  have hb : B.card = n := by
    rw [show B = univ.erase c by rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have hall (S : Finset (Port n)) : S.card ≤ (S.biUnion T).card := by
    by_cases hs : ∀ i ∈ S, ∃ y, a i = pal y
    · have htot (i : Port n) : ∃ y, i ∈ S → a i = pal y := by
        by_cases h : i ∈ S
        · obtain ⟨y,hy⟩ := hs i h
          exact ⟨y,fun _ => hy⟩
        · exact ⟨c,fun hi => (h hi).elim⟩
      choose g hg using htot
      apply card_le_card_of_injOn g
      · intro i hi
        have hne : g i ≠ c := fun h => hc i ((hg i hi).trans (congrArg pal h))
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
          ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,fun _ hy => hp ((hg i hi).symm.trans hy)⟩⟩
      · intro i hi j hj hij
        exact ha ((hg i hi).trans ((congrArg pal hij).trans (hg j hj).symm))
    · push_neg at hs
      obtain ⟨i,hi,hout⟩ := hs
      have sub : B ⊆ S.biUnion T := by
        intro x hx
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,fun y he => (hout y he).elim⟩⟩
      have le : S.card ≤ B.card := by
        rw [hb]
        simpa only [Port, Fintype.card_fin] using card_le_univ S
      exact le.trans (card_le_card sub)
  obtain ⟨l,hl,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨l,hl,fun i => (mem_erase.mp (mem_filter.mp (ht i)).1).1,
    fun i => (mem_filter.mp (ht i)).2⟩

/-- Some symbol occurs in every row and every column of an n by n
    Latin array on n+1 symbols. -/
theorem fullSymbol (f : Port n → Port n → Hue n) (hf : Latin f) :
    ∃ c, (∀ i, ∃ j, f i j = c) ∧ ∀ j, ∃ i, f i j = c := by
  have row (i : Port n) : ∃ x, ∀ c, c ≠ x → ∃ j, f i j = c := by
    let S := univ.image (f i)
    have size : S.card = n := by
      rw [show S = univ.image (f i) by rfl,card_image_of_injective _ (hf.1 i),
        card_univ,Fintype.card_fin]
    have miss : ∃ x : Hue n, x ∉ S := by
      by_contra h
      push_neg at h
      have le := card_le_card (show univ ⊆ S from fun x _ => h x)
      rw [card_univ,Fintype.card_fin,size] at le
      omega
    obtain ⟨x,hx⟩ := miss
    have eq : S = univ.erase x := by
      apply eq_of_subset_of_card_le
      · intro y hy
        exact mem_erase.mpr ⟨fun he => hx (he ▸ hy),mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,size]
        omega
    refine ⟨x,?_⟩
    intro c hc
    have h : c ∈ S := by rw [eq]; exact mem_erase.mpr ⟨hc,mem_univ _⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact ⟨j,hj⟩
  choose m hm using row
  have ex : ∃ c, c ∉ univ.image m := by
    by_contra h
    push_neg at h
    have le := (card_le_card (show univ ⊆ univ.image m from fun x _ => h x)).trans
      card_image_le
    rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at le
    omega
  obtain ⟨c,hc⟩ := ex
  have each (i : Port n) : ∃ j, f i j = c :=
    hm i c (fun he => hc (mem_image.mpr ⟨i,mem_univ _,he.symm⟩))
  choose col hcol using each
  have inj : Function.Injective col := by
    intro i j hij
    apply hf.2 (col j)
    change f i (col j) = f j (col j)
    rw [← hij,hcol i,hij,hcol j]
  refine ⟨c,fun i => ⟨col i,hcol i⟩,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  exact ⟨i,hcol i⟩

/-- With distinct ports on each side, a common-palette complete
    bipartite interior has precisely the extension test of one edge. -/
theorem panel_iff (pal : Hue n → C) (hp : Function.Injective pal)
    (a b : Port n → C) (ha : Function.Injective a) (hb : Function.Injective b) :
    (∃ f : Port n → Port n → Hue n, Latin f ∧
       ∀ i j, pal (f i j) ≠ a i ∧ pal (f i j) ≠ b j) ↔
    ∃ c : Hue n, (∀ i, a i ≠ pal c) ∧ (∀ j, b j ≠ pal c) := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,hl,hr⟩ := fullSymbol f hf
    refine ⟨c,?_,?_⟩
    · intro i he
      obtain ⟨j,hj⟩ := hl i
      exact (h i j).1 ((congrArg pal hj).trans he.symm)
    · intro j he
      obtain ⟨i,hi⟩ := hr j
      exact (h i j).2 ((congrArg pal hi).trans he.symm)
  · rintro ⟨c,hca,hcb⟩
    obtain ⟨l,hl,hcl,hla⟩ := completeLabels pal hp a ha c hca
    obtain ⟨r,hr,hcr,hrb⟩ := completeLabels pal hp b hb c hcb
    obtain ⟨f,hf,h⟩ := regularPanel l r c hl hr hcl hcr
    refine ⟨f,hf,?_⟩
    intro i j
    exact ⟨fun e => (h i j).1 (hla i _ e.symm).symm,
           fun e => (h i j).2 (hrb j _ e.symm).symm⟩

end Compression

#print axioms firstPanel
#print axioms regularPanel
#print axioms changedPanel
#print axioms oddDeficit
#print axioms remotePort
#print axioms projection
#print axioms panel_iff

end LECC.StarScreenLimit
