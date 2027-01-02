import LECC_U3_DIFF_DUAL

/-!
# Required marks for every family of equal-length tables
The proof counts minimal closed sets in a matching. No determinant is needed.
-/
noncomputable section
namespace U3DiffPrivate

open Finset
open scoped Classical
namespace Profile
namespace Tags

variable {n p : ℕ} {L : Lists n} {P : Row n → Finset ℕ}
    {N B D : Finset (Row n)} {i j : Col n} {a z : ℕ}

abbrev Tag (n : ℕ) := ℕ ⊕ (Col n × ℕ)

def pair (i : Col n) (z : ℕ) : Tag n := .inr (i,z)

def col : Tag n → Col n := Sum.elim (fun _ => 0) Prod.fst

def newNames (L : Lists n) (P : Row n → Finset ℕ) (b : Row n) (i : Col n) :=
  L (b,i) \ P b

def missing (L : Lists n) (P : Row n → Finset ℕ) (b : Row n) (i : Col n) :=
  P b \ L (b,i)

def bag (p : ℕ) (C : Finset (Col n)) (Y : Col n → Finset ℕ) : Finset (Tag n) :=
  (range p).disjSum (C.biUnion (fun j => (Y j).image (Prod.mk j)))

def offer (L : Lists n) (P : Row n → Finset ℕ) (p : ℕ) (C : Finset (Col n)) (b : Row n) :=
  bag p C (newNames L P b)

abbrev all (L : Lists n) (P : Row n → Finset ℕ) (p : ℕ) :=
  offer L P p univ

abbrev need (L : Lists n) (P : Row n → Finset ℕ) (p : ℕ) (i : Col n) :=
  offer L P p {i}

variable {C : Finset (Col n)} {Y : Col n → Finset ℕ} {b : Row n}

@[simp] theorem pair_mem_bag : pair j z ∈ bag p C Y ↔ j ∈ C ∧ z ∈ Y j := by
  simp [bag,pair]

@[simp] theorem virt_mem_bag : Sum.inl z ∈ bag p C Y ↔ z < p := by
  simp [bag]

theorem groups (ne : B.Nonempty) :
    B.biUnion (offer L P p C) = bag p C (extra L P B) := by
  ext t
  rcases t with v|⟨j,z⟩
  · simp [offer]
    exact fun _ => ne
  change pair j z ∈ _ ↔ pair j z ∈ _
  simp [offer,extra,newNames]
  grind

theorem size_bag (p : ℕ) (C : Finset (Col n)) (Y : Col n → Finset ℕ) :
    (bag p C Y).card = p + ∑ j ∈ C, (Y j).card := by
  unfold bag
  rw [card_disjSum,card_range,card_biUnion]
  · congr 1
    exact sum_congr rfl (fun j _ => card_image_of_injective _ (fun _ _ eq =>
      (Prod.mk.inj eq).2))
  intro j _ k _ diff
  apply disjoint_left.mpr
  intro t mt nt
  obtain ⟨a,_,rfl⟩ := mem_image.mp mt
  obtain ⟨b,_,eq⟩ := mem_image.mp nt
  exact diff (Prod.mk.inj eq).1.symm

theorem size_all (ne : B.Nonempty) :
    (B.biUnion (all L P p)).card = p + total L P B := by
  rw [all,groups ne,size_bag]
  rfl

theorem size_need (ne : B.Nonempty) :
    (B.biUnion (need L P p i)).card = p + (extra L P B i).card := by
  rw [need,groups ne,size_bag,sum_singleton]

theorem sub : need L P p i b ⊆ all L P p b := by
  intro t mt
  rcases t with v|⟨j,z⟩
  · exact virt_mem_bag.mpr (virt_mem_bag.mp mt)
  exact pair_mem_bag.mpr ⟨mem_univ _,(pair_mem_bag.mp mt).2⟩

theorem onecol :
    B.biUnion (need L P p i) \ D.biUnion (need L P p i) ⊆
    B.biUnion (all L P p) \ D.biUnion (all L P p) := by
  intro t mt
  obtain ⟨hit,out⟩ := mem_sdiff.mp mt
  obtain ⟨b,mb,fit⟩ := mem_biUnion.mp hit
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,mb,sub fit⟩,?_⟩
  intro yes
  obtain ⟨r,mr,matchr⟩ := mem_biUnion.mp yes
  refine out (mem_biUnion.mpr ⟨r,mr,?_⟩)
  rcases t with v|⟨j,z⟩
  · exact virt_mem_bag.mpr (virt_mem_bag.mp matchr)
  exact pair_mem_bag.mpr ⟨(pair_mem_bag.mp fit).1,(pair_mem_bag.mp matchr).2⟩


/-- The only size hypothesis needed by the count is an inequality within
each cell, expressed in terms of the original lists and the reference set. -/
def Balance (L : Lists n) (P : Row n → Finset ℕ) :=
  ∀ b i, (missing L P b i).card ≤ (newNames L P b i).card

theorem balance (eq : ∀ b i, (L (b,i)).card = (P b).card) :
    Balance L P := fun b i => (card_sdiff_comm (eq b i).symm).le

theorem positive (bal : Balance L P) (ne : B.Nonempty)
    (com : common P B a) (no : absent L B a i) :
    (extra L P B i).Nonempty := by
  obtain ⟨b,mb⟩ := ne
  have hm : a ∈ missing L P b i := mem_sdiff.mpr ⟨com b mb,no b mb⟩
  have cap := (card_pos.mpr ⟨a,hm⟩).trans_le (bal b i)
  obtain ⟨z,mz⟩ := card_pos.mp cap
  exact ⟨z,mem_biUnion.mpr ⟨b,mb,mz⟩⟩

theorem less_one (bal : Balance L P) (ne : B.Nonempty)
    (com : common P B a) (i : Col n) :
    (extra L P B i).card + lost L B a ≤ total L P B + 1 := by
  let f := fun j => if absent L B a j then 1 else 0
  let g := fun j => (extra L P B j).card
  have lost_eq : lost L B a = ∑ j, f j := by
    unfold lost
    rw [card_eq_sum_ones,sum_filter]
  have le (j : Col n) : f j ≤ g j := by
    unfold f
    split
    next no => exact card_pos.mpr (positive bal ne com no)
    exact Nat.zero_le _
  have sumle := sum_le_sum (s := univ.erase i) (fun j _ => le j)
  have cap : f i ≤ 1 := by unfold f; split <;> omega
  have e1 := add_sum_erase univ f (mem_univ i)
  have e2 := add_sum_erase univ g (mem_univ i)
  change g i + lost L B a ≤ (∑ j, g j) + 1
  omega

theorem monotone (inc : D ⊆ B) : lost L B a ≤ lost L D a := by
  apply card_le_card
  intro j mj
  exact mem_filter.mpr ⟨mem_univ _,fun b mb => (mem_filter.mp mj).2 b (inc mb)⟩

theorem shrink (up : Upper L P N p) (inc : B ⊆ N) (tight : Tight L P p B)
    (ss : D ⊆ B) (ne : D.Nonempty) : total L P B + D.card ≤ total L P D + B.card := by
  obtain ⟨cap,more⟩ := up D (Subset.trans ss inc) ne
  rcases tight.2 with eq|⟨a,com,eq⟩
  · omega
  have ex := more a (fun b mb => com b (ss mb))
  have le := monotone (L := L) (a := a) ss
  omega

theorem fit (bal : Balance L P) (tight : Tight L P p B) (i : Col n) :
    (B.biUnion (need L P p i)).card ≤ B.card := by
  rw [size_need tight.1]
  rcases tight.2 with eq|⟨a,com,eq⟩
  · have le : (extra L P B i).card ≤ total L P B :=
      single_le_sum (f := fun j => (extra L P B j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have le := less_one bal tight.1 com i
  omega

theorem scarce (bal : Balance L P) (up : Upper L P N p)
    (inc : B ⊆ N) (tight : Tight L P p B) (i : Col n) : Dual.Scarce (need L P p i) B := by
  intro D ss
  rcases D.eq_empty_or_nonempty with rfl|ne
  · simpa using fit bal tight i
  have le := card_le_card (onecol (L := L) (P := P) (i := i) (p := p) (B := B) (D := D))
  rw [card_sdiff_of_subset (biUnion_subset_biUnion_of_subset_left (all L P p) ss),
    size_all tight.1,size_all ne] at le
  have d := shrink up inc tight ss ne
  rw [card_sdiff_of_subset ss]
  omega

theorem matching (bal : Balance L P) (up : Upper L P N p) (i : Col n) :
    ∃ g : Row n → Tag n, Set.InjOn g ↑(active L P N p) ∧
      (∀ b ∈ active L P N p, g b ∈ all L P p b) ∧
      (active L P N p).biUnion (need L P p i) ⊆ (active L P N p).image g := by
  have dual : Dual.Scarce (need L P p i) (active L P N p) := by
    apply Dual.Scarce.unions
    intro B mb
    obtain ⟨incl,tight⟩ := mem_filter.mp mb
    exact scarce bal up (mem_powerset.mp incl) tight i
  apply Dual.realize dual (fun _ _ => sub)
  intro S ss
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  rw [size_all ne]
  have := (up S (Subset.trans ss active_sub) ne).1
  omega

#print axioms groups
#print axioms scarce
#print axioms matching


variable {A : Finset (Row n)} {g : Row n → Tag n}

theorem saturated (subA : B ⊆ A) (ne : B.Nonempty)
    (inj : Set.InjOn g ↑A) (ok : ∀ b ∈ A, g b ∈ all L P p b)
    (eq : B.card + lost L B a = total L P B + p + 1) :
    ∃ j, absent L B a j ∧ ∀ z ∈ extra L P B j, pair j z ∈ B.image g := by
  by_contra! miss
  let J := univ.filter (absent L B a)
  let H := B.biUnion (all L P p)
  have each (j : J) : ∃ z ∈ extra L P B j, pair j z ∉ B.image g :=
    miss _ (mem_filter.mp j.property).2
  choose f live unused using each
  let h := fun j : J => pair j.val (f j)
  have hinj : Function.Injective h := by
    intro j l same
    exact Subtype.ext (congrArg col same)
  have sub : univ.image h ⊆ H \ B.image g := by
    intro t mt
    obtain ⟨j,_,rfl⟩ := mem_image.mp mt
    refine mem_sdiff.mpr ⟨?_,unused j⟩
    unfold H all
    rw [groups ne]
    exact pair_mem_bag.mpr ⟨mem_univ _,live j⟩
  have inH : B.image g ⊆ H := by
    intro t mt
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mt
    exact mem_biUnion.mpr ⟨b,mb,ok b (subA mb)⟩
  have count := card_le_card sub
  have small : Set.InjOn g ↑B := fun _ mb _ mr => inj (subA mb) (subA mr)
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe,
    card_sdiff_of_subset inH,card_image_of_injOn small] at count
  have full : H.card = p + total L P B := size_all ne
  have less := card_le_card inH
  rw [card_image_of_injOn small] at less
  change B.card + J.card = _ at eq
  omega


def Free (L : Lists n) (P : Row n → Finset ℕ) (p : ℕ) (A : Finset (Row n)) (i : Col n)
    (g : Row n → Tag n) :=
  A.filter (fun b => g b ∉ A.biUnion (need L P p i))

def neigh (L : Lists n) (P : Row n → Finset ℕ) (g : Row n → Tag n) (b : Row n) :=
  (newNames L P b (col (g b))).image (pair (col (g b)))

def skipped (L : Lists n) (P : Row n → Finset ℕ) (g : Row n → Tag n) (b : Row n) :=
  missing L P b (col (g b))

theorem supply (bal : Balance L P) (subA : B ⊆ A) (ne : B.Nonempty)
    (inj : Set.InjOn g ↑A) (ok : ∀ b ∈ A, g b ∈ all L P p b)
    (com : common P B a) (eq : B.card + lost L B a = total L P B + p + 1)
    (vis : ¬ absent L B a i) :
    ∃ S ⊆ Free L P p A i g, Dual.Closed g (neigh L P g) S ∧ ∀ b ∈ S, a ∈ skipped L P g b := by
  obtain ⟨j,no,full⟩ := saturated subA ne inj ok eq
  have diff : j ≠ i := fun same => vis (same ▸ no)
  let S := B.filter (fun b => ∃ z, g b = pair j z)
  have covers (z) (mz : z ∈ extra L P B j) : pair j z ∈ S.image g := by
    obtain ⟨b,mb,hit⟩ := mem_image.mp (full z mz)
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mb,z,hit⟩,hit⟩
  have whereAt (b) (mb : b ∈ S) : col (g b) = j := by
    obtain ⟨z,hit⟩ := (mem_filter.mp mb).2
    rw [hit]
    rfl
  refine ⟨S,?_,⟨?_,?_⟩,?_⟩
  · intro b mb
    obtain ⟨inside,z,hit⟩ := mem_filter.mp mb
    refine mem_filter.mpr ⟨subA inside,?_⟩
    rw [hit]
    intro bad
    obtain ⟨r,_,fit⟩ := mem_biUnion.mp bad
    exact diff (mem_singleton.mp (pair_mem_bag.mp fit).1)
  · obtain ⟨z,mz⟩ := positive bal ne com no
    obtain ⟨b,mb,_⟩ := mem_image.mp (covers z mz)
    exact ⟨b,mb⟩
  · intro b mb
    unfold neigh
    rw [whereAt b mb]
    intro t mt
    obtain ⟨z,mz,rfl⟩ := mem_image.mp mt
    exact covers z (mem_biUnion.mpr ⟨b,(mem_filter.mp mb).1,mz⟩)
  intro b mb
  unfold skipped
  rw [whereAt b mb]
  have inB := (mem_filter.mp mb).1
  exact mem_sdiff.mpr ⟨com b inB,no b inB⟩

#print axioms saturated
#print axioms supply


theorem room (ne : A.Nonempty) (inj : Set.InjOn g ↑A)
    (reserved : A.biUnion (need L P p i) ⊆ A.image g) :
    (Free L P p A i g).card + (extra L P A i).card + p ≤ A.card := by
  let U := Free L P p A i g
  have inside : U ⊆ A := filter_subset _ _
  have upper : U.image g ⊆ A.image g \ A.biUnion (need L P p i) := by
    intro t mt
    obtain ⟨b,mb,rfl⟩ := mem_image.mp mt
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨b,inside mb,rfl⟩,(mem_filter.mp mb).2⟩
  have small : Set.InjOn g ↑U := fun _ mb _ mr => inj (inside mb) (inside mr)
  have le := card_le_card upper
  have eq := card_sdiff_add_card_eq_card reserved
  rw [size_need ne,card_image_of_injOn inj] at eq
  rw [card_image_of_injOn small] at le
  change U.card + _ + _ ≤ _
  omega

theorem estimate (bal : Balance L P) (N : Finset (Row n)) : Estimate L P N := by
  intro D _ p up ne i
  obtain ⟨g,inj,ok,used⟩ := matching bal up i
  let A := active L P D p
  let U := Free L P p A i g
  have inside : U ⊆ A := filter_subset _ _
  have small : Set.InjOn g ↑U := fun _ mb _ mr => inj (inside mb) (inside mr)
  have cap := room ne inj used
  have le : (roots L P D p i).card ≤ U.card := by
    apply Dual.label_count (M := skipped L P g) (Z := neigh L P g) small
    · intro b _
      unfold neigh skipped
      have pinj : Function.Injective (pair (col (g b))) := by
        intro z t same
        exact (Prod.mk.inj (Sum.inr.inj same)).2
      rw [card_image_of_injective _ pinj]
      exact bal _ _
    intro a ma
    obtain ⟨_,B,subD,live,com,eq,vis⟩ := mem_filter.mp ma
    have subA : B ⊆ A := in_active subD ⟨live,.inr ⟨a,com,eq⟩⟩
    exact supply bal subA live inj ok com eq vis
  change U.card + _ + _ ≤ _ at cap
  omega

theorem localRule (bal : Balance L P) (cert : Witnesses L P N) :
    ∃ E m, Local L N E m := (estimate bal N).localRule cert

theorem leaf (bal : Balance L P) (cert : Witnesses L P N) : Blocks L N :=
  .leaf (estimate bal N) cert

#print axioms estimate
#print axioms localRule
#print axioms leaf

end Tags
end Profile
end U3DiffPrivate
end
