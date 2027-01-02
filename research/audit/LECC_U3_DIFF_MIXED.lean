import LECC_U3_DIFF_EXCLUSIVE
import Mathlib.Data.Nat.Pairing

/-!
# Combining numerical, private-cell and single-shared-name conditions
-/
noncomputable section
namespace U3DiffPrivate
open Finset U3DiffOverlap.Rectangle
open scoped Classical
namespace Profile
namespace Mixed

open Exclusive

variable {n d : ℕ} {D L : Lists n} {N B : Finset (Row n)} {b q r : Row n}
    {x y : Word n} {W : Row n → Finset ℕ} {a : ℕ} {p : Row n → Col n}
    {E : Col n → Finset ℕ}

/-- The selected rows may have one arbitrary exceptional row. -/
def Nearly (L : Lists n) (N : Finset (Row n)) :=
  ∃ q : Row n, ∃ p : Row n → Col n, ∀ b ∈ N, b ≠ q → ∀ r ∈ N, b ≠ r →
    Disjoint (L (b,p b)) (L (r,p b))

def Dense (L : Lists n) (N : Finset (Row n)) (b : Row n) :=
  ∀ i, ∃ r ∈ N, b ≠ r ∧ ¬ Disjoint (L (b,i)) (L (r,i))

theorem padding (size : Normalize.lengths L) (many : Nearly L N) (x : Word n) :
    ∃ q p D, Almost q p D ∧ (∀ b ∈ N, ∀ i, D (b,i) = L (b,i)) ∧
      ∀ b ∉ N, ∀ i, x i ∉ D (b,i) := by
  obtain ⟨q,p,apart⟩ := many
  let A := univ.biUnion L ∪ univ.image x
  let m := A.sup id + 1
  let Y (b : Row n) := (range (n+1)).image (fun z => m + Nat.pair b.val z)
  have count (b) : (Y b).card = n+1 := by
    unfold Y
    rw [card_image_of_injective _ (by
      intro z t eq
      exact (Nat.pair_eq_pair.mp (Nat.add_left_cancel eq)).2),card_range]
  have disjoint (b) : Disjoint (Y b) A := by
    apply disjoint_left.mpr
    intro z mz hit
    obtain ⟨t,_,rfl⟩ := mem_image.mp mz
    have cap : m + Nat.pair b.val t ≤ A.sup id := le_sup (f := id) hit
    unfold m at cap
    omega
  have clear (b r : Row n) (diff : b ≠ r) : Disjoint (Y b) (Y r) := by
    apply disjoint_left.mpr
    intro z mz nz
    obtain ⟨t,_,rfl⟩ := mem_image.mp mz
    obtain ⟨u,_,eq⟩ := mem_image.mp nz
    exact diff (Fin.ext (Nat.pair_eq_pair.mp (Nat.add_left_cancel eq)).1.symm)
  have old (e) : L e ⊆ A :=
    fun _ hit => mem_union.mpr (.inl (mem_biUnion.mpr ⟨e,mem_univ _,hit⟩))
  let D : Lists n := fun e => if e.1 ∈ N then L e else Y e.1
  have keep (b) (mb : b ∈ N) (i) : D (b,i) = L (b,i) := ite_eq_left mb
  have swap (b) (mb : b ∉ N) (i) : D (b,i) = Y b := ite_eq_right mb
  refine ⟨q,p,D,⟨?_,?_⟩,keep,?_⟩
  · rintro ⟨b,i⟩
    by_cases mb : b ∈ N
    · rw [keep _ mb,size]
    rw [swap _ mb,count]
  · intro b nb r ne
    by_cases mb : b ∈ N
    · rw [keep _ mb]
      by_cases mr : r ∈ N
      · rw [keep _ mr]
        exact apart b mb nb r mr ne
      rw [swap _ mr]
      exact (disjoint r).symm.mono_left (old _)
    rw [swap _ mb]
    by_cases mr : r ∈ N
    · rw [keep _ mr]
      exact (disjoint b).mono_right (old _)
    rw [swap _ mr]
    exact clear b r ne
  intro b mb i
  rw [swap _ mb]
  exact fun hit => disjoint_left.mp (disjoint b) hit
    (mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))

theorem pairs (size : Normalize.lengths L) (many : Nearly L N)
    (bad : ¬ Frequency.Accept L x N) :
    ∃ z, ∀ i, ∃ b ∈ N, ∃ y, Fault L b y ∧ y i = x i ∧ y z = x z := by
  obtain ⟨q,p,D,h,keep,spare⟩ := padding size many x
  have no : ¬ Extends D x := by
    rintro ⟨f,fit,prop⟩
    apply bad
    refine ⟨f,?_,?_,?_⟩
    · intro b mb i
      have ok := fit (b,i)
      unfold Residue at ok
      rw [keep _ mb] at ok
      exact ok
    · intro b _ i j eq
      exact (Prod.mk.inj (prop (b,i) (b,j) (.inl rfl) eq)).2
    intro i b _ r _ eq
    exact (Prod.mk.inj (prop (b,i) (r,i) (.inr rfl) eq)).1
  obtain ⟨z,all⟩ := h.pairs no
  refine ⟨z,?_⟩
  intro i
  obtain ⟨b,y,⟨A,num,eq⟩,hi,hz⟩ := all i
  have mb : b ∈ N := by
    by_contra out
    have inD := (h.restore num eq z).1
    rw [hz] at inD
    exact spare b out z inD
  refine ⟨b,mb,y,⟨A,num,?_⟩,hi,hz⟩
  intro j
  unfold Residue
  rw [← keep _ mb]
  exact eq _

theorem nearly_rule (size : Normalize.lengths L) (many : Nearly L N) :
    ∃ E, Local L N E (N ∩ marked L).card := by
  obtain ⟨f,mark⟩ := marks size
  let E := fun i => (N ∩ marked L).image (fun b => f b i)
  refine ⟨E,fun _ => card_image_le,card_le_card inter_subset_left,?_⟩
  intro x big
  by_contra no
  obtain ⟨z,all⟩ := pairs size many no
  have missed (i) (free : x i ∉ E i) :
      x i = x z ∧ (N ∩ marked L).card < N.card := by
    obtain ⟨b,mb,y,bad,eq,ez⟩ := all i
    by_cases same : Constant L b
    · have strict : N ∩ marked L ⊂ N :=
        ⟨inter_subset_left,fun rev => (mem_filter.mp (mem_inter.mp (rev mb)).2).2.1 same⟩
      exact ⟨eq.symm.trans ((constant_fault size same bad i z).trans ez),card_lt_card strict⟩
    have known : b ∈ marked L := mem_filter.mpr ⟨mem_univ _,same,y,bad⟩
    exact (free (mem_image.mpr ⟨b,mem_inter.mpr ⟨mb,known⟩,
      (congrFun (mark b known y bad).symm i).trans eq⟩)).elim
  have sub := card_le_card (show N ∩ marked L ⊆ N from inter_subset_left)
  have live : 0 < (names E x).card := by omega
  obtain ⟨u,mu⟩ := card_pos.mp live
  obtain ⟨i,mi,_⟩ := mem_image.mp mu
  have strict := (missed i (mem_filter.mp mi).2).2
  have cap : (names E x).card ≤ 1 := by
    apply card_le_one.mpr
    intro v mv w mw
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
    obtain ⟨k,mk,rfl⟩ := mem_image.mp mw
    exact (missed _ (mem_filter.mp mj).2).1.trans (missed _ (mem_filter.mp mk).2).1.symm
  omega

#print axioms padding
#print axioms pairs
#print axioms nearly_rule


def Config (L : Lists n) (B : Finset (Row n)) : Prop :=
  Nearly L B ∨ (∃ a, Only L B a) ∨
    (∃ d, Neighbor.Width n d ∧ Neighbor.Sparse L B d) ∨
    (8 ≤ n+1 ∧ 15*(B.card-1) < 2*(n+1))

def All (L : Lists n) := ∀ B, Component L B → Config L B

theorem Config.rule (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : Config L B) :
    ∃ E m, Local L B E m := by
  rcases ok with many|⟨a,single⟩|⟨d,width,small⟩|⟨k,small⟩
  · obtain ⟨E,rule⟩ := nearly_rule size many
    exact ⟨_,_,rule⟩
  · obtain ⟨E,rule⟩ := Exclusive.localRule hn size single
    exact ⟨_,_,rule⟩
  · exact Neighbor.localRule size width small
  exact (Demand.leaf size k small).localRule

theorem All.pack (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L)
    (ne : N.Nonempty) (out : Apart L N Nᶜ) : ∃ E m, Local L N E m := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases split : Split L N
    · obtain ⟨B,D,left,right,disj,eq,inside⟩ := split
      have rev := (union_comm D B).trans eq
      obtain ⟨E,m,l⟩ := ih _ (smaller_left right disj.symm rev) left (out.inherit eq inside)
      obtain ⟨F,p,r⟩ := ih _ (smaller_left left disj eq) right (out.inherit rev inside.reverse)
      rw [← eq]
      exact ⟨_,_,l.join r disj inside⟩
    exact (ok _ ⟨ne,out,split⟩).rule hn size

theorem All.full (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L) :
    ∃ E m, Local L univ E m := by
  refine ok.pack hn size ⟨⟨0,by omega⟩,mem_univ _⟩ ?_
  intro b mb r mr
  exact (mem_compl.mp mr (mem_univ _)).elim

theorem All.uniform (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (names F y).card → Extends L y := by
  obtain ⟨E,m,h⟩ := ok.full hn size
  exact h.uniform

def Shared (L : Lists n) (B : Finset (Row n)) (z : ℕ) :=
  ∃ b ∈ B, ∃ r ∈ B, b ≠ r ∧ ∃ i, z ∈ L (b,i) ∧ z ∈ L (r,i)

structure Hard (L : Lists n) (B : Finset (Row n)) : Prop where
  component : Component L B
  high : ∃ b ∈ B, 2*(n+1) ≤ 15*(Neighbor.prior L B b).card
  twoRows : ∃ b ∈ B, ∃ r ∈ B, b ≠ r ∧ Dense L B b ∧ Dense L B r
  twoColors : ∃ a z, a ≠ z ∧ Shared L B a ∧ Shared L B z

theorem forced (k : 16 ≤ n+1) (comp : Component L B) (no : ¬ Config L B) :
    Hard L B := by
  constructor
  · exact comp
  · by_contra! low
    let d := (2*(n+1)-1)/15
    have w : Neighbor.Width n d := by unfold d; constructor <;> omega
    apply no
    refine .inr (.inr (.inl ⟨d,w,?_⟩))
    intro b mb
    have bound := low b mb
    unfold Neighbor.prior at bound
    rw [card_erase_of_mem (Neighbor.self mb)] at bound
    unfold d
    omega
  · have pair (q : Row n) : ∃ r ∈ B, r ≠ q ∧ Dense L B r := by
      by_contra! none
      have each (b : Row n) : ∃ i, b ∈ B → b ≠ q → ∀ r ∈ B, b ≠ r →
          Disjoint (L (b,i)) (L (r,i)) := by
        by_cases mb : b ∈ B
        · by_cases ne : b ≠ q
          · have miss := none b mb ne
            unfold Dense at miss
            push Not at miss
            obtain ⟨i,fit⟩ := miss
            exact ⟨i,fun _ _ => fit⟩
          exact ⟨0,fun _ diff => (ne diff).elim⟩
        exact ⟨0,fun hit => (mb hit).elim⟩
      choose p good using each
      exact no (.inl ⟨q,p,good⟩)
    obtain ⟨b,mb,_,left⟩ := pair ⟨0,by omega⟩
    obtain ⟨r,mr,diff,right⟩ := pair b
    exact ⟨b,mb,r,mr,Ne.symm diff,left,right⟩
  have another (y : ℕ) : ∃ z, z ≠ y ∧ Shared L B z := by
    have notOnly : ¬ Only L B y := fun yes => no (.inr (.inl ⟨y,yes⟩))
    unfold Only at notOnly
    push Not at notOnly
    obtain ⟨b,mb,r,mr,diff,i,z,left,right,ne⟩ := notOnly
    exact ⟨z,ne,b,mb,r,mr,diff,i,left,right⟩
  obtain ⟨a,_,first⟩ := another 0
  obtain ⟨z,ne,second⟩ := another a
  exact ⟨a,z,Ne.symm ne,first,second⟩

variable {G V : Type} [Fintype G] {g : G → Sym2 V} {s : G → ℕ}

theorem All.embedded (hn : 2 ≤ n) (size : Normalize.lengths L) (ok : All L)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e := by
  obtain ⟨E,m,rule⟩ := ok.full hn size
  have le := rule.size
  rw [card_univ,Fintype.card_fin] at le
  exact rule.seed.embedded le rule.width (by omega) H ord bd nl smaller A sz inc

theorem hard_component (k : 16 ≤ n+1) (size : Normalize.lengths L)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t))
    (bad : ¬ ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e) :
    ∃ B, Hard L B := by
  have no : ¬ All L := fun h =>
    bad (h.embedded (by omega) size H ord bd nl smaller A sz inc)
  unfold All at no
  push Not at no
  obtain ⟨B,comp,fail⟩ := no
  exact ⟨B,forced k comp fail⟩

#print axioms All.pack
#print axioms All.uniform
#print axioms forced
#print axioms All.embedded
#print axioms hard_component

end Mixed
end Profile
end U3DiffPrivate
end
