import GeneralListEdgeColoringSpec
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A cut with distinct ordinary rows, contracted to a star

Port edges may repeat an outside end. The colours used at an artificial
centre must be distinct, but the colours read back at different original
vertices need not be. Only colours from the designated sublists are kept.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Ports
noncomputable section
variable {V W E D I : Type}

/-- The outside graph is g. There is one more edge for each port. -/
def atOuter (g : E → Sym2 V) (o : I → V) (v : V) : E ⊕ I → Prop
  | .inl e => v ∈ g e
  | .inr i => v = o i

def Safe (g : E → Sym2 V) (o : I → V) (c : E ⊕ I → ℕ) :=
  ∀ v e f, atOuter g o v e → atOuter g o v f → e ≠ f → c e ≠ c f

def star (g : E → Sym2 V) (o : I → V) : E ⊕ I → Sym2 (Option V)
  | .inl e => (g e).map some
  | .inr i => s(some (o i),none)

def join (g : E → Sym2 V) (o : I → V) (h : D → Sym2 W) (w : I → W) :
    (E ⊕ I) ⊕ D → Sym2 (V ⊕ W)
  | .inl (.inl e) => (g e).map Sum.inl
  | .inl (.inr i) => s(Sum.inl (o i),Sum.inr (w i))
  | .inr d => (h d).map Sum.inr

theorem memStar (g : E → Sym2 V) (o : I → V) (v : V) (e : E ⊕ I) :
    some v ∈ star g o e ↔ atOuter g o v e := by
  cases e <;> simp [star,atOuter,Sym2.mem_map]

theorem memJoin (g : E → Sym2 V) (o : I → V) (h : D → Sym2 W) (w : I → W)
    (v : V) (e : E ⊕ I) :
    Sum.inl v ∈ join g o h w (.inl e) ↔ atOuter g o v e := by
  cases e <;> simp [join,atOuter,Sym2.mem_map]

theorem loopFree {g : E → Sym2 V} (o : I → V) (nl : ∀ e, ¬(g e).IsDiag) :
    ∀ e, ¬(star g o e).IsDiag := by
  rintro (e|i)
  · exact fun eq => nl e ((Sym2.isDiag_map (Option.some_injective V)).mp eq)
  simp [star]

theorem properStar {g : E → Sym2 V} {o : I → V} {c : E ⊕ I → ℕ} :
    Proper (star g o) c ↔
    Safe g o c ∧ Function.Injective (fun i => c (.inr i)) := by
  constructor
  · intro hc
    constructor
    · exact fun v e f he hf ne => hc e f
        ⟨ne,some v,(memStar ..).mpr he,(memStar ..).mpr hf⟩
    intro i j eq
    by_contra ne
    exact hc (.inr i) (.inr j) ⟨fun e => ne (Sum.inr.inj e),none,by simp [star],by simp [star]⟩ eq
  rintro ⟨safe,inj⟩ e f ⟨ne,v,he,hf⟩
  cases v with
  | some v => exact safe v e f ((memStar ..).mp he) ((memStar ..).mp hf) ne
  | none =>
    cases e <;> cases f <;> simp [star,Sym2.mem_map] at he hf
    exact fun eq => ne (congrArg Sum.inr (inj eq))

def Fits (h : D → Sym2 W) (w : I → W) (port : I → ℕ) (c : D → ℕ) :=
  Proper h c ∧
  (∀ i j, i ≠ j → w i = w j → port i ≠ port j) ∧
    ∀ i d, w i ∈ h d → port i ≠ c d

theorem properJoin {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W}
    {a : E ⊕ I → ℕ} {b : D → ℕ} (safe : Safe g o a)
    (ok : Fits h w (fun i => a (.inr i)) b) :
    Proper (join g o h w) (Sum.elim a b) := by
  rintro e f ⟨ne,v,he,hf⟩
  cases v with
  | inl v =>
    cases e <;> cases f
    · exact safe v _ _ ((memJoin ..).mp he) ((memJoin ..).mp hf)
        (fun eq => ne (congrArg Sum.inl eq))
    · simp [join,Sym2.mem_map] at hf
    · simp [join,Sym2.mem_map] at he
    · simp [join,Sym2.mem_map] at he
  | inr v =>
    rcases e with (e|i)|d <;> rcases f with (f|j)|t <;>
      simp [join,Sym2.mem_map] at he hf
    · exact ok.2.1 i j (fun e => ne (by rw [e])) (he.symm.trans hf)
    · exact ok.2.2 i t (he ▸ hf)
    · exact Ne.symm (ok.2.2 j d (hf ▸ he))
    exact ok.1 d t ⟨fun e => ne (congrArg Sum.inr e),v,he,hf⟩

theorem ordinaryStar {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W}
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s)
    (inj : Function.Injective fun i => s (.inl (.inr i))) :
    Proper (star g o) (fun e => s (.inl e)) := by
  apply properStar.mpr
  refine ⟨?_,inj⟩
  intro v e f he hf ne
  exact hr _ _ ⟨fun eq => ne (Sum.inl.inj eq),Sum.inl v,(memJoin ..).mpr he,(memJoin ..).mpr hf⟩

#print axioms properJoin
#print axioms ordinaryStar

variable [Fintype E] [Fintype I] {g : E → Sym2 V} {o : I → V} {k r : ℕ}

def outerEdges (g : E → Sym2 V) (o : I → V) (v : V) : Finset (E ⊕ I) :=
  univ.filter (atOuter g o v)

theorem outsideBound {c : E ⊕ I → ℕ} (safe : Safe g o c)
    (bd : ∀ e, c e < k) (v : V) : (outerEdges g o v).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn c
  · intro e _
    exact mem_range.mpr (bd e)
  intro e he f hf eq
  by_contra ne
  exact safe v e f (mem_filter.mp he).2 (mem_filter.mp hf).2 ne eq

/-- Recolour any specified port edges, preserving all outside constraints
and the values at all other edges. There is no restriction at the hub. -/
theorem repair {c : E ⊕ I → ℕ} (safe : Safe g o c) (P : I → Finset ℕ)
    (enough : ∀ i, (outerEdges g o (o i)).card ≤ (P i).card) (S : Finset I) :
    ∃ b : E ⊕ I → ℕ, Safe g o b ∧ (∀ e, b (.inl e) = c (.inl e)) ∧
      (∀ i ∉ S, b (.inr i) = c (.inr i)) ∧ ∀ i ∈ S, b (.inr i) ∈ P i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨c,safe,fun _ => rfl,fun _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,sa,ea,ka,la⟩ := ih
    let A := outerEdges g o (o i)
    have mem : Sum.inr i ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have small : ((A.erase (.inr i)).image a).card < (P i).card :=
      card_image_le.trans_lt ((card_lt_card (erase_ssubset mem)).trans_le (enough i))
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card small
    have diff (f : E ⊕ I) (hf : atOuter g o (o i) f) (ne : f ≠ .inr i) : a f ≠ x :=
      fun eq => nx (mem_image.mpr ⟨f,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,hf⟩⟩,eq⟩)
    refine ⟨Function.update a (.inr i) x,?_,?_,?_,?_⟩
    · intro v e f he hf ne
      by_cases ie : e = .inr i
      · subst e
        change v = o i at he
        subst v
        rw [Function.update_self,Function.update_of_ne ne.symm]
        exact Ne.symm (diff _ hf ne.symm)
      by_cases iff' : f = .inr i
      · subst f
        change v = o i at hf
        subst v
        rw [Function.update_self,Function.update_of_ne ie]
        exact diff _ he ie
      rw [Function.update_of_ne ie,Function.update_of_ne iff']
      exact sa v e f he hf ne
    · intro e
      rw [Function.update_of_ne (by simp),ea]
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [Function.update_of_ne (by simpa using hj.1),ka j hj.2]
    intro j hj
    by_cases eq : j = i
    · subst j
      simpa using hx
    rw [Function.update_of_ne (by simpa using eq)]
    exact la j ((mem_insert.mp hj).resolve_left eq)

def score (S : I → Finset ℕ) (x : I → ℕ) : ℕ :=
  ((univ.filter fun i => x i ∈ S i).image x).card

omit [Fintype E] in
theorem keeps {S : I → Finset ℕ} {F : Finset ℕ} {a b : I → ℕ}
    (inj : Function.Injective a) (mem : ∀ i, a i ∈ S i ∪ F)
    (fix : ∀ i, a i ∉ F → b i = a i) :
    Fintype.card I - F.card ≤ score S b := by
  have small : (univ.image a) \ F ⊆ (univ.filter fun i => b i ∈ S i).image b := by
    intro x hx
    obtain ⟨hi,nx⟩ := mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(fix i nx).symm ▸
      (mem_union.mp (mem i)).resolve_right nx⟩,fix i nx⟩
  have bd := card_le_card_sdiff_add_card (s := univ.image a) (t := F)
  rw [card_image_of_injective _ inj,card_univ] at bd
  exact (Nat.sub_le_iff_le_add.mpr bd).trans (card_le_card small)

#print axioms repair
#print axioms keeps

/-- Only an internal condition. The order of colours and the outside
graph play no role in this test. -/
def Extends (h : D → Sym2 W) (w : I → W) (P : I → Finset ℕ) (J : D → Finset ℕ)
    (S : I → Finset ℕ) (r : ℕ) : Prop :=
  ∀ x : I → ℕ, (∀ i, x i ∈ P i) → r ≤ score S x →
    ∃ y : D → ℕ, Fits h w x y ∧ ∀ d, y d ∈ J d

variable {h : D → Sym2 W} {w : I → W} {L : E → Finset ℕ}
  {P S : I → Finset ℕ} {J : D → Finset ℕ} {F : Finset ℕ}

/-- The contracted graph has the original outside edges and one star.
A colouring of it can be lifted even when outside ends coincide. -/
theorem liftSolution
    (inside : Extends h w P J S r) (sub : ∀ i, S i ⊆ P i)
    (bound : r ≤ Fintype.card I - F.card)
    (cap : ∀ i, (outerEdges g o (o i)).card ≤ (P i).card)
    {a : E ⊕ I → ℕ} (ha : Proper (star g o) a)
    (listed : ∀ e, a e ∈ Sum.elim L (fun i => S i ∪ F) e) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨safe,inj⟩ := properStar.mp ha
  let T := univ.filter (fun i => a (.inr i) ∈ F)
  obtain ⟨b,sb,eq,keep,ok⟩ := repair safe P cap T
  have old (i) (hn : a (.inr i) ∉ F) : b (.inr i) = a (.inr i) :=
    keep i (fun hi => hn (mem_filter.mp hi).2)
  have selected : r ≤ score S (fun i => b (.inr i)) :=
    bound.trans (keeps inj (fun i => listed (.inr i)) old)
  have inP (i) : b (.inr i) ∈ P i := by
    by_cases hf : a (.inr i) ∈ F
    · exact ok i (mem_filter.mpr ⟨mem_univ _,hf⟩)
    rw [old i hf]
    apply sub i
    exact (mem_union.mp (show a (.inr i) ∈ S i ∪ F from listed (.inr i))).resolve_right hf
  obtain ⟨y,fit,inJ⟩ := inside _ inP selected
  refine ⟨Sum.elim b y,properJoin sb fit,?_⟩
  rintro ((e|i)|d)
  · change b (.inl e) ∈ L e
    rw [eq]
    exact listed (.inl e)
  · exact inP i
  exact inJ d

omit [Fintype E] in
theorem fillers (S : I → Finset ℕ) (n : ℕ) :
    ∃ F : Finset ℕ, F.card = n ∧ ∀ i, Disjoint (S i) F := by
  let A := univ.biUnion S
  have inf : (Set.univ \ (↑A : Set ℕ)).Infinite := Set.infinite_univ.sdiff A.finite_toSet
  obtain ⟨F,sub,sz⟩ := inf.exists_subset_card_eq n
  refine ⟨F,sz,fun i => disjoint_left.mpr ?_⟩
  intro c hi hf
  exact (sub hf).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

def Smaller (k m : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E], Fintype.card E < m →
    ∀ (g : E → Sym2 V), (∀ e, ¬(g e).IsDiag) →
    ∀ (s : E → ℕ), Proper g s → (∀ e, s e < k) →
    ∀ T : E → Finset ℕ, (∀ e, k ≤ (T e).card) →
      ∃ a, Proper g a ∧ ∀ e, a e ∈ T e

/-- Only the contracted graph uses the smaller-instance hypothesis.
There is no induction hypothesis about the choice of the port sublists. -/
theorem strict [Fintype D] [Nonempty D]
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s) (bd : ∀ e, s e < k)
    (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (inside : Extends h w P J S r) (sub : ∀ i, S i ⊆ P i)
    (rr : r ≤ Fintype.card I) (size : ∀ i, k ≤ (S i).card + (Fintype.card I - r)) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨T,sz,dj⟩ := fillers S (Fintype.card I - r)
  have fewer : Fintype.card (E ⊕ I) < Fintype.card ((E ⊕ I) ⊕ D) := by
    simp only [Fintype.card_sum]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have hstar := ordinaryStar hr inj
  have bstar (e : E ⊕ I) : s (.inl e) < k := bd _
  have big : ∀ e, k ≤ (Sum.elim L (fun i => S i ∪ T) e).card := by
    rintro (e|i)
    · exact large e
    change k ≤ (S i ∪ T).card
    rw [card_union_of_disjoint (dj _),sz]
    exact size i
  obtain ⟨a,ha,listed⟩ := smaller _ _ fewer _ (loopFree o nl) _ hstar bstar _ big
  apply liftSolution inside sub _ _ ha listed
  · omega
  intro i
  exact (outsideBound (properStar.mp hstar).1 bstar _).trans (ports i)

#print axioms liftSolution
#print axioms strict

end
end LECC.Ports
