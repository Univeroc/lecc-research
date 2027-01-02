import LECC_STAR_VARY
import Mathlib.Data.Fintype.Option

/-!
# Short lists at one outside vertex and a star on the remaining ports

One boundary colour is prescribed. At the corresponding outside end
the ordinary colour of the prescribed edge is missing after its removal.
Use the shorter-list hypothesis at just this vertex. All other ports
are placed on a star, with arbitrary auxiliary lists.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Ports
noncomputable section

variable {V W E D I : Type} {g : E → Sym2 V} {o : Option I → V}
  {h : D → Sym2 W} {w : Option I → W} {k m : ℕ}

def Shorter (k m : ℕ) :=
  ∀ (V E : Type) [Fintype E], Fintype.card E < m →
    ∀ (g : E → Sym2 V), (∀ e, ¬(g e).IsDiag) →
    ∀ s : E → ℕ, Proper g s → (∀ e, s e < k) →
    ∀ p : V, (∃ j < k, ∀ e, p ∈ g e → s e ≠ j) →
    ∀ L : E → Finset ℕ, (∀ e, p ∈ g e → k-1 ≤ (L e).card) →
      (∀ e, p ∉ g e → k ≤ (L e).card) →
      ∃ f, Proper g f ∧ ∀ e, f e ∈ L e

theorem leave [Fintype E] (sm : Shorter k m) (less : Fintype.card E < m)
    (nl : ∀ e, ¬(g e).IsDiag) {s : E → ℕ} (hr : Proper g s) (bd : ∀ e, s e < k)
    (p : V) (away : ∃ j < k, ∀ e, p ∈ g e → s e ≠ j)
    (L : E → Finset ℕ) (large : ∀ e, k ≤ (L e).card) (x : ℕ) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ ∀ e, p ∈ g e → f e ≠ x := by
  let M (e) := if p ∈ g e then (L e).erase x else L e
  have sh (e) (he : p ∈ g e) : k-1 ≤ (M e).card := by
    dsimp only [M]
    rw [ite_eq_left he]
    by_cases h : x ∈ L e
    · rw [card_erase_of_mem h]
      exact Nat.sub_le_sub_right (large e) 1
    rw [erase_eq_of_notMem h]
    exact (Nat.sub_le k 1).trans (large e)
  have lo (e) (he : p ∉ g e) : k ≤ (M e).card := by simpa [M,he] using large e
  obtain ⟨f,ok,mem⟩ := sm _ _ less _ nl s hr bd p away M sh lo
  refine ⟨f,ok,?_,?_⟩
  · intro e
    have t := mem e
    by_cases he : p ∈ g e
    · simp only [M,he,↓reduceIte,mem_erase] at t
      exact t.2
    simpa [M,he] using t
  intro e he
  have t := mem e
  simp only [M,he,↓reduceIte,mem_erase] at t
  exact t.1

def skip : E ⊕ I → E ⊕ Option I
  | .inl e => .inl e
  | .inr i => .inr (some i)

theorem skipInj : Function.Injective (skip : E ⊕ I → E ⊕ Option I) := by
  rintro (e|i) (f|j) <;> simp [skip]

theorem skipOuter (v : V) (e : E ⊕ I) :
    atOuter g (o ∘ some) v e ↔ atOuter g o v (skip e) := by
  cases e <;> rfl

theorem definedAt (e : E ⊕ Option I) :
    e = .inr none ∨ ∃ d : E ⊕ I, e = skip d := by
  rcases e with e|(_|i)
  · exact .inr ⟨.inl e,rfl⟩
  · exact .inl rfl
  exact .inr ⟨.inr i,rfl⟩

def put (x : ℕ) (c : E ⊕ I → ℕ) : E ⊕ Option I → ℕ
  | .inl e => c (.inl e)
  | .inr none => x
  | .inr (some i) => c (.inr i)

@[simp] theorem putSkip (x : ℕ) (c : E ⊕ I → ℕ) (e : E ⊕ I) :
    put x c (skip e) = c e := by cases e <;> rfl

theorem safePut {x : ℕ} {c : E ⊕ I → ℕ} (safe : Safe g (o ∘ some) c)
    (free : ∀ e, some (o none) ∈ star g (o ∘ some) e → c e ≠ x) :
    Safe g o (put x c) := by
  intro v e f he hf ne
  rcases definedAt e with rfl|⟨e,rfl⟩ <;> rcases definedAt f with rfl|⟨f,rfl⟩
  · exact (ne rfl).elim
  · change v = o none at he
    subst v
    rw [putSkip]
    exact Ne.symm (free f ((memStar ..).mpr ((skipOuter ..).mpr hf)))
  · change v = o none at hf
    subst v
    rw [putSkip]
    exact free e ((memStar ..).mpr ((skipOuter ..).mpr he))
  rw [putSkip,putSkip]
  exact safe v _ _ ((skipOuter ..).mpr he) ((skipOuter ..).mpr hf)
    (fun eq => ne (congrArg skip eq))

theorem skipStar {s : E ⊕ Option I → ℕ} (hr : Proper (star g o) s)
    (bd : ∀ e, s e < k) :
    Proper (star g (o ∘ some)) (s ∘ skip) ∧
    ∃ j < k, ∀ e, some (o none) ∈ star g (o ∘ some) e → (s ∘ skip) e ≠ j := by
  obtain ⟨safe,inj⟩ := properStar.mp hr
  constructor
  · apply properStar.mpr
    exact ⟨fun v e f he hf ne => safe v _ _ ((skipOuter ..).mp he)
      ((skipOuter ..).mp hf) (skipInj.ne ne),fun _ _ eq => Option.some.inj (inj eq)⟩
  refine ⟨s (.inr none),bd _,?_⟩
  intro e he
  exact safe (o none) (skip e) (.inr none) ((skipOuter ..).mp ((memStar ..).mp he))
    rfl (by cases e <;> simp [skip])

#print axioms leave
#print axioms skipStar
#print axioms safePut

variable {P : Option I → Finset ℕ} {J : D → Finset ℕ} {L : E → Finset ℕ}
  {T : I → Finset ℕ} {x : ℕ}

def PinLifts (h : D → Sym2 W) (w : Option I → W) (P : Option I → Finset ℕ)
    (J : D → Finset ℕ) (x : ℕ) (T : I → Finset ℕ) :=
  ∀ b : Option I → ℕ, (∀ i, b i ∈ P i) → b none = x →
    Compatible (P ∘ some) T (b ∘ some) →
    ∃ y : D → ℕ, Fits h w b y ∧ ∀ d, y d ∈ J d

variable [Fintype E] [Fintype I] [Fintype D]

theorem strictPin
    (sm : Shorter k (Fintype.card ((E ⊕ Option I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ Option I) ⊕ D → ℕ} (hr : Proper (join g o h w) s)
    (bd : ∀ e, s e < k) (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (pick : x ∈ P none) (inside : PinLifts h w P J x T)
    (size : ∀ i, k ≤ (T i).card) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  have fewer : Fintype.card (E ⊕ I) < Fintype.card ((E ⊕ Option I) ⊕ D) := by
    simp only [Fintype.card_sum,Fintype.card_option]
    omega
  have hs := ordinaryStar hr inj
  have bs (e : E ⊕ Option I) : s (.inl e) < k := bd _
  obtain ⟨hs',miss⟩ := skipStar hs bs
  have big : ∀ e, k ≤ (Sum.elim L T e).card := by
    rintro (e|i)
    · exact large e
    exact size i
  obtain ⟨a,ha,listed,free⟩ := leave sm fewer (loopFree _ nl) hs' (fun _ => bd _)
    _ miss _ big x
  obtain ⟨safe,ai⟩ := properStar.mp ha
  have full : Safe g o (put x a) := safePut safe free
  let U : Finset (Option I) := univ.filter (fun i => put x a (.inr i) ∉ P i)
  have cap (i) : (outerEdges g o (o i)).card ≤ (P i).card :=
    (outsideBound (properStar.mp hs).1 bs _).trans (ports i)
  obtain ⟨b,sb,eq,keep,ok⟩ := repair full P cap U
  have old (i) (hi : put x a (.inr i) ∈ P i) : b (.inr i) = put x a (.inr i) :=
    keep i (fun hu => (mem_filter.mp hu).2 hi)
  have inP (i) : b (.inr i) ∈ P i := by
    by_cases hi : put x a (.inr i) ∈ P i
    · rw [old i hi]
      exact hi
    exact ok i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have cp : Compatible (P ∘ some) T ((fun i => b (.inr i)) ∘ some) :=
    ⟨_,ai,fun i => ⟨listed (.inr i),fun hi => (old (some i) hi).symm⟩⟩
  obtain ⟨y,fit,inJ⟩ := inside _ inP (old none pick) cp
  refine ⟨Sum.elim b y,properJoin sb fit,?_⟩
  rintro ((e|i)|d)
  · change b (.inl e) ∈ L e
    rw [eq]
    exact listed (.inl e)
  · exact inP i
  exact inJ d

 /- After fixing one port, even a single explicitly forbidden tuple
on the other ports can always be avoided by the shorter-list hypothesis.
If the tuple coordinate does not belong to the original list, it already
differs, and there is no need to modify that list. -/
omit [Fintype E] [Fintype D] in
theorem forbidTuple (P : I → Finset ℕ) (d : I → ℕ)
    (large : ∀ i, k ≤ (P i).card) (two : 2 ≤ Fintype.card I) :
    ∃ T : I → Finset ℕ, (∀ i, k ≤ (T i).card) ∧
      ∀ b, Compatible P T b → b ≠ d := by
  obtain ⟨F,sz,dis⟩ := fillers P 1
  let T (i) := (P i).erase (d i) ∪ F
  refine ⟨T,?_,?_⟩
  · intro i
    dsimp only [T]
    rw [card_union_of_disjoint (Disjoint.mono_left (erase_subset _ _) (dis i)),sz]
    by_cases h : d i ∈ P i
    · rw [card_erase_of_mem h]
      have := large i
      omega
    rw [erase_eq_of_notMem h]
    exact (large i).trans (Nat.le_succ _)
  rintro b ⟨a,ai,ha⟩ rfl
  have sub : univ.image a ⊆ F := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rcases mem_union.mp (ha i).1 with hin|hit
    · obtain ⟨ne,mem⟩ := mem_erase.mp hin
      exact (ne ((ha i).2 mem)).elim
    exact hit
  have := card_le_card sub
  rw [card_image_of_injective _ ai,card_univ] at this
  omega

#print axioms strictPin
#print axioms forbidTuple

omit [Fintype E] [Fintype D] in
theorem avoidBox (P D : I → Finset ℕ)
    (large : ∀ i, k ≤ (P i).card) (npos : 1 ≤ Fintype.card I)
    (thin : ∀ i, (D i).card < Fintype.card I) :
    ∃ T : I → Finset ℕ, (∀ i, k ≤ (T i).card) ∧
      ∀ b, Compatible P T b → ∃ i, b i ∉ D i := by
  obtain ⟨F,sz,dis⟩ := fillers P (Fintype.card I - 1)
  let T (i) := (P i \ D i) ∪ F
  refine ⟨T,?_,?_⟩
  · intro i
    dsimp only [T]
    rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset (dis i)),sz]
    have := thin i
    have := (large i).trans (card_le_card_sdiff_add_card (t := D i))
    omega
  rintro b ⟨a,ai,ha⟩
  by_contra no
  push Not at no
  have sub : univ.image a ⊆ F := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    rcases mem_union.mp (ha i).1 with hin|hit
    · obtain ⟨mem,missing⟩ := mem_sdiff.mp hin
      exact (missing (((ha i).2 mem).symm ▸ no i)).elim
    exact hit
  have := card_le_card sub
  rw [card_image_of_injective _ ai,card_univ] at this
  omega

theorem strictBox
    (sm : Shorter k (Fintype.card ((E ⊕ Option I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ Option I) ⊕ D → ℕ} (hr : Proper (join g o h w) s)
    (bd : ∀ e, s e < k) (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (pick : x ∈ P none) (n : 1 ≤ Fintype.card I)
    (boxes : I → Finset ℕ) (thin : ∀ i, (boxes i).card < Fintype.card I)
    (inside : ∀ b : Option I → ℕ, (∀ i, b i ∈ P i) → b none = x →
      (∃ i, b (some i) ∉ boxes i) → ∃ y, Fits h w b y ∧ ∀ d, y d ∈ J d) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨T,sz,hT⟩ := avoidBox (P ∘ some) boxes (fun i => ports _) n thin
  apply strictPin sm nl hr bd inj large ports pick _ sz
  exact fun b hb eq compat => inside b hb eq (hT _ compat)

#print axioms avoidBox
#print axioms strictBox

end
end LECC.Ports
