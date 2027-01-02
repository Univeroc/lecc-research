import LECC_SCALES_FOREST

/-!
# One short star, with lists as small as its degree

The ordinary colours used at the root can occupy the last positions.
In each pair of opposite rows, reflect the ranks if needed, so that all
root incidences have large ranks. Subtract the number of missing rows
at that vertex only. The forest gluing step preserves these comparisons.
-/

open LECC.General LECC.Ranks Finset
open scoped Classical
namespace LECC.Scales
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {s : E → ℕ} {R : Finset E} {k m : ℕ}

private def idx (S : Finset ℕ) (x : ℕ) : ℕ :=
  if h : x ∈ S then (Fintype.equivFin S ⟨x,h⟩).val else 0

private theorem idx_lt (S : Finset ℕ) (x) (hx : x ∈ S) : idx S x < S.card := by
  simpa [idx,hx] using (Fintype.equivFin S ⟨x,hx⟩).isLt

private theorem idx_inj (S : Finset ℕ) (x y) (hx : x ∈ S) (hy : y ∈ S)
    (eq : idx S x = idx S y) : x = y := by
  simp only [idx,hx,hy,↓reduceDIte] at eq
  exact congrArg Subtype.val ((Fintype.equivFin S).injective (Fin.ext eq))

private theorem lastPositions (k : ℕ) (A : Finset ℕ) (ha : A ⊆ range k) :
    ∃ p : ℕ → ℕ, (∀ i < k, p i < k) ∧ (∀ i ∈ A, k - A.card ≤ p i) ∧
      ∀ i < k, ∀ j < k, p i = p j → i = j := by
  let B := range k \ A
  let p (i : ℕ) := if i ∈ A then k - A.card + idx A i else idx B i
  have hb : B.card = k - A.card := by rw [show B = _ from rfl,card_sdiff_of_subset ha,card_range]
  have ac : A.card ≤ k := by simpa using card_le_card ha
  have low (i) (hi : i < k) (no : i ∉ A) : idx B i < k - A.card := by
    rw [← hb]
    exact idx_lt B i (mem_sdiff.mpr ⟨mem_range.mpr hi,no⟩)
  refine ⟨p,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ∈ A
    · have := idx_lt A i h
      simp only [p,h,↓reduceIte]
      omega
    have := low i hi h
    simp only [p,h,↓reduceIte]
    omega
  · intro i hi
    simp [p,hi]
  intro i hi j hj h
  by_cases ai : i ∈ A <;> by_cases aj : j ∈ A <;> simp only [p,ai,aj,↓reduceIte] at h
  · exact idx_inj A i j ai aj (Nat.add_left_cancel h)
  · have := low j hj aj
    omega
  · have := low i hi ai
    omega
  · exact idx_inj B i j (mem_sdiff.mpr ⟨mem_range.mpr hi,ai⟩)
      (mem_sdiff.mpr ⟨mem_range.mpr hj,aj⟩) h

def rootDegree [Fintype E] (g : E → Sym2 V) (p : V) :=
  (univ.filter fun e => p ∈ g e).card

theorem rootRows [Fintype E] (p : V) (hr : Proper g s) (bd : ∀ e, s e < k) :
    ∃ t : E → ℕ, Proper g t ∧ (∀ e, t e < k) ∧
      ∀ e, p ∈ g e → k - rootDegree g p ≤ t e := by
  let S := univ.filter fun e => p ∈ g e
  let A := S.image s
  have ha : A ⊆ range k := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (bd e)
  have ca : A.card ≤ rootDegree g p := card_image_le
  obtain ⟨f,hf,high,hi⟩ := lastPositions k A ha
  refine ⟨fun e => f (s e),fun e j h eq => hr e j h (hi _ (bd e) _ (bd j) eq),
    fun e => hf _ (bd e),?_⟩
  intro e he
  have hh := high (s e) (mem_image_of_mem s (show e ∈ S from mem_filter.mpr ⟨mem_univ _,he⟩))
  exact (Nat.sub_le_sub_left ca _).trans hh

theorem raiseAt [Finite E] (p : V) (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g s)
    (bd : ∀ e, s e < k) (high : ∀ e, p ∈ g e → m ≤ s e) :
    ∃ a, Distinct g a ∧ Complement g k a ∧ ∀ e, p ∈ g e → m ≤ a p e := by
  obtain ⟨r,dis,comp,rp⟩ := pairRanks nl hr bd
  let turn (e : E) := ∃ f, p ∈ g f ∧ r p f < m ∧ rowPair k (s f) = rowPair k (s e)
  let a (v : V) (e : E) := if turn e then k - 1 - r v e else r v e
  have lt (v : V) (e) (hv : v ∈ g e) : r v e < k := by
    have := comp e v _ (Sym2.other_spec hv).symm
    omega
  have same (v : V) (e) (hv : v ∈ g e) : rowPair k (a v e) = rowPair k (s e) := by
    have h := lt v e hv
    rw [← rp v e]
    unfold rowPair a
    split <;> omega
  refine ⟨a,?_,?_,?_⟩
  · intro v e f he hf nef eq
    have hh : rowPair k (s e) = rowPair k (s f) :=
      (same v e he).symm.trans ((congrArg (rowPair k) eq).trans (same v f hf))
    have tt : turn e ↔ turn f := by unfold turn; rw [hh]
    have x := lt v e he
    have y := lt v f hf
    have z := dis v e f he hf nef
    unfold a at eq
    rw [tt] at eq
    split at eq <;> omega
  · intro e u v he
    have := comp e u v he
    unfold a
    split <;> omega
  intro e he
  have b := bd e
  have se := high e he
  have er := lt p e he
  have ep := rp p e
  unfold a
  split
  · rename_i t
    obtain ⟨f,hf,small,ef⟩ := t
    have sf := high f hf
    have fp := rp p f
    have b' := bd f
    have fr := lt p f hf
    have id : s f = s e := by
      unfold rowPair at ef ep fp
      omega
    have eq : f = e := by
      by_contra ne
      exact hr _ _ ⟨ne,p,hf,he⟩ id
    subst f
    unfold rowPair at ep
    omega
  · rename_i nt
    exact le_of_not_gt fun hh => nt ⟨e,he,hh,rfl⟩

def Budget (g : E → Sym2 V) (L : E → Finset ℕ) (a : V → E → ℕ) :=
  ∀ e u v, g e = s(u,v) → a u e + a v e < (L e).card

theorem rootBudget [Fintype E] (p : V) (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g s) (bd : ∀ e, s e < k)
    (short : ∀ e, p ∈ g e → rootDegree g p ≤ (L e).card)
    (long : ∀ e, p ∉ g e → k ≤ (L e).card) :
    ∃ a, Distinct g a ∧ Budget g L a := by
  obtain ⟨t,ht,bt,hi⟩ := rootRows p hr bd
  obtain ⟨r,dis,comp,high⟩ := raiseAt p nl ht bt hi
  let a (v : V) (e : E) := if v = p then r v e - (k - rootDegree g p) else r v e
  refine ⟨a,?_,?_⟩
  · intro v e f he hf ne
    by_cases eq : v = p
    · subst v
      have := high e he
      have := high f hf
      have := dis p e f he hf ne
      simp only [a,↓reduceIte]
      omega
    simpa [a,eq] using dis v e f he hf ne
  intro e u v he
  have hx := comp e u v he
  by_cases hp : p ∈ g e
  · have hs := short e hp
    have hh := high e hp
    rw [he,Sym2.mem_iff] at hp
    rcases hp with hu|hv
    · subst u
      have aa : a p e = r p e - (k - rootDegree g p) := by simp [a]
      have ab : a v e ≤ r v e := by unfold a; split <;> omega
      rw [aa]
      omega
    · subst v
      have aa : a p e = r p e - (k - rootDegree g p) := by simp [a]
      have ab : a u e ≤ r u e := by unfold a; split <;> omega
      rw [aa]
      omega
  have hn := long e hp
  unfold a
  split_ifs <;> omega

theorem shortForest [Fintype E] (p : V) (nl : ∀ e, ¬ (g e).IsDiag)
    (hr : Proper g s) (bd : ∀ e, s e < k)
    (short : ∀ e, p ∈ g e → rootDegree g p ≤ (L e).card)
    (long : ∀ e, p ∉ g e → k ≤ (L e).card)
    (leaf : LeafProperty g R) (split : ∀ e, e ∉ R → SplitAt g L e) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨a,dis,bu⟩ := rootBudget p nl hr bd short long
  obtain ⟨h,ord,lv⟩ := glue a leaf
  let _ := Fintype.ofFinite (Comparison g a)
  apply fromBudget dis ord _ bu
  intro e u v he
  by_cases hr' : e ∈ R
  · exact Or.inl (lv e hr' u v he)
  exact Or.inr (split e hr')

#print axioms rootRows
#print axioms raiseAt
#print axioms rootBudget
#print axioms shortForest
end
end LECC.Scales
