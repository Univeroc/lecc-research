import LECC_STAR_PORTS

/-!
# Different filler colours at different ports

Every feasible word of the auxiliary star that agrees where it uses an
original colour must be accepted by the deleted side. The use of a
system of distinct representatives is confined to that auxiliary star.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Ports
noncomputable section
variable {V W E D I : Type} {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W}
  {w : I → W} {L : E → Finset ℕ} {P T : I → Finset ℕ} {J : D → Finset ℕ}
  {k : ℕ}

def Compatible (P T : I → Finset ℕ) (x : I → ℕ) :=
  ∃ a : I → ℕ, Function.Injective a ∧ ∀ i, a i ∈ T i ∧ (a i ∈ P i → a i = x i)

def Lifts (h : D → Sym2 W) (w : I → W) (P : I → Finset ℕ) (J : D → Finset ℕ)
    (T : I → Finset ℕ) :=
  ∀ x : I → ℕ, (∀ i, x i ∈ P i) → Compatible P T x →
    ∃ y : D → ℕ, Fits h w x y ∧ ∀ d, y d ∈ J d

variable [Fintype E] [Fintype I]

theorem fromStar (inside : Lifts h w P J T)
    (cap : ∀ i, (outerEdges g o (o i)).card ≤ (P i).card)
    {a : E ⊕ I → ℕ} (ha : Proper (star g o) a)
    (listed : ∀ e, a e ∈ Sum.elim L T e) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨safe,inj⟩ := properStar.mp ha
  let U := univ.filter fun i => a (.inr i) ∉ P i
  obtain ⟨b,sb,eq,keep,ok⟩ := repair safe P cap U
  have old (i) (hx : a (.inr i) ∈ P i) : b (.inr i) = a (.inr i) :=
    keep i (fun hi => (mem_filter.mp hi).2 hx)
  have cp : Compatible P T (fun i => b (.inr i)) :=
    ⟨_,inj,fun i => ⟨listed (.inr i),fun hi => (old i hi).symm⟩⟩
  have inP (i) : b (.inr i) ∈ P i := by
    by_cases hi : a (.inr i) ∈ P i
    · rw [old i hi]
      exact hi
    exact ok i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  obtain ⟨y,fit,inJ⟩ := inside _ inP cp
  refine ⟨Sum.elim b y,properJoin sb fit,?_⟩
  rintro ((e|i)|d)
  · change b (.inl e) ∈ L e
    rw [eq]
    exact listed (.inl e)
  · exact inP i
  exact inJ d

theorem strictVary [Fintype D] [Nonempty D]
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s) (bd : ∀ e, s e < k)
    (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (inside : Lifts h w P J T) (size : ∀ i, k ≤ (T i).card) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  have fewer : Fintype.card (E ⊕ I) < Fintype.card ((E ⊕ I) ⊕ D) := by
    simp only [Fintype.card_sum]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have hstar := ordinaryStar hr inj
  have bstar (e : E ⊕ I) : s (.inl e) < k := bd _
  have big : ∀ e, k ≤ (Sum.elim L T e).card := by
    rintro (e|i)
    · exact large e
    exact size i
  obtain ⟨a,ha,listed⟩ := smaller _ _ fewer _ (loopFree o nl) _ hstar bstar _ big
  exact fromStar inside (fun i => (outsideBound (properStar.mp hstar).1 bstar _).trans
    (ports i)) ha listed

#print axioms fromStar
#print axioms strictVary
end
end LECC.Ports
