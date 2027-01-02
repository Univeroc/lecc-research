import LECC_HOLE_FORK
import Mathlib.Data.Fintype.Sum

/-!
# One ordinary row removed at a mixed vertex

The budget marks ordinary row incidences at vertices with unequal lists.
Moving all arms with one list to a new vertex and routing all but one
of their rows through a uniform connector saves one marked incidence.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {s c : E → ℕ} {u v : V} {P : Finset ℕ} {e f i j : E} {k : ℕ} {X : Finset ℕ}

def Covers (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ)
    (B : Finset (V × ℕ)) : Prop :=
  ∀ u i j, u ∈ g i → u ∈ g j → L i ≠ L j → (u,s i) ∈ B

theorem marked [Fintype E] (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ) :
    ∃ B, Covers g L s B := by
  refine ⟨univ.biUnion fun i => (g i).toFinset.image (fun u => (u,s i)),?_⟩
  intro u i _ hi _ _
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
    ⟨u,Sym2.mem_toFinset.mpr hi,rfl⟩⟩

def Group (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ) (u : V)
    (P : Finset ℕ) (r : ℕ) : Prop :=
  ∃ i, u ∈ g i ∧ L i = P ∧ s i = r

def home (u : V) (P A : Finset ℕ) (v : V) : V ⊕ Bool :=
  if v = u ∧ A = P then .inr true else .inl v

def net (g : E → Sym2 V) (L : E → Finset ℕ) (s : E → ℕ) (u : V)
    (P X : Finset ℕ) : E ⊕ ↥X → Sym2 (V ⊕ Bool)
  | .inl i => (g i).map (home u P (L i))
  | .inr r => s(.inr false, if Group g L s u P r.val then .inl u else .inr true)

def labels (L : E → Finset ℕ) (P X : Finset ℕ) : E ⊕ ↥X → Finset ℕ
  | .inl i => L i
  | .inr _ => P

def row (s : E → ℕ) (X : Finset ℕ) : E ⊕ ↥X → ℕ
  | .inl i => s i
  | .inr r => r.val

theorem leftMem :
    Sum.inl v ∈ net g L s u P X (.inl i) ↔ v ∈ g i ∧ ¬(v = u ∧ L i = P) := by
  simp only [net]
  generalize g i = z
  induction z using Sym2.inductionOn with
  | _ x y =>
    by_cases a : x = u ∧ L i = P <;> by_cases b : y = u ∧ L i = P <;>
      simp [home,Sym2.mem_iff,a,b] <;> grind

theorem rightMem {b : Bool} :
    Sum.inr b ∈ net g L s u P X (.inl i) ↔ b = true ∧ u ∈ g i ∧ L i = P := by
  simp only [net]
  generalize g i = z
  induction z using Sym2.inductionOn with
  | _ x y =>
    by_cases a : x = u ∧ L i = P <;> by_cases d : y = u ∧ L i = P <;>
      simp [home,Sym2.mem_iff,a,d] <;> grind

theorem linkLeft {r : ↥X} :
    Sum.inl v ∈ net g L s u P X (.inr r) ↔ v = u ∧ Group g L s u P r.val := by
  by_cases h : Group g L s u P r.val <;> simp [net,h,Sym2.mem_iff]

theorem linkRight {r : ↥X} :
    Sum.inr true ∈ net g L s u P X (.inr r) ↔ ¬ Group g L s u P r.val := by
  by_cases h : Group g L s u P r.val <;> simp [net,h,Sym2.mem_iff]

theorem center (r : ↥X) : Sum.inr false ∈ net g L s u P X (.inr r) := by
  simp [net,Sym2.mem_iff]

theorem noLoops (h : ∀ i, ¬(g i).IsDiag) :
    ∀ i, ¬(net g L s u P X i).IsDiag := by
  rintro (i | r)
  · have hi := h i
    simp only [net]
    generalize g i = z at *
    induction z using Sym2.inductionOn with
    | _ x y =>
      simp only [Sym2.mk_isDiag_iff] at hi
      by_cases a : x = u ∧ L i = P <;> by_cases d : y = u ∧ L i = P <;>
        simp [home,a,d,Sym2.mk_isDiag_iff] <;> grind
  · by_cases a : Group g L s u P r.val <;> simp [net,a,Sym2.mk_isDiag_iff]

theorem atOld {a : E ⊕ ↥X} (h : Sum.inl v ∈ net g L s u P X a) :
    ∃ i, v ∈ g i ∧ L i = labels L P X a ∧ s i = row s X a := by
  cases a with
  | inl i => exact ⟨i,(leftMem.mp h).1,rfl,rfl⟩
  | inr r =>
    obtain ⟨rfl,i,hi,li,si⟩ := linkLeft.mp h
    exact ⟨i,hi,li,si⟩

theorem atFresh {a : E ⊕ ↥X} {b : Bool} (h : Sum.inr b ∈ net g L s u P X a) :
    labels L P X a = P := by
  cases a with
  | inl i => exact (rightMem.mp h).2.2
  | inr _ => rfl

theorem ordinary (ok : Proper g s) :
    Proper (net g L s u P X) (row s X) := by
  have cross (i : E) (r : ↥X) (z : V ⊕ Bool)
      (hi : z ∈ net g L s u P X (.inl i)) (hr : z ∈ net g L s u P X (.inr r)) :
      s i ≠ r.val := by
    intro eq
    cases z with
    | inl v =>
      obtain ⟨rfl,j,hj,hL,hs⟩ := linkLeft.mp hr
      obtain ⟨vi,ng⟩ := leftMem.mp hi
      have ij : i ≠ j := by rintro rfl; exact ng ⟨rfl,hL⟩
      exact ok i j ⟨ij,v,vi,hj⟩ (eq.trans hs.symm)
    | inr b =>
      obtain ⟨rfl,ui,li⟩ := rightMem.mp hi
      exact linkRight.mp hr ⟨i,ui,li,eq⟩
  rintro (i | r) (j | t) ⟨ne,z,hi,hj⟩ eq
  · apply ok i j _ eq
    refine ⟨fun h => ne (congrArg Sum.inl h),?_⟩
    cases z with
    | inl v => exact ⟨v,(leftMem.mp hi).1,(leftMem.mp hj).1⟩
    | inr _ => exact ⟨u,(rightMem.mp hi).2.1,(rightMem.mp hj).2.1⟩
  · exact cross i t z hi hj eq
  · exact cross j r z hj hi eq.symm
  · exact ne (congrArg Sum.inr (Subtype.ext eq))

def rest (s : E → ℕ) (k : ℕ) (e : E) := (range k).erase (s e)

theorem outside (ue : u ∈ g e) (pe : L e = P) (ok : Proper g s)
    {a : E ⊕ ↥(rest s k e)} (ha : Sum.inl u ∈ net g L s u P (rest s k e) a) :
    row s (rest s k e) a ≠ s e := by
  cases a with
  | inl i =>
    obtain ⟨ui,ng⟩ := leftMem.mp ha
    exact ok i e ⟨fun eq => ng ⟨rfl,eq.symm ▸ pe⟩,u,ui,ue⟩
  | inr r => exact (mem_erase.mp r.property).1

theorem fewer {B : Finset (V × ℕ)} (cov : Covers g L s B) (ok : Proper g s)
    (ue : u ∈ g e) (uf : u ∈ g f) (diff : L e ≠ L f) (k : ℕ) :
    ∃ B', B'.card < B.card ∧
      Covers (net g L s u (L e) (rest s k e)) (labels L (L e) (rest s k e))
        (row s (rest s k e)) B' := by
  let map : V × ℕ → (V ⊕ Bool) × ℕ := fun z => (.inl z.1,z.2)
  refine ⟨(B.erase (u,s e)).image map,
    lt_of_le_of_lt card_image_le (card_erase_lt_of_mem (cov u e f ue uf diff)),?_⟩
  rintro (v | b) i j vi vj different
  · obtain ⟨x,hx,lx,sx⟩ := atOld vi
    obtain ⟨y,hy,ly,_⟩ := atOld vj
    have nd : L x ≠ L y := fun eq => different (lx.symm.trans (eq.trans ly))
    refine mem_image.mpr ⟨(v,s x),mem_erase.mpr ⟨?_,cov v x y hx hy nd⟩,?_⟩
    · intro eq
      have vu : v = u := congrArg Prod.fst eq
      subst v
      exact outside ue rfl ok vi (sx.symm.trans (congrArg Prod.snd eq))
    · simp [map,sx]
  · exact False.elim (different ((atFresh vi).trans (atFresh vj).symm))

#print axioms noLoops
#print axioms ordinary
#print axioms fewer

end
end LECC.Hole.Junction
