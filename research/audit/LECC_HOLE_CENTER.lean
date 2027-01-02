import LECC_HOLE_TRIMPAINT
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

/-! # A three-terminal shore and its neighbourhood count -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}


structure Shape (l : E → U) (r : E → V) (G : Finset E) : Prop where
  left : ∀ u ∈ G.image l, (pile l G u).card = 2 ∨ (pile l G u).card = 3
  right : ∀ v ∈ G.image r, (pile r G v).card = 3
  three : (tips l G).card = 3
  conn : ∀ A ⊆ G.image l, A.Nonempty →
    (∀ ⦃i j⦄, i ∈ G → j ∈ G → l i ∈ A → r i = r j → l j ∈ A) → A = G.image l

def core (l : E → U) (G : Finset E) :=
  (G.image l).filter fun u => (pile l G u).card = 3

def near (l : E → U) (r : E → V) (G : Finset E) (A : Finset U) :=
  (G.filter fun e => l e ∈ A).image r

theorem nearMem : X ∈ near l r G A ↔ ∃ i ∈ G, l i ∈ A ∧ r i = X := by
  simp only [near,mem_image,mem_filter]
  exact ⟨fun ⟨i,⟨g,h⟩,eq⟩ => ⟨i,g,h,eq⟩,fun ⟨i,g,h,eq⟩ => ⟨i,⟨g,h⟩,eq⟩⟩

theorem nearFull (l : E → U) (r : E → V) (G : Finset E) :
    near l r G (G.image l) = G.image r := by
  rw [near,filter_eq_self.mpr (fun i hi => inImage l hi)]

theorem nearUnion (l : E → U) (r : E → V) (G : Finset E) (A B : Finset U) :
    near l r G (A ∪ B) = near l r G A ∪ near l r G B := by
  ext v
  simp only [mem_union,nearMem]
  grind

theorem nearMono (l : E → U) (r : E → V) (G : Finset E) (ab : A ⊆ B) :
    near l r G A ⊆ near l r G B := by
  intro v hv
  obtain ⟨i,hi,li,eq⟩ := nearMem.mp hv
  exact nearMem.mpr ⟨i,hi,ab li,eq⟩

theorem tipMem : u ∈ tips l G ↔ u ∈ G.image l ∧ (pile l G u).card = 2 := mem_filter
theorem coreMem : u ∈ core l G ↔ u ∈ G.image l ∧ (pile l G u).card = 3 := mem_filter

theorem Shape.tip_or (z : Shape l r G) (hu : u ∈ G.image l) : u ∈ tips l G ∨ u ∈ core l G :=
  (z.left u hu).imp (fun c => tipMem.mpr ⟨hu,c⟩) (fun c => coreMem.mpr ⟨hu,c⟩)

theorem coreNotTip (hu : u ∈ core l G) : u ∉ tips l G := by
  intro ht
  have h := (coreMem.mp hu).2
  have t := (tipMem.mp ht).2
  omega

theorem Shape.leftCount (z : Shape l r G) (sub : A ⊆ G.image l) :
    (G.filter fun e => l e ∈ A).card =
    (A ∩ core l G).card * 3 + (A ∩ tips l G).card * 2 := by
  have first := pileCount l G (A ∩ core l G) 3 (fun _ h => (coreMem.mp (mem_inter.mp h).2).2)
  have last := pileCount l G (A ∩ tips l G) 2 (fun _ h => (tipMem.mp (mem_inter.mp h).2).2)
  rw [← first,← last,← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_filter,mem_union,mem_inter]
    have h : l e ∈ A → l e ∈ tips l G ∨ l e ∈ core l G := fun h => z.tip_or (sub h)
    grind
  exact disjoint_left.mpr fun _ he hf =>
    coreNotTip (mem_inter.mp (mem_filter.mp he).2).2 (mem_inter.mp (mem_filter.mp hf).2).2

theorem Shape.sizes (z : Shape l r G) :
    G.card = (G.image r).card * 3 ∧ (G.image r).card = (core l G).card + 2 ∧
      (G.image l).card = (G.image r).card + 1 := by
  have a := z.leftCount (Subset.refl _)
  have b := pileCount r G (G.image r) 3 z.right
  have cs : core l G ⊆ G.image l := filter_subset ..
  have ts : tips l G ⊆ G.image l := filter_subset ..
  have eq : core l G ∪ tips l G = G.image l :=
    Subset.antisymm (union_subset cs ts) fun _ h => mem_union.mpr (z.tip_or h).symm
  have ct := card_union_of_disjoint (show Disjoint (core l G) (tips l G) from
    disjoint_left.mpr fun _ h => coreNotTip h)
  rw [eq,z.three] at ct
  rw [filter_eq_self.mpr (fun _ h => inImage l h),inter_eq_right.mpr cs,
    inter_eq_right.mpr ts,z.three] at a
  rw [filter_eq_self.mpr (fun _ h => inImage r h)] at b
  omega

#print axioms Shape.sizes

end
end LECC.Splice

