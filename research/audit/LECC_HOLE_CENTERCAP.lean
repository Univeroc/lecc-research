import LECC_HOLE_CENTER

/-! # Strict expansion away from the boundary and the common centre -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}


theorem Shape.expand (z : Shape l r G) (sub : A ⊆ G.image l) (h : A.Nonempty) :
    (A ∩ core l G).card + 1 ≤ (near l r G A).card := by
  by_contra no
  have le : (G.filter fun e => l e ∈ A) ⊆ (G.filter fun e => r e ∈ near l r G A) := by
    intro i hi
    obtain ⟨gi,ai⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨gi,nearMem.mpr ⟨i,gi,ai,rfl⟩⟩
  have ca := z.leftCount sub
  have cr := pileCount r G (near l r G A) 3 (fun v hv => by
    obtain ⟨e,he,_,rfl⟩ := nearMem.mp hv
    exact z.right _ (inImage r he))
  have eq := eq_of_subset_of_card_le le (by omega)
  have full := z.conn A sub h (by
    intro i j hi hj li ij
    have m := nearMem.mpr (show ∃ e ∈ G, l e ∈ A ∧ r e = r j from ⟨i,hi,li,ij⟩)
    have jg : j ∈ G.filter fun e => l e ∈ A := by rw [eq]; exact mem_filter.mpr ⟨hj,m⟩
    exact (mem_filter.mp jg).2)
  rw [full,nearFull,inter_eq_right.mpr (show core l G ⊆ G.image l from filter_subset ..),
    z.sizes.2.1] at no
  omega

def Tight (l : E → U) (r : E → V) (G : Finset E) (A : Finset U) :=
  A ⊆ G.image l ∧ (near l r G A).card ≤ (A ∩ core l G).card + 1

theorem Tight.merge (a : Tight l r G A) (b : Tight l r G B) (z : Shape l r G)
    (h : X ∈ near l r G A) (k : X ∈ near l r G B) : Tight l r G (A ∪ B) := by
  have cr : ((A ∪ B) ∩ core l G).card + ((A ∩ B) ∩ core l G).card =
      (A ∩ core l G).card + (B ∩ core l G).card := by
    have first : (A ∪ B) ∩ core l G = (A ∩ core l G) ∪ (B ∩ core l G) := by
      ext u; simp only [mem_union,mem_inter]; grind
    have last : (A ∩ B) ∩ core l G = (A ∩ core l G) ∩ (B ∩ core l G) := by
      ext u; simp only [mem_inter]; grind
    rw [first,last,card_union_add_card_inter]
  have mid : ((A ∩ B) ∩ core l G).card + 1 ≤ (near l r G A ∩ near l r G B).card := by
    rcases (A ∩ B).eq_empty_or_nonempty with he|hne
    · rw [he,empty_inter,card_empty]
      exact card_pos.mpr ⟨X,mem_inter.mpr ⟨h,k⟩⟩
    have le := z.expand (inter_subset_left.trans a.1) hne
    exact le.trans (card_le_card (subset_inter (nearMono _ _ _ inter_subset_left)
      (nearMono _ _ _ inter_subset_right)))
  have su := card_union_add_card_inter (near l r G A) (near l r G B)
  refine ⟨union_subset a.1 b.1,?_⟩
  rw [nearUnion]
  have al := a.2
  have bl := b.2
  omega

def Centre (l : E → U) (r : E → V) (G : Finset E) (u : U) :=
  u ∈ G.image l ∧ ∀ A ⊆ G.image l, u ∈ A → (A ∩ core l G).card + 2 ≤ (near l r G A).card

theorem Shape.centre (z : Shape l r G) : ∃ u, Centre l r G u := by
  by_contra no
  have covers (u) (hu : u ∈ G.image l) : ∃ A, u ∈ A ∧ Tight l r G A := by
    by_contra n
    apply no
    refine ⟨u,hu,?_⟩
    intro A sub au
    by_contra bad
    exact n ⟨A,au,sub,by omega⟩
  let Q := (G.image l).powerset.filter fun A => A.Nonempty ∧ Tight l r G A
  have inQ {A : Finset U} (n : A.Nonempty) (t : Tight l r G A) : A ∈ Q :=
    mem_filter.mpr ⟨mem_powerset.mpr t.1,n,t⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (tips l G).card by rw [z.three]; decide)
  obtain ⟨L,lu,tl⟩ := covers u (tipMem.mp hu).1
  obtain ⟨A,aq,maxA⟩ := exists_max_image Q Finset.card ⟨L,inQ ⟨u,lu⟩ tl⟩
  obtain ⟨an,a⟩ := (mem_filter.mp aq).2
  have eq := z.conn A a.1 an (by
    intro i j hi hj ai ij
    obtain ⟨B,bj,b⟩ := covers _ (inImage l hj)
    have t := a.merge b z (nearMem.mpr ⟨i,hi,ai,ij⟩) (nearMem.mpr ⟨j,hj,bj,rfl⟩)
    have m := maxA _ (inQ ⟨l i,mem_union_left _ ai⟩ t)
    have eq := eq_of_subset_of_card_le subset_union_left m
    rw [eq]
    exact mem_union_right _ bj)
  have short := a.2
  rw [eq,nearFull,inter_eq_right.mpr (show core l G ⊆ G.image l from filter_subset ..),
    z.sizes.2.1] at short
  omega

#print axioms Shape.centre

end
end LECC.Splice

