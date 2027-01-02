import LECC_HOLE_ARMFLIP

/-! # Two simultaneous changes along distinct arms -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}
variable {H₁ H₂ : Finset V} {R R' : Prop}
variable {H₀ : Finset V} {Q : U → Prop}


structure Toggles (l : E → U) (r : E → V) (G M K : Finset E) (u : U)
    (Q : U → Prop) (D : Finset E) (H : Finset V) : Prop where
  sub : D ⊆ K
  pool : H ⊆ K.image r
  two : (pile l D u).card = 2
  tip : ∀ e ∈ K, l e ∈ tips l G → (e ∈ D ↔ Q (l e))
  inner : Stable l (K \ endsAt l G K u) D
  side : ∀ ⦃e f⦄, e ∈ K → f ∈ K → r e = r f → r e ∉ H → (e ∈ D ↔ f ∈ D)
  high : ∀ ⦃e⦄, e ∈ K → r e ∈ H → (e ∈ D ↔ e ∈ M)

theorem Flip.both (d : Band l r G M K u) (t : Trio (tips l G) x v w) (no : ¬Q x)
    (a' : Flip l r G M K u v (Q v) D H₁) (b' : Flip l r G M K u w (Q w) F H₂) :
    Toggles l r G M K u Q (D ∪ F) (H₁ ∪ H₂) := by
  obtain ⟨df,_,dh⟩ := a'.separate d b' t.jk
  have fh := (b'.separate d a' t.jk.symm).2.2
  refine ⟨union_subset a'.sub b'.sub,union_subset a'.pool b'.pool,?_,?_,?_,?_,?_⟩
  · have same : pile l (D ∪ F) u = pile l D u ∪ pile l F u := filter_union ..
    rw [same,card_union_of_disjoint (show Disjoint (pile l D u) (pile l F u) from df.mono (filter_subset ..) (filter_subset ..)),
      a'.one d,b'.one d]
  · intro e he ht
    rw [mem_union,a'.tip d _ he ht,b'.tip d _ he ht]
    have h := t.mem.mp ht
    grind
  · intro i j hi hj eq
    rw [mem_union,mem_union,a'.inner d hi hj eq,b'.inner d hi hj eq]
  · intro i j hi hj eq nh
    obtain ⟨n₁,n₂⟩ := not_or.mp (mt mem_union.mpr nh)
    rw [mem_union,mem_union,a'.side d hi hj eq n₁,b'.side d hi hj eq n₂]
  intro e he h
  rw [mem_union]
  rcases mem_union.mp h with n|n
  · have nf : e ∉ F := fun f => disjoint_left.mp fh (inImage r f) n
    simp only [nf,or_false,a'.high d he n]
  have nd : e ∉ D := fun f => disjoint_left.mp dh (inImage r f) n
  simp only [nd,false_or,b'.high d he n]

def toggle (M K D : Finset E) := K.filter fun i => ¬(i ∈ D ↔ i ∈ M)
theorem toggleMem : i ∈ toggle M K D ↔ i ∈ K ∧ ¬(i ∈ D ↔ i ∈ M) := mem_filter

theorem toggleOne (l : E → U) (u : U) (pair : (pile l K u).card = 2)
    (red : (pile l M u).card = 1) (sub : M ⊆ K)
    (same : ∀ i ∈ K, ∀ j ∈ K, l i = u → l j = u → (i ∈ D ↔ j ∈ D)) :
    (pile l (toggle M K D) u).card = 1 := by
  obtain ⟨i,j,ne,p⟩ := card_eq_two.mp pair
  have si : i ∈ pile l K u := by simp [p]
  have sj : j ∈ pile l K u := by simp [p]
  obtain ⟨ki,iu⟩ := atPile.mp si
  obtain ⟨kj,ju⟩ := atPile.mp sj
  have opp := splitTwo l sub ki kj ne (iu.trans ju.symm) (by rwa [iu]) (by rwa [iu])
  have eq := same i ki j kj iu ju
  rw [card_eq_one]
  by_cases mi : i ∈ D ↔ i ∈ M
  · refine ⟨j,?_⟩
    ext e
    have cases (h : e ∈ K) (eu : l e = u) : e = i ∨ e = j := by
      have m := atPile.mpr ⟨h,eu⟩
      simpa [p] using m
    rw [atPile,toggleMem,mem_singleton]
    grind
  refine ⟨i,?_⟩
  ext e
  have cases (h : e ∈ K) (eu : l e = u) : e = i ∨ e = j := by
    have m := atPile.mpr ⟨h,eu⟩
    simpa [p] using m
  rw [atPile,toggleMem,mem_singleton]
  grind

#print axioms Flip.both

end
end LECC.Splice

