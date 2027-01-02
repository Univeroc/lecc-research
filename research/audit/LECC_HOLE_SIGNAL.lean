import LECC_HOLE_ARMFILL

/-! # Three signals and two-element residual sets on left stars -/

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
variable {J₀ : U → Finset ℕ} {c' : E → ℕ}
variable {L₀ : U → Finset ℕ}


def pairAt (l : E → U) (G : Finset E) (J₀ : U → Finset ℕ) (a : ℕ) (i : E) :=
  if l i ∈ tips l G then J₀ (l i) else (J₀ (l i)).erase a

def asks (J₀ : U → Finset ℕ) (a : ℕ) (v : U) := a ∈ J₀ v

structure Kit (l : E → U) (r : E → V) (G M K : Finset E) (J₀ : U → Finset ℕ)
    (u x v w : U) (a p q : ℕ) : Prop where
  band : Band l r G M K u
  trio : Trio (tips l G) x v w
  sep : Sep a p q
  center : J₀ u = {a,p,q}
  short : ∀ v ∈ tips l G, (J₀ v).card = 2
  big : ∀ v ∈ core l G, a ∈ J₀ v ∧ (J₀ v).card = 3
  na : a ∉ J₀ x
  np : p ∉ J₀ v
  nq : q ∉ J₀ w

namespace Kit

variable (d : Kit l r G M K J₀ u x v w a p q)
include d

theorem swap : Kit l r G M K J₀ u x w v a q p :=
  ⟨d.band,d.trio.rev,⟨d.sep.2.1,d.sep.1,d.sep.2.2.symm⟩,by rw [d.center,pair_comm p q],
    d.short,d.big,d.na,d.nq,d.np⟩

omit d in
theorem tip (he : l e ∈ tips l G) : pairAt l G J₀ a e = J₀ (l e) :=
  ite_eq_left he

omit d in
theorem corePair (he : l e ∈ core l G) : pairAt l G J₀ a e = (J₀ (l e)).erase a :=
  ite_eq_right (coreNotTip he)

theorem pairRoot (he : l e = u) : pairAt l G J₀ a e = {p,q} := by
  rw [corePair (he.symm ▸ d.band.high),he,d.center,erase_insert]
  simp [d.sep.1,d.sep.2.1]

theorem lab : Labels l G (pairAt l G J₀ a) := by
  constructor
  · intro i hi
    rcases d.band.red.shape.tip_or (inImage l hi) with ht|hc
    · rw [tip ht,d.short _ ht]
    rw [corePair hc,card_erase_of_mem (d.big _ hc).1,(d.big _ hc).2]
  intro i j _ _ eq
  simp only [pairAt,eq]

omit d in
theorem keep (e : E) (_ : e ∈ G) : pairAt l G J₀ a e ⊆ J₀ (l e) := by
  unfold pairAt
  split
  · exact Subset.refl _
  exact erase_subset ..

theorem ready (g : Reserve l r G N (asks J₀ a) H₀)
    (z : Ink l r (pairAt l G J₀ a) (spare l G N) (held l G N) c)
    (fixed : ∀ i ∈ held l G N, c i = a) :
    Complete l r G (fun e => J₀ (l e)) := by
  apply g.fill z fixed (fun _ _ h => (d.big _ h).1) _ _ (keep (l := l) (G := G) (J₀ := J₀) (a := a))
  · intro e _ h
    rw [corePair h]
    exact notMem_erase a (J₀ (l e))
  intro e _ h
  rw [tip h]
  exact id

theorem fixedTip (g : Reserve l r G N (asks J₀ a) H₀) (hi : i ∈ held l G N) :
    pairAt l G J₀ a i = J₀ (l i) ∧ a ∈ pairAt l G J₀ a i ∧
      (l i = v ∨ l i = w) := by
  have ht := (heldMem.mp hi).2
  have eq := tip (J₀ := J₀) (a := a) ht
  have yes : a ∈ J₀ (l i) := g.yes hi
  exact ⟨eq,by rwa [eq],(d.trio.mem.mp ht).resolve_left (fun e => d.na (e ▸ yes))⟩

end Kit

#print axioms Kit.ready

end
end LECC.Splice

