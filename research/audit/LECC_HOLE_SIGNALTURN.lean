import LECC_HOLE_SIGNALTWO

/-! # Two possible choices of turn and the colours they exclude -/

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


theorem Varied.unique (vr : Varied P S) (lab : Labels l G P) (sub : S ⊆ G)
    (a' : ¬Miss P S a) (b' : ¬Miss P S b) : a = b := by
  by_contra ab
  apply vr {a,b}
  intro e he
  exact twoMem (lab.two (sub he)) (by_contra fun n => a' ⟨e,he,n⟩)
    (by_contra fun n => b' ⟨e,he,n⟩) ab

def TurnHere (l : E → U) (r : E → V) (G M K : Finset E) (J₀ : U → Finset ℕ)
    (u v : U) (a : ℕ) (D : Finset E) (X : V) :=
  Flip l r G M K u v (asks J₀ a v) D {X} ∧ Varied (pairAt l G J₀ a) (pile r G X)

namespace Kit
variable (d : Kit l r G M K J₀ u x v w a p q)
include d


theorem start (no : ¬asks J₀ a v) :
    ∃ D X, TurnHere l r G M K J₀ u v a D X ∧ Miss (pairAt l G J₀ a) (pile r G X) p := by
  obtain ⟨S,i,j,h⟩ := d.band.arm d.trio.second
  have pi : p ∉ pairAt l G J₀ a i := by
    rw [tip (h.left.symm ▸ h.tip),h.left]
    exact d.np
  have neq : pairAt l G J₀ a i ≠ pairAt l G J₀ a j :=
    fun eq => pi (by rw [eq,d.pairRoot h.right]; simp)
  obtain ⟨D,X,c,mix,k,hk,pk⟩ := h.startTurn d.band d.lab.eq neq no
  exact ⟨D,X,⟨⟨S,i,j,h,c⟩,mix⟩,k,hk,by rwa [pk]⟩

theorem finish (no : ¬asks J₀ a v) :
    ∃ D X, TurnHere l r G M K J₀ u v a D X ∧
      ∀ t, ¬Miss (pairAt l G J₀ a) (pile r G X) t → t = p ∨ t = q := by
  obtain ⟨S,i,j,h⟩ := d.band.arm d.trio.second
  have pi : p ∉ pairAt l G J₀ a i := by
    rw [tip (h.left.symm ▸ h.tip),h.left]
    exact d.np
  have neq : pairAt l G J₀ a i ≠ pairAt l G J₀ a j :=
    fun eq => pi (by rw [eq,d.pairRoot h.right]; simp)
  obtain ⟨D,X,c,mix,k,hk,pk⟩ := h.endTurn d.band d.lab.eq neq no
  refine ⟨D,X,⟨⟨S,i,j,h,c⟩,mix⟩,?_⟩
  intro t nt
  have m : t ∈ pairAt l G J₀ a k := by_contra fun n => nt ⟨k,hk,n⟩
  rwa [pk,d.pairRoot h.right,mem_insert,mem_singleton] at m

theorem forceMiss (no : ¬asks J₀ a v) (t) (nq : t ≠ q) :
    ∃ D X, TurnHere l r G M K J₀ u v a D X ∧ Miss (pairAt l G J₀ a) (pile r G X) t := by
  by_cases e : t = p
  · rw [e]
    exact d.start no
  obtain ⟨D,X,g,all⟩ := d.finish no
  exact ⟨D,X,g,by_contra fun m => (all t m).elim e nq⟩

end Kit

#print axioms Kit.forceMiss

end
end LECC.Splice

