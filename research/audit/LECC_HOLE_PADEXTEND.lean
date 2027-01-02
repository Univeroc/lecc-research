import LECC_HOLE_PADFILL

/-! # Existence of a centre chosen independently of all terminal lists -/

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
variable {A' : Finset (U ⊕ U)}
variable {c₀ : (E ⊕ (U × Fin 3)) → ℕ} {y₀ : U → ℕ}

namespace Pad

attribute [local instance 2100] sumChoice

variable {M' K' : Finset (Edge E U)}

theorem fill (z : Shape l r G) (b : Band (left l) (right r) (graph l G) M' K' (.inl u))
    (three : ∀ v ∈ G.image l, a ∈ L₀ v ∧ (L₀ v).card = 3)
    (short : ∀ v ∈ tips l G, (J₀ v).card = 2 ∧ J₀ v ⊆ L₀ v)
    (trio : Trio (tips l G) x v w) (sep : Sep a p q) (root : L₀ u = {a,p,q})
    (na : a ∉ J₀ x) (np : p ∉ J₀ v) (nq : q ∉ J₀ w) :
    Complete l r G (fun e => if l e ∈ tips l G then J₀ (l e) else L₀ (l e)) := by
  have t := Trio.make b.red.shape.three (isTip trio.first) (isTip trio.second) (isTip trio.third)
    (fun h => trio.ij (Sum.inr.inj h)) (fun h => trio.ik (Sum.inr.inj h))
    (fun h => trio.jk (Sum.inr.inj h))
  have d : Kit (left l) (right r) (graph l G) M' K' (Sum.elim L₀ J₀)
      (.inl u) (.inr x) (.inr v) (.inr w) a p q := by
    refine ⟨b,t,sep,root,?_,?_,na,np,nq⟩
    · intro g hg
      rw [tipsEq z] at hg
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
      exact (short _ hv).1
    rintro (v|v) hv <;> have hm := (coreMem.mp hv).1 <;> rw [imgLeft] at hm
    · exact three _ (inl_mem_disjSum.mp hm)
    exact (coreNotTip hv (isTip (inr_mem_disjSum.mp hm))).elim
  exact unpad d.fill (fun _ hv => (three _ hv).2) short

end Pad

def Universal (l : E → U) (r : E → V) (G : Finset E) (u : U) :=
  ∀ (L J : U → Finset ℕ) (a p q : ℕ) (x v w : U),
    (∀ v ∈ G.image l, a ∈ L v ∧ (L v).card = 3) →
    (∀ v ∈ tips l G, (J v).card = 2 ∧ J v ⊆ L v) →
    Trio (tips l G) x v w → Sep a p q → L u = {a,p,q} →
    a ∉ J x → p ∉ J v → q ∉ J w →
      Complete l r G (fun e => if l e ∈ tips l G then J (l e) else L (l e))

theorem Shape.universal (z : Shape l r G) : ∃ u ∈ G.image l, Universal l r G u := by
  obtain ⟨u,hu,M,K,b⟩ := Pad.center z
  exact ⟨u,hu,fun _ _ _ _ _ _ _ _ => Pad.fill z b⟩

#print axioms Shape.universal

end
end LECC.Splice

