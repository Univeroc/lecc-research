import LECC_HOLE_SIGNALONE

/-! # Every allowed assignment extends at a full centre -/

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

namespace Kit
variable (d : Kit l r G M K J₀ u x v w a p q)
include d

theorem noAsk (nv : ¬asks J₀ a v) (nw : ¬asks J₀ a w) :
    Complete l r G (fun e => J₀ (l e)) := by
  obtain ⟨D,X,F,Y,⟨g,vx⟩,⟨h,vy⟩,miss⟩ := d.pickPair nv nw
  have plan := (g.both d.band d.trio d.na h).plan d.band
  have xy : X ≠ Y := fun eq =>
    disjoint_left.mp (g.separate d.band h d.trio.jk).2.1 (mem_singleton_self _) (mem_singleton.mpr eq)
  have none (z) (hz : z ∈ tips l G) : ¬asks J₀ a z := by
    rcases d.trio.mem.mp hz with hx|hv|hw
    · rw [hx]; exact d.na
    · rw [hv]; exact nv
    rw [hw]; exact nw
  have sub : Reserve l r G (toggle M K (D ∪ F)) (asks J₀ a) {X,Y} := by
    simpa only [singleton_union] using plan.reserve
  apply sub.twoHigh xy d.lab none vx vy miss (a := a) (fun _ _ hv => (d.big _ hv).1)
    _ (keep (l := l) (G := G) (J₀ := J₀) (a := a))
  intro e ge
  rcases d.band.red.shape.tip_or (inImage l ge) with ht|hc
  · rw [tip ht]
    exact none _ ht
  rw [corePair hc]
  exact notMem_erase a (J₀ (l e))

theorem fill : Complete l r G (fun e => J₀ (l e)) := by
  by_cases v' : asks J₀ a v
  · by_cases w' : asks J₀ a w
    · exact d.bothAsk v' w'
    exact d.swap.oneAsk w' v'
  by_cases w' : asks J₀ a w
  · exact d.oneAsk v' w'
  exact d.noAsk v' w'

end Kit

#print axioms Kit.noAsk
#print axioms Kit.fill

end
end LECC.Splice

