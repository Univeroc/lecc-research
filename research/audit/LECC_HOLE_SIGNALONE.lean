import LECC_HOLE_SIGNALTURN

/-! # Exactly one terminal uses the common colour -/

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

theorem oneAsk (nv : ¬asks J₀ a v) (yw : asks J₀ a w) :
    Complete l r G (fun e => J₀ (l e)) := by
  obtain ⟨F,f⟩ := d.swap.whole yw
  have cw := d.short _ d.trio.third
  obtain ⟨t,ta,wt⟩ := restPair cw yw
  have tq : t ≠ q := fun eq => d.nq (by rw [wt,eq]; simp)
  obtain ⟨D,X,⟨g,mix⟩,miss⟩ := d.forceMiss nv t tq
  have h := (g.both d.band d.trio d.na f).plan d.band
  rw [union_empty] at h
  let N := toggle M K (D ∪ F)
  have z : Reserve l r G N (asks J₀ a) {X} := h.reserve
  obtain ⟨i,hi,iw⟩ := z.tip d.trio.third yw
  obtain ⟨pi,ai,_⟩ := d.fixedTip z hi
  have same : held l G N = {i} := by
    ext e
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hi⟩
    intro he
    have ev : l e ≠ v := fun eq => nv (eq ▸ z.yes he)
    have ew := (d.fixedTip z he).2.2.resolve_left ev
    exact z.one (heldMem.mp he).1 (heldMem.mp hi).1 (ew.trans iw.symm)
  have test (b) (bi : b ∈ pairAt l G J₀ a i) (ne : b ≠ a) :
      Miss (pairAt l G J₀ a) (pile r G X) b := by
    rw [pi,iw,wt,mem_insert,mem_singleton] at bi
    rwa [bi.resolve_left ne]
  obtain ⟨c,hc,ci⟩ := z.oneHigh d.lab same ai mix test
  exact d.ready z hc (fun e he => by rw [same,mem_singleton] at he; rwa [he])

theorem pickPair (nv : ¬asks J₀ a v) (nw : ¬asks J₀ a w) :
    ∃ D X F Y, TurnHere l r G M K J₀ u v a D X ∧ TurnHere l r G M K J₀ u w a F Y ∧
      ∀ t, Miss (pairAt l G J₀ a) (pile r G X) t ∨ Miss (pairAt l G J₀ a) (pile r G Y) t := by
  obtain ⟨D,X,g,all⟩ := d.finish nv
  obtain ⟨F,Y,h,_⟩ := d.swap.finish nw
  let MissAt (v : V) := Miss (pairAt l G J₀ a) (pile r G v)
  by_cases good : ∀ t, MissAt X t ∨ MissAt Y t
  · exact ⟨D,X,F,Y,g,h,good⟩
  push Not at good
  obtain ⟨t,tx,ty⟩ := good
  rcases all t tx with e|e
  · obtain ⟨D',Z,g',miss⟩ := d.start nv
    refine ⟨D',Z,F,Y,g',h,?_⟩
    intro b
    by_cases m : MissAt Y b
    · exact .inr m
    have eq := h.2.unique d.lab (filter_subset ..) m ty
    exact .inl (by rw [eq,e]; exact miss)
  obtain ⟨F',Z,h',miss⟩ := d.swap.start nw
  refine ⟨D,X,F',Z,g,h',?_⟩
  intro b
  by_cases m : MissAt X b
  · exact .inl m
  have eq := g.2.unique d.lab (filter_subset ..) m tx
  exact .inr (by rw [eq,e]; exact miss)

end Kit

#print axioms Kit.oneAsk
#print axioms Kit.pickPair

end
end LECC.Splice

