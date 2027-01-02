import LECC_HOLE_SIGNAL

/-! # Using both noninitial terminal slots for the common colour -/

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

theorem whole (yes : asks J₀ a v) :
    ∃ S, Flip l r G M K u v (asks J₀ a v) S ∅ := by
  obtain ⟨S,i,j,h⟩ := d.band.arm d.trio.second
  exact ⟨S,⟨S,i,j,h,h.whole yes⟩⟩

theorem bothAsk (yv : asks J₀ a v) (yw : asks J₀ a w) :
    Complete l r G (fun e => J₀ (l e)) := by
  obtain ⟨S,fs⟩ := d.whole yv
  obtain ⟨D,fd⟩ := d.swap.whole yw
  have h := (fs.both d.band d.trio d.na fd).plan d.band
  rw [empty_union] at h
  let N := toggle M K (S ∪ D)
  have prep : Plan l r G N u (asks J₀ a) ∅ := h
  have g := prep.reserve
  obtain ⟨i,hi,iv⟩ := g.tip d.trio.second yv
  obtain ⟨j,hj,jw⟩ := g.tip d.trio.third yw
  obtain ⟨pi,ai,_⟩ := d.fixedTip g hi
  obtain ⟨pj,aj,_⟩ := d.fixedTip g hj
  have heldEq : held l G N = {i,j} := by
    apply Subset.antisymm _ (twoSub hi hj)
    intro e he
    obtain ⟨_,_,ev|ew⟩ := d.fixedTip g he
    · exact mem_insert.mpr (.inl (g.one (heldMem.mp he).1 (heldMem.mp hi).1 (ev.trans iv.symm)))
    exact mem_insert.mpr (.inr (mem_singleton.mpr (g.one (heldMem.mp he).1 (heldMem.mp hj).1
      (ew.trans jw.symm))))
  have test (t) (ti : t ∈ pairAt l G J₀ a i) (tj : t ∈ pairAt l G J₀ a j) (_ : t ≠ a)
      (e) (_ : e ∈ G) (eu : l e = u) : t ∉ pairAt l G J₀ a e := by
    rw [pi,iv] at ti
    rw [pj,jw] at tj
    rw [d.pairRoot eu,mem_insert,mem_singleton]
    exact not_or.mpr ⟨fun eq => d.np (eq ▸ ti),fun eq => d.nq (eq ▸ tj)⟩
  obtain ⟨c,hc,ci,cj⟩ := prep.noneHigh d.lab heldEq ai aj test
  rw [← heldEq] at hc
  apply d.ready g hc
  intro e he
  rw [heldEq,mem_insert,mem_singleton] at he
  exact he.elim (fun h => h.symm ▸ ci) (fun h => h.symm ▸ cj)

end Kit

#print axioms Kit.bothAsk

end
end LECC.Splice

