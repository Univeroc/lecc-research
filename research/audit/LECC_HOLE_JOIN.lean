import LECC_HOLE_TOTAL
import LECC_STAR_PORTS
import Mathlib.Data.Fintype.Prod

/-! # Expressing the bipartite region as a component of a join -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

open LECC.General
variable {V E U W D I : Type} {l : E → U} {r : E → V} {g : D → Sym2 W} {o : I → W}
  {c s : E → ℕ} {x y : I → ℕ} {w : I → U} {P : U → Finset ℕ} {u : U}
  {a p q : ℕ} {G : Finset E}


def bip (l : E → U) (r : E → V) (e : E) : Sym2 (U ⊕ V) :=
  s(Sum.inl (l e), Sum.inr (r e))

theorem bipFree (l : E → U) (r : E → V) : ∀ e, ¬(bip l r e).IsDiag := by
  intro e
  simp [bip]

theorem bipProper {c : E → ℕ} [Fintype E] : Proper (bip l r) c ↔ Safe l univ c ∧ Safe r univ c := by
  constructor
  · intro ok
    constructor
    · exact fun i j _ _ eq cc => by_contra fun ne => ok i j
        ⟨ne,Sum.inl (l i),by simp [bip],by simp [bip,eq]⟩ cc
    exact fun i j _ _ eq cc => by_contra fun ne => ok i j
      ⟨ne,Sum.inr (r i),by simp [bip],by simp [bip,eq]⟩ cc
  rintro ⟨hl,hr⟩ i j ⟨ne,v,mi,mj⟩ cc
  cases v with
  | inl u =>
    simp only [bip,Sym2.mem_iff,Sum.inl.injEq,reduceCtorEq,or_false] at mi mj
    exact ne (hl (mem_univ _) (mem_univ _) (mi.symm.trans mj) cc)
  | inr v =>
    simp only [bip,Sym2.mem_iff,Sum.inr.injEq,reduceCtorEq,false_or] at mi mj
    exact ne (hr (mem_univ _) (mem_univ _) (mi.symm.trans mj) cc)

def boundary (w : I → U) : I → U ⊕ V := fun i => Sum.inl (w i)

theorem fit [Fintype E] (inj : Function.Injective w) (hl : Safe l univ c)
    (hr : Safe r univ c) (ports : ∀ i e, l e = w i → x i ≠ c e) :
    LECC.Ports.Fits (bip l r) (boundary w) x c := by
  refine ⟨bipProper.mpr ⟨hl,hr⟩,?_,?_⟩
  · exact fun i j ne eq => (ne (inj (Sum.inl.inj eq))).elim
  intro i e hi
  apply ports i e
  simpa [boundary,bip,eq_comm] using hi

theorem cut {h : E → Sym2 U} {c : (D ⊕ I) ⊕ E → ℕ}
    (ok : Proper (LECC.Ports.join g o h w) c) :
    LECC.Ports.Safe g o (fun e => c (.inl e)) ∧
    LECC.Ports.Fits h w (fun i => c (.inl (.inr i))) (fun e => c (.inr e)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v e f he hf ne
    exact ok _ _ ⟨fun eq => ne (Sum.inl.inj eq),.inl v,(LECC.Ports.memJoin ..).mpr he,
      (LECC.Ports.memJoin ..).mpr hf⟩
  · rintro i j ⟨ne,v,vi,vj⟩
    exact ok _ _ ⟨fun eq => ne (Sum.inr.inj eq),.inr v,by simp [LECC.Ports.join,Sym2.mem_map,vi],
      by simp [LECC.Ports.join,Sym2.mem_map,vj]⟩
  · intro i j ne eq
    exact ok _ _ ⟨by simp [ne],.inr (w i),by simp [LECC.Ports.join],by simp [LECC.Ports.join,eq]⟩
  intro i e he
  exact ok _ _ ⟨by simp,.inr (w i),by simp [LECC.Ports.join],
    by simp [LECC.Ports.join,Sym2.mem_map,he]⟩

theorem joinFree {h : E → Sym2 U} (nl : ∀ e, ¬(g e).IsDiag) (nh : ∀ e, ¬(h e).IsDiag)
    (o : I → W) (w : I → U) : ∀ e, ¬(LECC.Ports.join g o h w e).IsDiag := by
  rintro ((d|i)|e)
  · exact fun eq => nl d ((Sym2.isDiag_map (Sum.inl_injective)).mp eq)
  · simp [LECC.Ports.join]
  exact fun eq => nh e ((Sym2.isDiag_map (Sum.inr_injective)).mp eq)

#print axioms cut
#print axioms fit

end
end LECC.Splice

