import LECC_HOLE_STRIPEND

/-! # Peeling a two-edge star by an actual exchange -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {B : V → Prop} {D Z : Finset V}

namespace Stripe

structure Double (g : E → Sym2 V) (N : E → Finset ℕ) (B : V → Prop)
    (T : Finset E) (c : E → ℕ) (u v w : V) (i j : E) (t : ℕ) : Prop
    extends Peel g N B T c u v i t where
  nextEdge : j ∈ T
  otherEdge : g j = s(u,w)
  diff : i ≠ j
  rightW : ¬ B w

omit [Fintype E] in
theorem Double.uj (A : Double g N B T c u v w i j t) : u ∈ g j := by simp [A.otherEdge]
omit [Fintype E] in
theorem Double.wj (A : Double g N B T c u v w i j t) : w ∈ g j := by simp [A.otherEdge]
omit [Fintype E] in
theorem Double.ne (A : Double g N B T c u v w i j t) : c j ≠ t :=
  fun eq => A.data.good.2 i A.here j A.nextEdge ⟨A.diff,u,A.atU,A.uj⟩ (A.col.trans eq.symm)

omit [Fintype E] in
theorem Double.notForced (A : Double g N B T c u v w i j t) :
    ¬ Forced g N B T t w := by
  intro F
  obtain ⟨f,ft,wf,eq⟩ := F.all c A.data.good
  exact A.ne ((congrArg c (thin F.single A.nextEdge A.wj ft wf)).trans eq)

omit [Fintype E] in
theorem Double.decomp (A : Double g N B T c u v w i j t) :
    T = insert i (insert j (rest g T u)) := by
  ext f
  rw [mem_insert,mem_insert,restMem]
  constructor
  · intro ft
    by_cases uf : u ∈ g f
    · exact (armChoice (A.data.two u) A.here A.atU A.nextEdge A.uj A.diff ft uf).imp_right
        Or.inl
    exact .inr (.inr ⟨ft,uf⟩)
  rintro (rfl|rfl|h)
  · exact A.here
  · exact A.nextEdge
  exact h.1

omit [Fintype E] in
theorem Double.pair (A : Double g N B T c u v w i j t) :
    c j ∈ N i ∧ t ∈ N j ∧ c j ∈ N j ∧ t ∈ N i := by
  have h := A.data.same A.here A.nextEdge A.left A.atU A.uj
  have ti : t ∈ N i := A.col ▸ A.data.good.1 i A.here
  have cj := A.data.good.1 j A.nextEdge
  exact ⟨h.symm ▸ cj,h ▸ ti,cj,ti⟩

omit [Fintype E] in
theorem Double.put (A : Double g N B T c u v w i j t) {m n : ℕ}
    (hm : m ∈ N i) (hn : n ∈ N j) (mn : m ≠ n) (good : Valid g (rest g T u) N d)
    (away : ∀ f ∈ rest g T u, w ∈ g f → n ≠ d f) :
    ∃ s, Valid g T N s ∧ s i = m ∧ ∀ f ∈ rest g T u, s f = d f := by
  have nj : j ∉ rest g T u := fun h => (restMem.mp h).2 A.uj
  have ni : i ∉ rest g T u := fun h => (restMem.mp h).2 A.atU
  have nin : i ∉ insert j (rest g T u) := by simp [A.diff,ni]
  have cj : Valid g (insert j (rest g T u)) N (Function.update d j n) := by
    apply attach good nj hn
    rintro f hf ⟨_,x,xj,xf⟩
    rw [A.otherEdge,Sym2.mem_iff] at xj
    exact away f hf ((xj.resolve_left fun h => (restMem.mp hf).2 (h ▸ xf)) ▸ xf)
  have ok : Valid g (insert i (insert j (rest g T u))) N
      (Function.update (Function.update d j n) i m) := by
    apply attach cj nin hm
    intro f hf adj
    rcases mem_insert.mp hf with rfl|hf
    · simpa using mn
    exact (A.isolated hf adj).elim
  refine ⟨_,A.decomp.symm ▸ ok,Function.update_self ..,?_⟩
  intro f hf
  have fi : f ≠ i := fun h => ni (h ▸ hf)
  have fj : f ≠ j := fun h => nj (h ▸ hf)
  rw [Function.update_of_ne fi,Function.update_of_ne fj]

omit [Fintype E] in
theorem Double.next (A : Double g N B T c u v w i j t) (m : Forced g N B T t v) :
    Forced g N B (rest g T u) t w := by
  have small := decArm (k := 1) (A.data.two w) A.nextEdge A.wj restSub
    (fun h => (restMem.mp h).2 A.uj)
  refine ⟨A.rightW,small,?_⟩
  intro d good
  by_contra no
  obtain ⟨s,ok,eq,_⟩ := A.put A.pair.1 A.pair.2.1 A.ne good
    (fun f hf wf he => no ⟨f,hf,wf,he.symm⟩)
  obtain ⟨z,zt,vz,sz⟩ := m.all s ok
  have iz := thin A.single A.here A.atV zt vz
  exact A.ne (eq.symm.trans ((congrArg s iz).trans sz))

omit [Fintype E] in
theorem Double.lift (A : Double g N B T c u v w i j t) (m : Forced g N B T t v) :
    Lift g N (rest g T u) T := by
  intro d good
  obtain ⟨z,zr,wz,tz⟩ := (A.next m).all d good
  have safe (f) (hf : f ∈ rest g T u) (wf : w ∈ g f) : c j ≠ d f := by
    rw [thin (A.next m).single hf wf zr wz,tz]
    exact A.ne
  obtain ⟨s,ok,_,same⟩ := A.put A.pair.2.2.2 A.pair.2.2.1 A.ne.symm good safe
  exact ⟨s,ok,same⟩

#print axioms Double.put
#print axioms Double.next
#print axioms Double.lift

end Stripe

end
end LECC.Hole
