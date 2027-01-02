import LECC_HOLE_ROW_CUT

/-!
# Inverting a patch forces a directed boundary with common capacity cuts

Each surviving illegal edge has its own crossing edge carrying the
removed colour. On a nonempty subset one of those edges leads out of
the subset. The endpoint outside that subset can still be in the patch.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

variable {w h : ℕ → E → E} {W : Finset E}

structure Boundary (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ)
    (S T A : Finset E) (w h : E → E) : Prop where
  each : ∀ i ∈ T, w i ∉ S ∧ Adj g i (w i) ∧ a ∈ L (w i) ∧ b ∈ L (w i) ∧
    h i ∈ A ∧ Adj g (w i) (h i) ∧ i ≠ h i
  inj : Set.InjOn w ↑T
  disj : ∀ i ∈ T, ∀ j ∈ T, ¬ Adj g (w i) (w j)
  exit : ∀ W ⊆ T, W.Nonempty → ∃ i ∈ W, h i ∉ W

theorem Shifted.whole (H : Shifted g L a b S p) (K : Best g L a p T c) :
    demand g L c a b T = T := by
  apply filter_eq_self.mpr
  intro i hi
  exact ⟨(H.side i (H.root (K.sub hi)).1).1,H.eligible K.toKept hi⟩

theorem Shifted.boundary (H : Shifted g L a b S p) (K : Best g L a p T c)
    (J : Joint g L c a T w h) :
    Boundary g L a b S T (actual c a) (w b) (h b) := by
  have rb := J b
  rw [H.whole K] at rb
  refine ⟨?_,rb.inj,?_,rb.exit⟩
  · intro i hi
    have arc := rb.arc _ hi
    have use := (K.save i hi _ arc.first).symm.trans arc.use
    obtain ⟨ns,x,y⟩ := H.double (H.root (K.sub hi)) arc.first use
    exact ⟨ns,arc.first,x,y,memActual.mpr arc.dest,arc.second,arc.ne⟩
  intro i hi j hj adj
  exact K.ok _ _ adj ((rb.arc _ hi).use.trans (rb.arc _ hj).use.symm)

theorem Shifted.patchCut (H : Shifted g L a b S p) (bad : ¬Sol g L) :
    ∃ T A u v, Screen g L (shift L a b S) a S T A ∧ Boundary g L a b S T A u v := by
  obtain ⟨T,c,K⟩ := H.best
  have init (i) (hi : i ∈ faults L p) := (H.root hi).2
  obtain ⟨w,h,J⟩ := K.joint init
  have keep : Keeps g L (shift L a b S) c a T := by
    intro i hi j ij _
    rw [K.save i hi j ij]
    exact H.fit j
  exact ⟨T,_,_,_,K.screen init bad (fun _ hi => (H.root (K.sub hi)).1) keep,
    H.boundary K J⟩

theorem Tight.patchCut (D : Tight g L s B k) (H : Patch g L a b S)
    (force : Touch g L a b S ∨ (a < b ∧ S.Nonempty)) :
    ∃ T A u v, Screen g L (shift L a b S) a S T A ∧ Boundary g L a b S T A u v := by
  obtain ⟨p,ok,fit⟩ := D.solvePatch H force
  exact (show Shifted g L a b S p from ⟨H,ok,fit⟩).patchCut D.bad

theorem Tight.rowScreen (D : Tight g L s B k) (hr : r < k) (a : ℕ) (q : E → ℕ) :
    ∃ T A, Screen g L (trim L a q) a (rowSet s r) T A := by
  by_contra no
  have h := D.big
  exact D.bad (rowCut (D.lower _ (show k-1 < k by omega))
    D.loop D.rows D.bound D.size hr a q no)

#print axioms Shifted.boundary
#print axioms Shifted.patchCut
#print axioms Tight.patchCut
#print axioms Tight.rowScreen

end
end LECC.Hole.Junction
