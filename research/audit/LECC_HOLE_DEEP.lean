import LECC_HOLE_THROUGH

/-! # All colours in one static test, with compatible blocker choices -/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s c d p q : E → ℕ} {B : Finset (V × ℕ)} {k a b r : ℕ}
  {A R S T U W X F : Finset E} {i j e f z : E}

variable {w : ℕ → E → E} {u : E → E} {y : ℕ}

structure AllBlocks (g : E → Sym2 V) (L M : E → Finset ℕ) (a : ℕ)
    (T A : Finset E) (w : ℕ → E → E) : Prop where
  plan : ∀ b, BlockPlan g L a b T A (w b)
  same : ∀ b i, i ∈ wants L a b A → ∀ y f, f ∈ wants L a y A →
    w b i = w y f → b = y
  apart : ∀ b i, i ∈ wants L a b A → ∀ f, f ∈ wants L a b A →
    ¬Adj g (w b i) (w b f)
  keep : ∀ b i, i ∈ wants L a b A → i ∈ T → b ∈ M (w b i)

structure DeepScreen (g : E → Sym2 V) (L M : E → Finset ℕ) (a : ℕ)
    (S T A : Finset E) : Prop extends Screen g L M a S T A where
  extra : ∃ w, AllBlocks g L M a T A w

theorem Best.deepScreen (K : Best g L a p T c)
    (init : ∀ i ∈ faults L p, p i = a) (bad : ¬ Sol g L)
    (sub : T ⊆ S) (keep : ∀ i ∈ T, ∀ j, Adj g i j → c j ∈ M j) :
    DeepScreen g L M a S T (actual c a) := by
  choose w hw got using K.plan
  refine ⟨K.screen init bad sub (fun i hi j ij _ => keep i hi j ij),w,hw,?_,?_,?_⟩
  · intro b i hi y f hf eq
    exact (got _ _ hi).symm.trans ((congrArg c eq).trans (got _ _ hf))
  · intro b i hi f hf adj
    exact K.ok _ _ adj ((got _ _ hi).trans (got _ _ hf).symm)
  intro b i hi it
  have t := keep _ it _ ((hw b).edge i hi).1
  rwa [got b i hi] at t

inductive Follow (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ) (A : Finset E)
    (u : E → E) (e : E) : E → Prop
  | start : Follow g L a b A u e e
  | step {i z : E} (prev : Follow g L a b A u e i)
      (ask : i ∈ wants L a b A) (ok : a ∈ L (u i))
      (hit : z ∈ A) (ne : z ≠ i) (link : Adj g z (u i)) :
      Follow g L a b A u e z

omit [Fintype E] in
/-- One can follow the same chosen representatives from every root and
colour all the way to a genuine list exclusion. -/
theorem BlockPlan.reaches (P : BlockPlan g L a b T A u) (et : e ∈ T)
    (root : e ∈ wants L a b A) :
    ∃ i ∈ wants L a b A, Follow g L a b A u e i ∧
      (a ∉ L (u i) ∨ ∃ z ∈ A, z ≠ i ∧ Adj g z (u i) ∧ b ∉ L z) := by
  let W := (wants L a b A).filter fun i => Follow g L a b A u e i
  have hit : (W ∩ T).Nonempty :=
    ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨root,.start⟩,et⟩⟩
  obtain ⟨i,iw,ex⟩ := P.exits W (filter_subset ..) hit
  obtain ⟨iq,go⟩ := mem_filter.mp iw
  refine ⟨i,iq,go,?_⟩
  by_cases allow : a ∈ L (u i)
  · obtain ⟨z,za,zn,zj⟩ := ex.resolve_left (not_not.mpr allow)
    have zi : z ≠ i := fun eq => zn (eq.symm ▸ iw)
    exact .inr ⟨z,za,zi,zj,fun h => zn (mem_filter.mpr
      ⟨memWants.mpr ⟨za,(memWants.mp iq).2.1,h⟩,.step go iq allow za zi zj⟩)⟩
  exact .inl allow

theorem deepRow (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) (q : E → ℕ)
    (no : ¬∃ T A, DeepScreen g L (trim L a q) a (rowSet s r) T A) :
    Sol g L := by
  by_contra bad
  obtain ⟨p,hp,atR,off⟩ := seed low nl ok bd sz hr a q
  have row (i) (hi : i ∈ faults L p) : s i = r :=
    by_contra fun ne => memFaults.mp hi (trimmed (off i ne)).1
  have marked (i) (hi : i ∈ faults L p) := atR i (row i hi)
  obtain ⟨T,c,K⟩ := chooseBest hp marked
  apply no
  refine ⟨T,_,K.deepScreen marked bad (fun i hi => mem_filter.mpr
    ⟨mem_univ _,row i (K.sub hi)⟩) ?_⟩
  intro i hi j ij
  rw [K.save i hi j ij]
  exact off _ (fun eq => ok _ _ ij ((row i (K.sub hi)).trans eq.symm))

theorem threeDeepRow (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < 3) (sz : ∀ i, (L i).card = 3)
    (hr : r < 3) (a : ℕ) (q : E → ℕ)
    (no : ¬∃ T A, DeepScreen g L (trim L a q) a (rowSet s r) T A) :
    Sol g L :=
  deepRow (LECC.PaletteBlocks.smallDegree _ (by decide)) nl ok bd sz hr a q no

theorem Tight.deepPatch (D : Tight g L s B k) (H : Patch g L a b S)
    (force : Touch g L a b S ∨ (a < b ∧ S.Nonempty)) :
    ∃ T A w u v, Screen g L (shift L a b S) a S T A ∧
      AllBlocks g L (shift L a b S) a T A w ∧ Boundary g L a b S T A u v := by
  obtain ⟨p,ok,fit⟩ := D.solvePatch H force
  have Z : Shifted g L a b S p := ⟨H,ok,fit⟩
  obtain ⟨T,c,K⟩ := Z.best
  have init (i) (hi : i ∈ faults L p) := (Z.root hi).2
  have keep (i) (hi : i ∈ T) (j) (ij : Adj g i j) :
      c j ∈ shift L a b S j := by rw [K.save i hi j ij]; exact fit j
  obtain ⟨w,all⟩ := (K.deepScreen init D.bad
    (fun i hi => (Z.root (K.sub hi)).1) keep).extra
  obtain ⟨u,v,J⟩ := K.joint init
  exact ⟨T,_,w,u b,v b,K.screen init D.bad
    (fun i hi => (Z.root (K.sub hi)).1) (fun i hi j ij _ => keep i hi j ij),
    all,Z.boundary K J⟩

#print axioms Best.deepScreen
#print axioms BlockPlan.reaches
#print axioms deepRow
#print axioms threeDeepRow
#print axioms Tight.deepPatch

end
end LECC.Hole.Junction
