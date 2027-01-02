import LECC_HOLE_CUT

/-!
# A cut test after independently choosing an omission on each wide edge

The ordinary row initially uses a. Every other edge has at least k - 1
available colours after avoiding a. Where a was already absent, one
further colour can be avoided. The remaining faults keep all their
initial neighbouring colours, even after auxiliary changes elsewhere.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

variable {q : E → ℕ}

def trim (L : E → Finset ℕ) (a : ℕ) (q : E → ℕ) (i : E) :=
  (L i).erase (if a ∈ L i then a else q i)

omit [Fintype E] in
theorem trimmed (t : b ∈ trim L a q i) : b ∈ L i ∧ b ≠ a ∧ (a ∉ L i → b ≠ q i) := by
  unfold trim at t
  obtain ⟨ne,bi⟩ := mem_erase.mp t
  refine ⟨bi,?_,fun h => by rwa [ite_eq_right h] at ne⟩
  rintro rfl
  exact ne (ite_eq_left bi).symm

theorem seed (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) (q : E → ℕ) :
    ∃ p, Proper g p ∧ (∀ i, s i = r → p i = a) ∧
      ∀ i, s i ≠ r → p i ∈ trim L a q i := by
  let U := {i // s i ≠ r}
  let row (i : U) := if s i.val = k - 1 then r else s i.val
  have small (i : U) : row i < k - 1 := by
    have := i.property
    have := bd i.val
    unfold row
    split <;> omega
  have good : Proper (fun i : U => g i.val) row := by
    intro i j ij eq
    have ni := i.property
    have nj := j.property
    apply ok i j ⟨fun h => ij.1 (Subtype.ext h),ij.2⟩
    unfold row at eq
    split at eq <;> split at eq <;> omega
  have some (i : U) : ∃ P : Finset ℕ, P ⊆ trim L a q i.val ∧ P.card = k-1 := by
    apply exists_subset_card_eq
    unfold trim
    by_cases m : (if a ∈ L i.val then a else q i.val) ∈ L i.val
    · rw [card_erase_of_mem m,sz]
    rw [erase_eq_of_notMem m,sz]
    omega
  choose P sub n using some
  obtain ⟨d,pr,fit⟩ := low V U (fun i => g i.val) (fun i => nl i.val) row good small P n
  have use (i : U) : d i ∈ trim L a q i.val := sub _ (fit i)
  let p (i : E) := if h : s i ≠ r then d ⟨i,h⟩ else a
  refine ⟨p,?_,fun i hi => by simp [p,hi],fun i hi => by
    simp only [p,dite_eq_left hi]
    exact use ⟨i,hi⟩⟩
  intro i j ij
  unfold p
  split <;> split
  · exact pr _ _ ⟨fun h => ij.1 (congrArg Subtype.val h),ij.2⟩
  · exact (trimmed (use _)).2.1
  · exact (trimmed (use _)).2.1.symm
  exact False.elim (ok i j ij (by grind))

structure Screen (g : E → Sym2 V) (L M : E → Finset ℕ) (a : ℕ)
    (S T A : Finset E) : Prop extends Profile g L a S T A where
  cut : Cut g L M a T A

theorem Best.screen (K : Best g L a p T c)
    (init : ∀ i ∈ faults L p, p i = a) (bad : ¬ Sol g L)
    (sub : T ⊆ S) (keep : Keeps g L M c a T) :
    Screen g L M a S T (actual c a) := by
  have G := K.guarded init
  obtain ⟨w,h,J⟩ := K.joint init
  exact ⟨G.profile (K.nonempty bad) sub,J.cut K G keep⟩

theorem rowCut (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) (q : E → ℕ)
    (no : ¬∃ T A, Screen g L (trim L a q) a (rowSet s r) T A) :
    Sol g L := by
  by_contra bad
  obtain ⟨p,hp,atR,off⟩ := seed low nl ok bd sz hr a q
  have row (i) (hi : i ∈ faults L p) : s i = r :=
    by_contra fun ne => memFaults.mp hi (trimmed (off i ne)).1
  have marked (i) (hi : i ∈ faults L p) := atR i (row i hi)
  obtain ⟨T,c,K⟩ := chooseBest hp marked
  apply no
  refine ⟨T,_,K.screen marked bad (fun i hi => mem_filter.mpr
    ⟨mem_univ _,row i (K.sub hi)⟩) ?_⟩
  intro i hi j ij _
  rw [K.save i hi j ij]
  exact off _ (fun eq => ok _ _ ij ((row i (K.sub hi)).trans eq.symm))

theorem threeRowCut (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < 3) (sz : ∀ i, (L i).card = 3)
    (hr : r < 3) (a : ℕ) (q : E → ℕ)
    (no : ¬∃ T A, Screen g L (trim L a q) a (rowSet s r) T A) :
    Sol g L :=
  rowCut (LECC.PaletteBlocks.smallDegree _ (by decide)) nl ok bd sz hr a q no

#print axioms seed
#print axioms Best.screen
#print axioms rowCut
#print axioms threeRowCut

end
end LECC.Hole.Junction
