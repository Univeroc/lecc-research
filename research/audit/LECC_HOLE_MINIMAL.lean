import LECC_HOLE_LIFT

/-!
# A common colouring with an inclusion-minimal set of actual violations

The input permission can be an ordinary row, a closed single-colour patch
or any set supporting a solution after the same new name is adjoined.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {e f z : E} {T : Finset E} {r : ℕ}

def extra (L : E → Finset ℕ) (a : ℕ) (T : Finset E) (i : E) :=
  if i ∈ T then insert a (L i) else L i

omit [Fintype E] in
theorem extraMem {y : ℕ} :
    y ∈ extra L a T i ↔ (i ∈ T ∧ y = a) ∨ y ∈ L i := by
  by_cases hi : i ∈ T <;> simp [extra,hi]

omit [Fintype E] in
theorem patchExtra (sol : Sol g (shift L a b S)) : Sol g (extra L a S) := by
  obtain ⟨c,ok,fit⟩ := sol
  refine ⟨c,ok,?_⟩
  intro i
  apply extraMem.mpr
  have h := fit i
  by_cases hi : i ∈ S
  · rw [shiftIn hi] at h
    exact (mem_insert.mp h).imp (fun x => ⟨hi,x⟩) fun x => (mem_erase.mp x).2
  rw [shiftOut hi] at h
  exact Or.inr h

structure Minimal (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ)
    (T : Finset E) (c : E → ℕ) : Prop where
  ok : Proper g c
  mark : ∀ i ∈ T, c i = a ∧ a ∉ L i
  fit : ∀ i, i ∉ T → c i ∈ L i
  stuck : ∀ i ∈ T, ¬ Sol g (extra L a (T.erase i))

omit [Fintype E] in
theorem leastExtra (sol : Sol g (extra L a S)) (bad : ¬Sol g L) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ c, Minimal g L a T c := by
  have h : ∃ n, ∃ T ⊆ S, Sol g (extra L a T) ∧ T.card = n :=
    ⟨_,S,Subset.rfl,sol,rfl⟩
  obtain ⟨T,sub,⟨c,ok,fit⟩,size⟩ := Nat.find_spec h
  have stuck (e) (he : e ∈ T) : ¬ Sol g (extra L a (T.erase e)) := by
    intro s
    have lt : (T.erase e).card < Nat.find h := (card_erase_lt_of_mem he).trans_eq size
    exact Nat.find_min h lt ⟨_,(erase_subset ..).trans sub,s,rfl⟩
  have away (i) (hi : i ∉ T) : c i ∈ L i :=
    (extraMem.mp (fit i)).resolve_left fun p => hi p.1
  have non : T.Nonempty := by
    by_contra nh
    exact bad ⟨c,ok,fun i => away i (fun h => nh ⟨i,h⟩)⟩
  refine ⟨T,sub,non,c,ok,?_,away,stuck⟩
  intro i hi
  have no : c i ∉ L i := by
    intro hit
    apply stuck i hi
    refine ⟨c,ok,?_⟩
    intro j
    by_cases ji : j = i
    · subst j; exact extraMem.mpr (Or.inr hit)
    exact extraMem.mpr ((extraMem.mp (fit j)).imp
      (fun p => ⟨mem_erase.mpr ⟨ji,p.1⟩,p.2⟩) id)
  have eq := ((extraMem.mp (fit i)).resolve_right no).2
  exact ⟨eq,eq ▸ no⟩

omit [Fintype E] in
theorem Minimal.outside (H : Minimal g L a T c) (he : e ∈ T) :
    Outside g (extra L a (T.erase e)) c a e := by
  refine ⟨H.ok,(H.mark e he).1,?_,?_⟩
  · simpa [extra] using (H.mark e he).2
  intro i ne
  by_cases hi : i ∈ T
  · exact extraMem.mpr (Or.inl ⟨mem_erase.mpr ⟨ne,hi⟩,(H.mark i hi).1⟩)
  exact extraMem.mpr (Or.inr (H.fit i hi))

omit [Fintype E] in
theorem Minimal.held (H : Minimal g L a T c) (he : e ∈ T)
    (be : b ∈ L e) (el : Eligible g L c e a b) :
    ∃ j, Held g L c e a b j := by
  have eh := H.outside he
  have elig : Eligible g (extra L a (T.erase e)) c e a b :=
    fun i adj ci => extraMem.mpr (Or.inr (el _ adj ci))
  obtain ⟨j,bk,all⟩ := eh.held (extraMem.mpr (Or.inr be)) elig (H.stuck e he)
  exact ⟨j,bk,fun y hy => all y (extraMem.mpr (Or.inr hy))⟩

def rowSet (s : E → ℕ) (r : ℕ) := univ.filter fun i => s i = r

theorem rowExtra (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) : Sol g (extra L a (rowSet s r)) := by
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
  have some (i : U) : ∃ P : Finset ℕ, P ⊆ (L i.val).erase a ∧ P.card = k-1 := by
    apply exists_subset_card_eq
    by_cases m : a ∈ L i.val
    · rw [card_erase_of_mem m,sz]
    rw [erase_eq_of_notMem m,sz]
    omega
  choose P sub n using some
  obtain ⟨d,pr,fit⟩ := low V U (fun i => g i.val) (fun i => nl i.val) row good small P n
  have use (i : U) : d i ≠ a ∧ d i ∈ L i.val := mem_erase.mp (sub _ (fit i))
  let p (i : E) := if h : s i ≠ r then d ⟨i,h⟩ else a
  refine ⟨p,?_,?_⟩
  · intro i j ij
    unfold p
    split <;> split
    · exact pr _ _ ⟨fun h => ij.1 (congrArg Subtype.val h),ij.2⟩
    · exact (use _).1
    · exact (use _).1.symm
    · exact False.elim (ok i j ij (by grind))
  intro i
  unfold p
  split
  next h => exact extraMem.mpr (Or.inr (use ⟨i,h⟩).2)
  next h => exact extraMem.mpr (Or.inl ⟨mem_filter.mpr ⟨mem_univ _,not_not.mp h⟩,rfl⟩)

theorem rowMinimum (low : AtDegree (k-1)) (nl : ∀ i, ¬(g i).IsDiag)
    (ok : Proper g s) (bd : ∀ i, s i < k) (sz : ∀ i, (L i).card = k)
    (hr : r < k) (a : ℕ) (bad : ¬Sol g L) :
    ∃ T ⊆ rowSet s r, T.Nonempty ∧ ∃ c, Minimal g L a T c :=
  leastExtra (rowExtra low nl ok bd sz hr a) bad

#print axioms leastExtra
#print axioms Minimal.held
#print axioms rowExtra
#print axioms rowMinimum

end
end LECC.Hole.Junction
