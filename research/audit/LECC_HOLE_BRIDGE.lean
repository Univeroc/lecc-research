import LECC_HOLE_SHIFT

/-!
# Undoing a simultaneous change, and its actual remaining conflicts

Every shifted edge currently using a reverts to b. Each blocking b-edge
can take a unless a survives next to it outside the patch. These two
changes are simultaneous and allow a blocker to be shared by two edges.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {z : E} {u : V}

def Mark (c : E → ℕ) (a : ℕ) (S : Finset E) (i : E) : Prop :=
  i ∈ S ∧ c i = a

def Take (g : E → Sym2 V) (c : E → ℕ) (a b : ℕ) (S : Finset E) (j : E) : Prop :=
  c j = b ∧ (∃ i, Mark c a S i ∧ Adj g i j) ∧
    ∀ z, Adj g j z → c z = a → z ∈ S

def undo (g : E → Sym2 V) (c : E → ℕ) (a b : ℕ) (S : Finset E) (i : E) :=
  if Mark c a S i then b else if Take g c a b S i then a else c i

structure Triple (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ)
    (S : Finset E) (c : E → ℕ) (i j z : E) : Prop where
  inside : i ∈ S
  mid : j ∉ S
  outside : z ∉ S
  ij : Adj g i j
  jz : Adj g j z
  apart : i ≠ z ∧ ¬Adj g i z
  start : c i = a
  block : c j = b
  stop : c z = a
  both : a ∈ L j ∧ b ∈ L j
  last : a ∈ L z

structure Shifted (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ)
    (S : Finset E) (c : E → ℕ) : Prop extends Patch g L a b S where
  ok : Proper g c
  fit : ∀ i, c i ∈ shift L a b S i

omit [Fintype E] in
theorem Shifted.double (H : Shifted g L a b S c) (mi : Mark c a S i)
    (ij : Adj g i j) (bj : c j = b) :
    j ∉ S ∧ a ∈ L j ∧ b ∈ L j := by
  have ne : a ≠ b := fun h => H.ok i j ij (mi.2.trans (h.trans bj.symm))
  have hj := H.fit j
  rw [bj] at hj
  have out : j ∉ S := by
    intro t
    rw [shiftIn t] at hj
    rcases mem_insert.mp hj with eq | e
    · exact ne eq.symm
    exact (mem_erase.mp e).1 rfl
  rw [shiftOut out] at hj
  exact ⟨out,by_contra fun na => out (H.close i mi.1 j ij ⟨hj,na⟩),hj⟩

omit [Fintype E] in
theorem Shifted.fits (H : Shifted g L a b S c) (i : E) :
    undo g c a b S i ∈ L i := by
  unfold undo
  split
  next hm => exact (H.side i hm.1).1
  next hm =>
    split
    next ht =>
      obtain ⟨j,mj,ji⟩ := ht.2.1
      exact (H.double mj ji ht.1).2.1
    next =>
      have t := H.fit i
      by_cases hi : i ∈ S
      · rw [shiftIn hi] at t
        rcases mem_insert.mp t with eq | here
        · exact False.elim (hm ⟨hi,eq⟩)
        exact (mem_erase.mp here).2
      rw [shiftOut hi] at t
      exact t

omit [Fintype E] in
theorem Shifted.marked (H : Shifted g L a b S c) (ij : Adj g i j)
    (mi : Mark c a S i) (eq : undo g c a b S i = undo g c a b S j) :
    ∃ z, Triple g L a b S c i j z := by
  have nm : ¬Mark c a S j := fun h => H.ok i j ij (mi.2.trans h.2.symm)
  have ne : a ≠ b := fun h => (H.side i mi.1).2 (h.symm ▸ (H.side i mi.1).1)
  simp only [undo,ite_eq_left mi,ite_eq_right nm] at eq
  have nt : ¬Take g c a b S j := by
    intro h
    rw [ite_eq_left h] at eq
    exact ne eq.symm
  rw [ite_eq_right nt] at eq
  obtain ⟨out,db⟩ := H.double mi ij eq.symm
  have ex : ∃ z, Adj g j z ∧ c z = a ∧ z ∉ S := by
    by_contra! none
    exact nt ⟨eq.symm,⟨i,mi,ij⟩,none⟩
  obtain ⟨z,jz,za,nz⟩ := ex
  have hz := H.fit z
  rw [shiftOut nz,za] at hz
  exact ⟨z,mi.1,out,nz,ij,jz,⟨fun e => nz (e ▸ mi.1),
    fun h => H.ok i z h (mi.2.trans za.symm)⟩,mi.2,eq.symm,za,db,hz⟩

omit [Fintype E] in
theorem Shifted.safe (H : Shifted g L a b S c) (ij : Adj g i j)
    (ni : ¬ Mark c a S i) (nj : ¬ Mark c a S j) (ti : Take g c a b S i) :
    undo g c a b S i ≠ undo g c a b S j := by
  have nt : ¬Take g c a b S j := fun h => H.ok i j ij (ti.1.trans h.1.symm)
  intro eq
  simp only [undo,ite_eq_right ni,ite_eq_right nj,ite_eq_left ti,ite_eq_right nt] at eq
  exact nj ⟨ti.2.2 j ij eq.symm,eq.symm⟩

omit [Fintype E] in
theorem Shifted.classify (H : Shifted g L a b S c) (ij : Adj g i j)
    (eq : undo g c a b S i = undo g c a b S j) :
    (∃ z, Triple g L a b S c i j z) ∨ (∃ z, Triple g L a b S c j i z) := by
  by_cases mi : Mark c a S i
  · exact Or.inl (H.marked ij mi eq)
  by_cases mj : Mark c a S j
  · exact Or.inr (H.marked (flip ij) mj eq.symm)
  by_cases ti : Take g c a b S i
  · exact False.elim (H.safe ij mi mj ti eq)
  by_cases tj : Take g c a b S j
  · exact False.elim (H.safe (flip ij) mj mi tj eq.symm)
  simp only [undo,ite_eq_right mi,ite_eq_right mj,ite_eq_right ti,ite_eq_right tj] at eq
  exact False.elim (H.ok i j ij eq)

omit [Fintype E] in
theorem Shifted.triple (H : Shifted g L a b S c) (bad : ¬Sol g L) :
    ∃ i j z, Triple g L a b S c i j z := by
  have fail : ¬ Proper g (undo g c a b S) := fun ok => bad ⟨_,ok,H.fits⟩
  unfold Proper at fail
  push Not at fail
  obtain ⟨i,j,ij,eq⟩ := fail
  rcases H.classify ij eq with h | h
  · exact ⟨i,j,h⟩
  · exact ⟨j,i,h⟩

theorem Tight.obstruction (D : Tight g L s B k) (H : Patch g L a b S)
    (force : Touch g L a b S ∨ (a < b ∧ S.Nonempty)) :
    ∃ c, Shifted g L a b S c ∧ ∃ i j z, Triple g L a b S c i j z := by
  obtain ⟨c,ok,fit⟩ := D.solvePatch H force
  have w : Shifted g L a b S c := ⟨H,ok,fit⟩
  exact ⟨c,w,w.triple D.bad⟩

#print axioms Shifted.fits
#print axioms Shifted.classify
#print axioms Tight.obstruction

end
end LECC.Hole.Junction
