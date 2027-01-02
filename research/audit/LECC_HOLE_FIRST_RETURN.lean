import LECC_HOLE_ORBIT

/-!
The edge-level step in the first return argument. The three positions a,f,h
are the stem, the first and the last link of a cycle at the revisit. The two
states are compared only at the stem's neighbours. Every slide uses the
original Travel relation, including the identity of parallel edges.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section
variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
    {o a f h : E} {c d s : E → ℕ} {P : Finset ℕ} {k : ℕ}

def AllMoves (g : E → Sym2 V) (L : E → Finset ℕ) (o : E) (s : E → ℕ) : Prop :=
  ∀ ⦃i b⦄, Travel g L o s i b → ∀ x ∈ L i, x ∈ moves g L i b

omit [Fintype E] in
theorem twoAvailable {x y : ℕ} {D : Finset ℕ} (sub : D ⊆ P)
    (size : D.card = k) (small : P.card ≤ k + 1)
    (hx : x ∈ P) (hy : y ∈ P) (ne : x ≠ y) : x ∈ D ∨ y ∈ D := by
  by_contra! no
  have pair : ({x,y} : Finset ℕ) ⊆ P \ D := by
    exact insert_subset (mem_sdiff.mpr ⟨hx,no.1⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,no.2⟩))
  have bound := card_le_card pair
  rw [card_pair ne,card_sdiff_of_subset sub] at bound
  omega

theorem AllMoves.unique (M : AllMoves g L o s) (r : Travel g L o s a c)
    {x : ℕ} (hx : x ∈ L a) : ∃ i, Adj g a i ∧ c i = x ∧
       ∀ j, Adj g a j → c j = x → j = i := by
  obtain ⟨i,eq⟩ := card_eq_one.mp (mem_filter.mp (M r x hx)).2
  obtain ⟨hi,hc⟩ := blockerMem.mp
    (show i ∈ blockers g a c x by rw [eq]; exact mem_singleton_self _)
  refine ⟨i,hi,hc,fun j hj h' => ?_⟩
  have hh := blockerMem.mpr (show Adj g a j ∧ c j = x from ⟨hj,h'⟩)
  rwa [eq,mem_singleton] at hh

theorem AllMoves.rimLoss (M : AllMoves g L o s)
    (r : Travel g L o s a c) (r' : Travel g L o s a d)
    (ah : Adj g a h) (missing : ∀ j, Adj g a j → d j = c h → c j = c h ∧ j ≠ h) :
    c h ∉ L a := by
  intro hx
  obtain ⟨i,_,_,uniq⟩ := M.unique r hx
  obtain ⟨j,hj,eq,_⟩ := M.unique r' hx
  obtain ⟨old,ne⟩ := missing j hj eq
  exact ne ((uniq _ hj old).trans (uniq _ ah rfl).symm)

theorem AllMoves.firstReturn (M : AllMoves g L o s) (start : Near g L o s)
    (r : Travel g L o s a c) (r' : Travel g L o s h d)
    (af : Adj g a f) (ah : Adj g a h) (fh : Adj g f h)
    (carry : d a = c f) (diff : c h ≠ d f)
    (fixed : ∀ j, Adj g a j → j ≠ f → j ≠ h → d j = c j)
    (sa : (L a).card = k) (sh : (L h).card = k)
    (pa : L a ⊆ P) (pf : L f ⊆ P) (ph : L h ⊆ P) (small : P.card ≤ k+1) :
    False := by
  have A := r.near start
  have B := r'.near start
  have ts := A.2 f (by simp [af.1.symm]) h (by simp [ah.1.symm]) fh
  have tb := B.2 a (by simp [ah.1]) f (by simp [fh.1]) af
  have st : c h ∈ P := ph (A.1 h (by simp [ah.1.symm]))
  have bt : d f ∈ P := pf (B.1 f (by simp [fh.1]))
  have tt : d a ∈ P := pa (B.1 a (by simp [ah.1]))
  have finish (z : E → ℕ) (rz : Travel g L o s a z)
      (vals : (z f = d f ∧ z h = c f) ∨ (z f = c f ∧ z h = d f))
      (rest : ∀ j, Adj g a j → j ≠ f → j ≠ h → z j = c j) : False := by
    have bs : d f ≠ c f := fun h => tb (carry.trans h.symm)
    have loss : c h ∉ L a := by
      apply M.rimLoss r rz ah
      intro j aj eq
      have jf : j ≠ f := by
        rintro rfl
        grind
      have jh : j ≠ h := by
        rintro rfl
        grind
      exact ⟨(rest j aj jf jh).symm.trans eq,jh⟩
    have other : d f ∉ L a := by
      intro hd
      obtain ⟨i,_,_,uniq⟩ := M.unique rz hd
      obtain ⟨j,hj,eq,_⟩ := M.unique r hd
      have jf : j ≠ f := by rintro rfl; exact bs eq.symm
      have jh : j ≠ h := by rintro rfl; exact diff eq
      have ji := uniq _ hj ((rest j hj jf jh).trans eq)
      rcases vals with v|v
      · exact jf (ji.trans (uniq _ af v.1).symm)
      · exact jh (ji.trans (uniq _ ah v.2).symm)
    exact (twoAvailable pa sa small st bt diff).elim loss other
  rcases twoAvailable ph sh small tt bt tb with ha | hf
  · have r1 := Travel.step r' (flip ah) (M r' (d a) ha)
    apply finish _ r1
    · left
      simp [Function.update_of_ne fh.1,carry]
    · intro j aj jf jh
      rw [Function.update_of_ne jh]
      exact fixed j aj jf jh
  · have r1 := Travel.step r' (flip fh) (M r' (d f) hf)
    have ha : Function.update d h (d f) a ∈ L f := by
      rw [Function.update_of_ne ah.1,carry]
      exact A.1 f (by simp [af.1.symm])
    have r2 := Travel.step r1 (flip af) (M r1 _ ha)
    apply finish _ r2
    · right
      simp [Function.update_of_ne ah.1,Function.update_of_ne fh.1.symm,carry]
    · intro j aj jf jh
      rw [Function.update_of_ne jf,Function.update_of_ne jh]
      exact fixed j aj jf jh

#print axioms twoAvailable
#print axioms AllMoves.rimLoss
#print axioms AllMoves.firstReturn
end
end LECC.Hole
