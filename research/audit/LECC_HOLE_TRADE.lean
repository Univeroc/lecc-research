import LECC_HOLE_FRAME

/-!
# Simultaneous replacement of part of the a-matching

The incoming edges need not have the same old colour. The outgoing
edges can independently take any genuine colour left by the incoming
matching. All their former neighbours not taking part keep their colours.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

def Choice (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a : ℕ) (F : Finset E) (i : E) (x : ℕ) : Prop :=
  x ∈ L i ∧ x ≠ a ∧ ∀ j, Adj g i j → j ∉ F → c j ≠ x

structure Incoming (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a : ℕ) (F : Finset E) : Prop where
  new : ∀ j ∈ F, c j ≠ a ∧ a ∈ L j
  disj : ∀ i ∈ F, ∀ j ∈ F, ¬ Adj g i j

structure Trade (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a : ℕ) (F R : Finset E) : Prop extends Incoming g L c a F where
  old : R ⊆ actual c a
  cover : ∀ j ∈ F, ∀ i, Adj g i j → c i = a → i ∈ R
  can : ∀ i ∈ R, ∃ x, Choice g L c a F i x

theorem Kept.restore (K : Kept g L a p T c) (H : Trade g L c a F R) :
    ∃ d, Kept g L a p (T \ R) d ∧ actual d a = (actual c a \ R) ∪ F := by
  have ex (i) : ∃ x, i ∈ R → Choice g L c a F i x := by
    by_cases h : i ∈ R
    · obtain ⟨x,t⟩ := H.can i h
      exact ⟨x,fun _ => t⟩
    exact ⟨a,fun t => False.elim (h t)⟩
  choose y hy using ex
  have old (i) (hi : i ∈ R) : c i = a := memActual.mp (H.old hi)
  have sep (i) (hi : i ∈ R) : i ∉ F := fun h => (H.new i h).1 (old i hi)
  let d (i) := if i ∈ F then a else if i ∈ R then y i else c i
  have inF (i) (hi : i ∈ F) : d i = a := by simp [d,hi]
  have inR (i) (hi : i ∈ R) : d i = y i := by simp [d,hi,sep i hi]
  have out (i) (nf : i ∉ F) (nr : i ∉ R) : d i = c i := by simp [d,nf,nr]
  have fromF (i j) (hi : i ∈ F) (ij : Adj g i j) : d i ≠ d j := by
    have jf : j ∉ F := fun h => H.disj _ hi _ h ij
    rw [inF _ hi]
    by_cases jr : j ∈ R
    · rw [inR _ jr]
      exact (hy _ jr).2.1.symm
    rw [out _ jf jr]
    exact fun h => jr (H.cover _ hi _ (flip ij) h.symm)
  have fromR (i j) (hi : i ∈ R) (jf : j ∉ F) (ij : Adj g i j) : d i ≠ d j := by
    have jr : j ∉ R := fun h => K.ok i j ij ((old _ hi).trans (old _ h).symm)
    rw [inR _ hi,out _ jf jr]
    exact ((hy i hi).2.2 j ij jf).symm
  refine ⟨d,⟨?_,sdiff_subset.trans K.sub,?_,?_,?_⟩,?_⟩
  · intro i j ij
    by_cases fi : i ∈ F
    · exact fromF _ _ fi ij
    by_cases fj : j ∈ F
    · exact (fromF _ _ fj (flip ij)).symm
    by_cases ri : i ∈ R
    · exact fromR _ _ ri fj ij
    by_cases rj : j ∈ R
    · exact (fromR _ _ rj fi (flip ij)).symm
    rw [out _ fi ri,out _ fj rj]
    exact K.ok i j ij
  · intro i hi
    obtain ⟨it,ir⟩ := mem_sdiff.mp hi
    have ca := K.mark i it
    have nf : i ∉ F := fun h => (H.new i h).1 ca
    exact (out _ nf ir).trans ca
  · intro i hi
    by_cases fi : i ∈ F
    · rw [inF _ fi]
      exact (H.new i fi).2
    by_cases ri : i ∈ R
    · rw [inR _ ri]
      exact (hy i ri).1
    rw [out _ fi ri]
    exact K.fit i (fun t => hi (mem_sdiff.mpr ⟨t,ri⟩))
  · intro e he i ei
    obtain ⟨et,er⟩ := mem_sdiff.mp he
    have ce := K.mark e et
    have fi : i ∉ F := fun h => er (H.cover _ h _ ei ce)
    have ri : i ∉ R := fun h => K.ok e i ei (ce.trans (old i h).symm)
    exact (out _ fi ri).trans (K.save e et i ei)
  · ext i
    rw [memActual,mem_union,mem_sdiff,memActual]
    by_cases fi : i ∈ F
    · simp [fi,inF i fi]
    by_cases ri : i ∈ R
    · simp [fi,ri,inR i ri,(hy i ri).2.1]
    simp [fi,ri,out i fi ri]

theorem Best.stops (K : Best g L a p T c) (H : Trade g L c a F R) :
    Disjoint T R ∧ R.card ≤ F.card := by
  obtain ⟨d,t,change⟩ := K.toKept.restore H
  have sub : T \ R ⊆ T := sdiff_subset
  have l := card_le_card sub
  have eq : T \ R = T := eq_of_subset_of_card_le sub (K.first _ _ t)
  have other := K.second _ _ t l
  rw [change] at other
  have bound := other.trans (card_union_le _ _)
  have cnt := card_sdiff_add_card_eq_card H.old
  refine ⟨disjoint_left.mpr ?_,by omega⟩
  intro i it ir
  have h : i ∈ T \ R := eq.symm ▸ it
  exact (mem_sdiff.mp h).2 ir

def touched (g : E → Sym2 V) (c : E → ℕ) (a : ℕ) (F : Finset E) :=
  (actual c a).filter fun i => ∃ j ∈ F, Adj g i j

theorem Best.prevent (K : Best g L a p T c) (I : Incoming g L c a F)
    (he : e ∈ T) (can : ∃ x, Choice g L c a F e x) :
    ∃ j ∈ touched g c a F, ¬∃ y, Choice g L c a F j y := by
  by_contra! none
  have H : Trade g L c a F (insert e (touched g c a F)) := by
    refine ⟨I,insert_subset (memActual.mpr (K.mark _ he)) (filter_subset ..),?_,?_⟩
    · intro j hj i ij ai
      exact mem_insert_of_mem (mem_filter.mpr ⟨memActual.mpr ai,j,hj,ij⟩)
    · intro i hi
      rcases mem_insert.mp hi with rfl | t
      · exact can
      exact none _ t
  exact disjoint_left.mp (K.stops H).1 he (mem_insert_self ..)

#print axioms Kept.restore
#print axioms Best.stops
#print axioms Best.prevent

end
end LECC.Hole.Junction
