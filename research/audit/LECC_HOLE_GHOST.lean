import LECC_HOLE_BRIDGE

/-!
# One illegal edge with a specified outside colour

A clique of changed positions forces a single use of the inserted
colour. If every neighbour of e lists a but e does not, an arbitrary
numerical order of the colours is allowed: one contact is strict.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {e f : E}

structure Outside (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a : ℕ) (e : E) : Prop where
  ok : Proper g c
  root : c e = a
  miss : a ∉ L e
  fit : ∀ i, i ≠ e → c i ∈ L i

omit [Fintype E] in
theorem Outside.off (H : Outside g L c a e) (ij : Adj g e i) : c i ≠ a :=
  fun h => H.ok e i ij (H.root.trans h.symm)

theorem Outside.near (H : Outside g L c a e) : Near g L e c :=
  ⟨fun i h => H.fit i (mem_erase.mp h).1,fun i _ j _ => H.ok i j⟩

omit [Fintype E] in
theorem Shifted.clique (H : Shifted g L a b S c) (bad : ¬ Sol g L)
    (meet : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj g i j) :
    ∃ e ∈ S, Outside g L c a e := by
  obtain ⟨e,j,z,t⟩ := H.triple bad
  refine ⟨e,t.inside,H.ok,t.start,(H.side e t.inside).2,?_⟩
  intro i ne
  have fit := H.fit i
  by_cases hi : i ∈ S
  · rw [shiftIn hi] at fit
    rcases mem_insert.mp fit with eq | h
    · exact False.elim (H.ok i e (meet _ hi _ t.inside ne) (eq.trans t.start.symm))
    exact (mem_erase.mp h).2
  rw [shiftOut hi] at fit
  exact fit

theorem Tight.isolated (D : Tight g L s B k) (miss : a ∉ L e)
    (around : ∀ i, Adj g e i → a ∈ L i) : ∃ c, Outside g L c a e := by
  obtain ⟨d,h⟩ := D.toLeast.delete e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L e).card by rw [D.size]; have := D.big; omega)
  obtain ⟨i,hi⟩ := occupied D.bad h hx
  have adj := (blockerMem.mp hi).1
  have ai := around i adj
  have diff : ¬ L e ⊆ L i := fun sub =>
    miss ((eq_of_subset_of_card_le sub (by rw [D.size,D.size])).symm ▸ ai)
  obtain ⟨b,be,bi⟩ := not_subset.mp diff
  have p : Patch g L a b {e} := by
    constructor
    · intro j hj
      rw [mem_singleton] at hj
      exact hj.symm ▸ And.intro be miss
    · intro j hj t jt f
      rw [mem_singleton] at hj
      subst j
      exact False.elim (f.2 (around _ jt))
  have touch : Touch g L a b {e} := ⟨e,mem_singleton_self _,i,adj,ai,bi⟩
  obtain ⟨c,H,_⟩ := D.obstruction p (.inl touch)
  have cl : ∀ i ∈ ({e} : Finset E), ∀ j ∈ ({e} : Finset E), i ≠ j → Adj g i j := by
    simp
  obtain ⟨j,hj,w⟩ := H.clique D.bad cl
  exact ⟨c,(mem_singleton.mp hj) ▸ w⟩

def Eligible (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (e : E) (a b : ℕ) : Prop :=
  ∀ j, Adj g e j → c j = b → a ∈ L j

/- The same true edge colouring witnesses every single replacement under the common neighbour hypothesis. -/
omit [Fintype E] in
theorem Outside.shifted (H : Outside g L c a e)
    (be : b ∈ L e) (around : ∀ i, Adj g e i → a ∈ L i) :
    Shifted g L a b {e} c := by
  refine ⟨⟨?_,?_⟩,H.ok,?_⟩
  · intro i hi
    rw [mem_singleton] at hi
    subst i
    exact ⟨be,H.miss⟩
  · intro i hi j ij h
    rw [mem_singleton] at hi
    subst i
    exact False.elim (h.2 (around _ ij))
  intro i
  by_cases hi : i = e
  · subst i
    rw [shiftIn (mem_singleton_self _),H.root]
    exact mem_insert_self ..
  rw [shiftOut (show i ∉ ({e} : Finset E) by simpa using hi)]
  exact H.fit i hi

#print axioms Shifted.clique
#print axioms Tight.isolated
#print axioms Outside.shifted

end
end LECC.Hole.Junction
