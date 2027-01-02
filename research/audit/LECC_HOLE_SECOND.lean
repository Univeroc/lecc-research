import LECC_HOLE_GHOST

/-!
# A second simultaneous release around an edge with an outside colour

For a target b at e, move all b-neighbours of e to a and every
a-neighbour of those b-neighbours to a legal third choice. The third
choice may even be b, because all first-layer edges change together.
The second layer forms a matching disjoint from e.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {e f z : E}

def Front (g : E → Sym2 V) (c : E → ℕ) (e : E) (b : ℕ) (i : E) : Prop :=
  Adj g e i ∧ c i = b

def Back (g : E → Sym2 V) (c : E → ℕ) (e : E) (a b : ℕ) (j : E) : Prop :=
  c j = a ∧ ∃ i, Front g c e b i ∧ Adj g i j ∧ j ≠ e

def Free (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (e : E)
    (a b : ℕ) (j : E) (y : ℕ) : Prop :=
  y ∈ L j ∧ y ≠ a ∧ ∀ z, z ≠ e → Adj g j z → ¬Front g c e b z → c z ≠ y

def Held (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (e : E)
    (a b : ℕ) (j : E) : Prop :=
  Back g c e a b j ∧ ∀ y ∈ L j, y ≠ a →
    ∃ z, z ≠ e ∧ Adj g j z ∧ ¬Front g c e b z ∧ c z = y

omit [Fintype E] in
theorem Outside.away (H : Outside g L c a e) (t : Back g c e a b j) :
    j ≠ e ∧ ¬ Adj g e j := by
  obtain ⟨_,_,_,_,ne⟩ := id t
  exact ⟨ne,fun h => H.off h t.1⟩

omit [Fintype E] in
theorem Outside.fill (H : Outside g L c a e) (be : b ∈ L e)
    (elig : Eligible g L c e a b) (d : E → ℕ)
    (free : ∀ j, Back g c e a b j → Free g L c e a b j (d j)) :
    Sol g L := by
  let F := Front g c e b
  let A := Back g c e a b
  let p (i) := if i = e then b else if F i then a else if A i then d i else c i
  have root : p e = b := by simp [p]
  have atF (i) (h : F i) : p i = a := by
    have ne := h.1.1.symm
    simp [p,ne,h]
  have af (i) (h : A i) : ¬ F i := fun t => (H.away h).2 t.1
  have atA (i) (h : A i) : p i = d i := by simp [p,(H.away h).1,af i h,h]
  have other (i) (ne : i ≠ e) (h : ¬ F i) (n : ¬ A i) : p i = c i := by simp [p,ne,h,n]
  have ab : a ≠ b := fun eq => H.miss (eq.symm ▸ be)
  have outE (j) (t : Adj g e j) : p e ≠ p j := by
    rw [root]
    by_cases fj : F j
    · rw [atF j fj]
      exact ab.symm
    rw [other j t.1.symm fj (fun aj => (H.away aj).2 t)]
    exact fun h => fj ⟨t,h.symm⟩
  have outF (i j) (fi : F i) (ne : j ≠ e) (ij : Adj g i j) : p i ≠ p j := by
    rw [atF i fi]
    have nf : ¬ F j := fun fj => H.ok i j ij (fi.2.trans fj.2.symm)
    by_cases aj : A j
    · rw [atA j aj]
      exact (free j aj).2.1.symm
    rw [other _ ne nf aj]
    exact fun h => aj ⟨h.symm,i,fi,ij,ne⟩
  have outA (i j) (ai : A i) (ne : j ≠ e) (nf : ¬ F j) (ij : Adj g i j) :
      p i ≠ p j := by
    have na : ¬ A j := fun aj => H.ok i j ij (ai.1.trans aj.1.symm)
    rw [atA i ai,other _ ne nf na]
    exact ((free i ai).2.2 j ne ij nf).symm
  refine ⟨p,?_,?_⟩
  · intro i j ij
    by_cases ie : i = e
    · subst i; exact outE j ij
    by_cases je : j = e
    · subst j; exact (outE i (flip ij)).symm
    by_cases fi : F i
    · exact outF _ _ fi je ij
    by_cases fj : F j
    · exact (outF _ _ fj ie (flip ij)).symm
    by_cases ai : A i
    · exact outA _ _ ai je fj ij
    by_cases aj : A j
    · exact (outA _ _ aj ie fi (flip ij)).symm
    rw [other i ie fi ai,other j je fj aj]
    exact H.ok i j ij
  · intro i
    by_cases ie : i = e
    · subst i; rwa [root]
    by_cases fi : F i
    · rw [atF i fi]
      exact elig i fi.1 fi.2
    by_cases ai : A i
    · rw [atA i ai]
      exact (free _ ai).1
    rw [other i ie fi ai]
    exact H.fit i ie

omit [Fintype E] in
theorem Outside.held (H : Outside g L c a e) (be : b ∈ L e)
    (elig : Eligible g L c e a b) (bad : ¬Sol g L) :
    ∃ j, Held g L c e a b j := by
  by_contra no
  have ex : ∀ j, ∃ y, Back g c e a b j → Free g L c e a b j y := by
    intro j
    by_cases h : Back g c e a b j
    · have f : ¬∀ y ∈ L j, y ≠ a →
          ∃ z, z ≠ e ∧ Adj g j z ∧ ¬Front g c e b z ∧ c z = y :=
        fun t => no ⟨j,h,t⟩
      push Not at f
      obtain ⟨y,hy,ne,n⟩ := f
      exact ⟨y,fun _ => ⟨hy,ne,n⟩⟩
    · exact ⟨a,fun t => False.elim (h t)⟩
  choose d hd using ex
  exact bad (H.fill be elig d hd)

theorem Tight.isolatedHeld (D : Tight g L s B k) (miss : a ∉ L e)
    (around : ∀ i, Adj g e i → a ∈ L i) :
    ∃ c, Outside g L c a e ∧ ∀ b ∈ L e, ∃ j, Held g L c e a b j := by
  obtain ⟨c,H⟩ := D.isolated miss around
  exact ⟨c,H,fun _ be => H.held be (fun i adj _ => around i adj) D.bad⟩

#print axioms Outside.fill
#print axioms Outside.held
#print axioms Tight.isolatedHeld

end
end LECC.Hole.Junction
