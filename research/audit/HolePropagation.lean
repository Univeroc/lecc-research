import LocalStar

/-!
One empty edge. The two endpoint sets use the same actual colour names.
Nothing here assumes the list-edge-colouring conjecture.
-/
open LECC.General Finset
open scoped Classical
namespace LECC.HolePropagation
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
  {f h : E → ℕ} {i j : E} {v w : V} {k : ℕ}

def Done (g : E → Sym2 V) (L : E → Finset ℕ) : Prop :=
  ∃ f, Proper g f ∧ ∀ e, f e ∈ L e

structure Hole (g : E → Sym2 V) (L : E → Finset ℕ) (i : E) (f : E → ℕ) : Prop where
  inside : ∀ a, a ≠ i → f a ∈ L a
  distinct : ∀ a, a ≠ i → ∀ b, b ≠ i → Adj g a b → f a ≠ f b

def Offers (g : E → Sym2 V) (L : E → Finset ℕ) (i : E) (f : E → ℕ) (j : E) : Prop :=
  Adj g i j ∧ f j ∈ L i ∧ ∀ b, Adj g i b → f b = f j → b = j

theorem fill (hf : Hole g L i f) {x : ℕ} (xl : x ∈ L i)
    (free : ∀ b, Adj g i b → f b ≠ x) : Done g L := by
  refine ⟨fun a => if a = i then x else f a,?_,?_⟩
  · intro a b ab
    by_cases ha : a = i
    · subst a
      simpa [ab.1.symm] using (free b ab).symm
    by_cases hb : b = i
    · subst b
      obtain ⟨ne,u,au,bu⟩ := ab
      simpa [ha] using free a ⟨ne.symm,u,bu,au⟩
    simpa [ha,hb] using hf.distinct a ha b hb ab
  · intro a
    by_cases ha : a = i
    · simpa [ha] using xl
    simpa [ha] using hf.inside a ha

theorem slide (hf : Hole g L i f) (give : Offers g L i f j) :
    Hole g L j (fun a => if a = i then f j else f a) := by
  constructor
  · intro a _
    by_cases ha : a = i
    · simpa [ha] using give.2.1
    simpa [ha] using hf.inside a ha
  · intro a aj b bj ab
    by_cases ai : a = i
    · subst a
      simpa [ab.1.symm] using (show f j ≠ f b from fun eq =>
        bj (give.2.2 b ab eq.symm))
    by_cases bi : b = i
    · subst b
      obtain ⟨ne,u,au,iu⟩ := ab
      simpa [ai] using (show f a ≠ f j from fun eq =>
        aj (give.2.2 a ⟨ne.symm,u,iu,au⟩ eq))
    simpa [ai,bi] using hf.distinct a ai b bi ab

theorem reverseOffer (hf : Hole g L i f) (give : Offers g L i f j) :
    Offers g L j (fun a => if a = i then f j else f a) i := by
  obtain ⟨⟨ne,u,iu,ju⟩,_,_⟩ := give
  refine ⟨⟨ne.symm,u,ju,iu⟩,by simpa using hf.inside j ne.symm,?_⟩
  intro a ja eq
  by_contra ai
  exact hf.distinct j ne.symm a ai ja (by simpa [ai] using eq.symm)

/-- Only j, among neighbours of the current hole, need have changed. -/
theorem crossFill (hh : Hole g L i h) (give : Offers g L i f j)
    (change : h j ≠ f j)
    (agree : ∀ b, Adj g i b → b ≠ j → h b = f b) : Done g L := by
  apply fill hh give.2.1
  intro b ib eq
  by_cases bj : b = j
  · exact change (bj ▸ eq)
  exact bj (give.2.2 b ib ((agree b ib bj).symm.trans eq))

section
variable [Fintype E]

def used (g : E → Sym2 V) (i : E) (f : E → ℕ) (v : V) : Finset ℕ :=
  ((univ.erase i).filter fun j => v ∈ g j).image f

theorem mem_used {x : ℕ} : x ∈ used g i f v ↔
    ∃ j, j ≠ i ∧ v ∈ g j ∧ f j = x := by
  simp [used,and_assoc]

theorem used_lt {c : E → ℕ} (hc : Proper g c) (ck : ∀ a, c a < k)
    (vi : v ∈ g i) : (used g i f v).card < k := by
  let S := (univ.erase i).filter fun a => v ∈ g a
  have inj : Set.InjOn c (↑S) := by
    intro a ha b hb eq
    by_contra ne
    exact hc a b ⟨ne,v,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩ eq
  have sub : S.image c ⊆ (range k).erase (c i) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,va⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨hc a i ⟨(mem_erase.mp hi).1,v,va,vi⟩,mem_range.mpr (ck a)⟩
  have bound := (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_range.mpr (ck i)))
  rw [card_image_of_injOn inj,card_range] at bound
  exact lt_of_le_of_lt (card_image_le (f := f) (s := S)) bound

/-- At either endpoint there is a donor avoiding the other endpoint.
Parallel edges are allowed, but cannot be these donors. -/
theorem exitAt {c : E → ℕ} (hc : Proper g c) (ck : ∀ a, c a < k)
    (hf : Hole g L i f) (bad : ¬ Done g L) (size : (L i).card = k)
    (ends : g i = s(v,w)) :
    ∃ j, v ∈ g j ∧ w ∉ g j ∧ Offers g L i f j := by
  have small : (used g i f w).card < (L i).card := by
    rw [size]
    exact used_lt hc ck (by rw [ends]; simp)
  obtain ⟨x,xl,xw⟩ := exists_mem_notMem_of_card_lt_card small
  have atV (a : E) (ia : Adj g i a) (eq : f a = x) : v ∈ g a ∧ w ∉ g a := by
    have aw : w ∉ g a := fun z => xw (mem_used.mpr ⟨a,ia.1.symm,z,eq⟩)
    obtain ⟨_,u,iu,au⟩ := ia
    rw [ends,Sym2.mem_iff] at iu
    rcases iu with rfl | rfl
    · exact ⟨au,aw⟩
    · exact (aw au).elim
  have witness : ∃ j, Adj g i j ∧ f j = x := by
    by_contra no
    exact bad (fill hf xl (fun a ha eq => no ⟨a,ha,eq⟩))
  obtain ⟨j,ij,jx⟩ := witness
  obtain ⟨vj,wj⟩ := atV j ij jx
  refine ⟨j,vj,wj,ij,by simpa [jx] using xl,?_⟩
  intro b ib eq
  by_contra bj
  exact hf.distinct b ib.1.symm j ij.1.symm
    ⟨bj,v,(atV b ib (eq.trans jx)).1,vj⟩ eq

end

/-- The same two edge identities carry the same two names, in reverse order. -/
structure SwapAt (b d : E) (f h : E → ℕ) : Prop where
  left : h b = f d
  right : h d = f b
  different : f b ≠ f d
  rest : ∀ a, a ≠ b → a ≠ d → h a = f a

variable {b d : E}

theorem through (s : SwapAt b d f h) (give : Offers g L i f j)
    (same : Adj g i b ↔ Adj g i d) (jb : j ≠ b) (jd : j ≠ d) :
    Offers g L i h j := by
  have eq := s.rest j jb jd
  refine ⟨give.1,eq.symm ▸ give.2.1,?_⟩
  intro a ia e
  rw [eq] at e
  by_cases ab : a = b
  · subst a
    exact (jd (give.2.2 d (same.mp ia) (s.left.symm.trans e)).symm).elim
  by_cases ad : a = d
  · subst a
    exact (jb (give.2.2 b (same.mpr ia) (s.right.symm.trans e)).symm).elim
  exact give.2.2 a ia ((s.rest a ab ad).symm.trans e)

/-- A trace of real slides with the two changed edges held aside.
Only the receiving hole before each slide must see both of them or neither. -/
inductive Trace (g : E → Sym2 V) (L : E → Finset ℕ) (b d : E) :
    E → (E → ℕ) → E → (E → ℕ) → Prop
  | stay {i : E} {f : E → ℕ} : Trace g L b d i f i f
  | step {i : E} {f : E → ℕ} {j a : E} {t : E → ℕ} (give : Offers g L i f j)
      (ib : i ≠ b) (id' : i ≠ d) (jb : j ≠ b) (jd : j ≠ d)
      (same : Adj g i b ↔ Adj g i d)
      (tail : Trace g L b d j (fun x => if x = i then f j else f x) a t) :
      Trace g L b d i f a t

theorem paired {a : E} {t : E → ℕ} (tr : Trace g L b d i f a t)
    (hf : Hole g L i f) (hh : Hole g L i h) (s : SwapAt b d f h) :
    Hole g L a t ∧ ∃ z, Hole g L a z ∧ SwapAt b d t z := by
  induction tr generalizing h with
  | stay => exact ⟨hf,h,hh,s⟩
  | @step i f j a t give ib id' jb jd same _ ih =>
    have give' := through s give same jb jd
    refine ih (slide hf give) (slide hh give') ?_
    constructor
    · simpa [ib.symm,id'.symm] using s.left
    · simpa [ib.symm,id'.symm] using s.right
    · simpa [ib.symm,id'.symm] using s.different
    · intro x xb xd
      simp only [s.rest j jb jd,s.rest x xb xd]

theorem traceRescue {a : E} {t : E → ℕ} (tr : Trace g L b d i f a t)
    (hf : Hole g L i f) (hh : Hole g L i h) (s : SwapAt b d f h)
    (touch : (Offers g L a t b ∧ ¬ Adj g a d) ∨ (Offers g L a t d ∧ ¬ Adj g a b)) :
    Done g L := by
  obtain ⟨_,z,hz,sw⟩ := paired tr hf hh s
  rcases touch with ⟨yes,no⟩ | ⟨yes,no⟩
  · exact crossFill hz yes (by rw [sw.left]; exact sw.different.symm)
      (fun q aq qb => sw.rest q qb (fun eq => no (eq ▸ aq)))
  · exact crossFill hz yes (by rw [sw.right]; exact sw.different)
      (fun q aq qd => sw.rest q (fun eq => no (eq ▸ aq)) qd)

#print axioms through
#print axioms paired
#print axioms traceRescue

#print axioms fill
#print axioms slide
#print axioms reverseOffer
#print axioms crossFill
#print axioms exitAt
end
end LECC.HolePropagation
