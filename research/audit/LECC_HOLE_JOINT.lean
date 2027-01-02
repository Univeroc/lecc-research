import LECC_HOLE_ROUTE

/-!
# A single assignment for all sources and colours

Each demanded pair (source, colour) gets its own edge. For every
receiver, after discarding all edges sent to it at once, every one
of its other list colours is still visible.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

variable {w h : ℕ → E → E} {D : Finset (E × ℕ)} {x y : E × ℕ}

def asks (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a : ℕ) (T : Finset E) :=
  (T ×ˢ T.biUnion L).filter fun x => x.1 ∈ demand g L c a x.2 T

omit [Fintype E] in
@[simp] theorem memAsks :
    x ∈ asks g L c a T ↔ x.1 ∈ demand g L c a x.2 T := by
  refine ⟨fun t => (mem_filter.mp t).2,fun t => mem_filter.mpr ⟨?_,t⟩⟩
  obtain ⟨u,v,_⟩ := mem_filter.mp t
  exact mem_product.mpr ⟨u,mem_biUnion.mpr ⟨x.1,u,v⟩⟩

def atPair (w : ℕ → E → E) (x : E × ℕ) := w x.2 x.1

def assigned (D : Finset (E × ℕ)) (h : ℕ → E → E) (f : E) :=
  D.filter fun x => atPair h x = f

def wires (D : Finset (E × ℕ)) (w h : ℕ → E → E) (f : E) :=
  (assigned D h f).image (atPair w)

def Joint (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (a : ℕ)
    (T : Finset E) (w h : ℕ → E → E) : Prop :=
  ∀ b, Routes g L c a b (demand g L c a b T) (w b) (h b)

theorem Best.joint (K : Best g L a p T c)
    (init : ∀ i ∈ faults L p, p i = a) :
    ∃ w h, Joint g L c a T w h := by
  have pick (b : ℕ) : ∃ u v, Routes g L c a b (demand g L c a b T) u v := by
    by_cases ba : b = a
    · subst b
      have n : demand g L c a a T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨it,ai,_⟩ := mem_filter.mp hi
        exact ((K.guarded init).mark i it).2 ai
      rw [n]
      exact ⟨id,id,by simp,by simp,by simp,by simp⟩
    exact K.routes ba Subset.rfl
  choose w h got using pick
  exact ⟨w,h,got⟩

omit [Fintype E] in
theorem Joint.arc (H : Joint g L c a T w h) (hx : x ∈ asks g L c a T) :
    Arc g L c a x.2 x.1 (atPair w x) (atPair h x) :=
  (H x.2).arc x.1 (memAsks.mp hx)

omit [Fintype E] in
theorem Joint.inj (H : Joint g L c a T w h) :
    Set.InjOn (atPair w) ↑(asks g L c a T) := by
  rintro ⟨i,b⟩ hi ⟨j,d⟩ hj eq
  have bd : b = d := (H.arc hi).use.symm.trans ((congrArg c eq).trans (H.arc hj).use)
  subst d
  exact Prod.ext ((H b).inj (memAsks.mp hi) (memAsks.mp hj) eq) rfl

theorem Joint.reserve (H : Joint g L c a T w h) (K : Best g L a p T c)
    (sub : D ⊆ asks g L c a T) (fa : c f = a) :
    (L f).erase a ⊆ (nbr g univ f \ wires D w h f).image c := by
  intro b hb
  obtain ⟨ba,bf⟩ := mem_erase.mp hb
  have ex : ∃ i, Adj g f i ∧ c i = b ∧
      ∀ j ∈ demand g L c a b T, h b j = f → w b j ≠ i := by
    by_cases got : ∃ j ∈ demand g L c a b T, h b j = f
    · exact (H b).spare _ got bf
    obtain ⟨i,fi,ci⟩ := K.fixed fa bf ba
    exact ⟨i,fi,ci,fun j t eq => False.elim (got ⟨j,t,eq⟩)⟩
  obtain ⟨i,fi,ci,no⟩ := ex
  refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨nbrMem.mpr ⟨mem_univ _,fi⟩,?_⟩,ci⟩
  intro p
  obtain ⟨⟨j,d⟩,t,eq⟩ := mem_image.mp p
  obtain ⟨u,v⟩ := mem_filter.mp t
  have db : d = b := (H.arc (sub u)).use.symm.trans ((congrArg c eq).trans ci)
  subst d
  exact no j (memAsks.mp (sub u)) v eq

theorem Joint.bound (H : Joint g L c a T w h) (K : Best g L a p T c)
    (sub : D ⊆ asks g L c a T) (fa : c f = a) :
    (assigned D h f).card + ((L f).erase a).card ≤ (nbr g univ f).card := by
  have s : assigned D h f ⊆ asks g L c a T := (filter_subset ..).trans sub
  have seg : wires D w h f ⊆ nbr g univ f := by
    intro j hj
    obtain ⟨x,t,rfl⟩ := mem_image.mp hj
    have m := (H.arc (s t)).second
    rw [(mem_filter.mp t).2] at m
    exact nbrMem.mpr ⟨mem_univ _,flip m⟩
  have n : (wires D w h f).card = (assigned D h f).card :=
    card_image_of_injOn fun _ hx _ hy => H.inj (s hx) (s hy)
  have keep := (card_le_card (H.reserve K sub fa)).trans card_image_le
  have count := card_sdiff_add_card_eq_card seg
  omega

#print axioms Best.joint
#print axioms Joint.inj
#print axioms Joint.reserve
#print axioms Joint.bound

end
end LECC.Hole.Junction
