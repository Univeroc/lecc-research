import LECC_HOLE_JOINT

/-!
# Static cuts for simultaneous list requests

D can mix arbitrary sources and arbitrary subsets of their lists.
For a set W of receivers we count their room. For the remaining ones
we count actual possible joining edges once, even when they could be
used in both directions.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

variable {w h : ℕ → E → E} {D : Finset (E × ℕ)} {x y : E × ℕ} {W : Finset E}

def denied (g : E → Sym2 V) (L M : E → Finset ℕ) (a : ℕ) (D : Finset (E × ℕ)) :=
  ((D.image Prod.fst) ×ˢ (univ : Finset E)).filter fun q =>
    Adj g q.1 q.2 ∧ a ∉ L q.2 ∧ ∃ b ∈ L q.2, b ∈ M q.2 ∧ (q.1,b) ∈ D

def possible (g : E → Sym2 V) (L : E → Finset ℕ) (a : ℕ) (D : Finset (E × ℕ))
    (f : E) :=
  (nbr g univ f).filter fun j => a ∈ L j ∧
    ∃ x ∈ D, x.1 ≠ f ∧ Adj g x.1 j ∧ x.2 ∈ L j

def admissible (L : E → Finset ℕ) (T : Finset E) (D : Finset (E × ℕ)) :=
  ∀ x ∈ D, x.1 ∈ T ∧ x.2 ∈ L x.1

def Cut (g : E → Sym2 V) (L M : E → Finset ℕ) (a : ℕ) (T A : Finset E) : Prop :=
  ∀ D, admissible L T D → ∀ W ⊆ A,
    D.card ≤ (denied g L M a D).card + ((A \ W).biUnion (possible g L a D)).card +
      ∑ f ∈ W, room g L a f

def Keeps (g : E → Sym2 V) (L M : E → Finset ℕ) (c : E → ℕ) (a : ℕ)
    (T : Finset E) : Prop :=
  ∀ i ∈ T, ∀ j, Adj g i j → a ∉ L j → c j ∈ M j

theorem Guarded.refused (G : Guarded g L a T c) (keep : Keeps g L M c a T)
    (valid : admissible L T D) (hx : x ∈ D) (no : x ∉ asks g L c a T) :
    x ∈ (denied g L M a D).image (fun q => (q.1,c q.2)) := by
  obtain ⟨it,bi⟩ := valid x hx
  have miss : ¬Eligible g L c x.1 a x.2 :=
    fun el => no (memAsks.mpr (mem_filter.mpr ⟨it,bi,el⟩))
  unfold Eligible at miss
  push Not at miss
  obtain ⟨j,ij,cj,aj⟩ := miss
  refine mem_image.mpr ⟨(x.1,j),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_univ _⟩,ij,aj,x.2,cj ▸ G.mate it ij,
      cj ▸ keep _ it _ ij aj,hx⟩,?_⟩
  exact Prod.ext rfl cj

theorem Joint.canUse (H : Joint g L c a T w h) (G : Guarded g L a T c)
    (hx : x ∈ D) (ask : x ∈ asks g L c a T) :
    atPair w x ∈ possible g L a D (atPair h x) := by
  have arc := H.arc ask
  have it := (mem_filter.mp (memAsks.mp ask)).1
  exact mem_filter.mpr ⟨nbrMem.mpr ⟨mem_univ _,flip arc.second⟩,
    arc.allow,x,hx,arc.ne,arc.first,arc.use ▸ G.mate it arc.first⟩

theorem Joint.cut (H : Joint g L c a T w h) (K : Best g L a p T c)
    (G : Guarded g L a T c) (keep : Keeps g L M c a T) : Cut g L M a T (actual c a) := by
  intro D valid W sub
  let Q := D ∩ asks g L c a T
  let free := Q.filter fun x => atPair h x ∉ W
  let direct := (denied g L M a D).image fun q => (q.1,c q.2)
  have cover : D ⊆ direct ∪ free ∪ W.biUnion (assigned Q h) := by
    intro x hx
    by_cases got : x ∈ asks g L c a T
    · have hq : x ∈ Q := mem_inter.mpr ⟨hx,got⟩
      by_cases bill : atPair h x ∈ W
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,bill,mem_filter.mpr ⟨hq,rfl⟩⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,bill⟩))
    exact mem_union_left _ (mem_union_left _ (G.refused keep valid hx got))
  have range : free.image (atPair w) ⊆
      (actual c a \ W).biUnion (possible g L a D) := by
    intro j hj
    obtain ⟨x,u,rfl⟩ := mem_image.mp hj
    obtain ⟨q,n⟩ := mem_filter.mp u
    obtain ⟨hx,got⟩ := mem_inter.mp q
    exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨memActual.mpr (H.arc got).dest,n⟩,
      H.canUse G hx got⟩
  have cheap : free.card ≤ ((actual c a \ W).biUnion (possible g L a D)).card := by
    have each (x) (hx : x ∈ free) : x ∈ asks g L c a T :=
      (mem_inter.mp (mem_filter.mp hx).1).2
    exact (card_image_of_injOn (f := atPair w) (s := free)
      (fun x hx y hy => H.inj (each x hx) (each y hy))).symm.le.trans (card_le_card range)
  have cost (f) (hf : f ∈ W) : (assigned Q h f).card ≤ room g L a f :=
    Nat.le_sub_of_add_le (H.bound K inter_subset_right (memActual.mp (sub hf)))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le cheap))
      (card_biUnion_le.trans (sum_le_sum cost))))

#print axioms Guarded.refused
#print axioms Joint.canUse
#print axioms Joint.cut

end
end LECC.Hole.Junction
