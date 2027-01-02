import LECC_HOLE_SECOND

/-!
# A simultaneous load bound for different target colours

Subtract the entire set of charged first-layer positions before
counting the k-1 witnesses at a second-layer edge. A different
conclusion for each target colour in isolation would not suffice.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c : E → ℕ} {e f z : E}

def charges (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (e : E)
    (a : ℕ) (j : E) :=
  (L e).filter fun b => Held g L c e a b j

def paid (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (e : E)
    (a : ℕ) (j : E) :=
  (nbr g univ j).filter fun i => Adj g e i ∧ c i ∈ charges g L c e a j

def shared (g : E → Sym2 V) (e j : E) :=
  nbr g univ e ∩ nbr g univ j

theorem paidSub : paid g L c e a j ⊆ shared g e j := by
  intro i h
  obtain ⟨ij,ei,_⟩ := mem_filter.mp h
  exact mem_inter.mpr ⟨nbrMem.mpr ⟨mem_univ _,ei⟩,ij⟩

theorem payBound : (charges g L c e a j).card ≤ (paid g L c e a j).card := by
  suffices h : charges g L c e a j ⊆ (paid g L c e a j).image c from
    (card_le_card h).trans card_image_le
  intro b t
  obtain ⟨i,⟨ei,ci⟩,ij,_⟩ := (mem_filter.mp t).2.1.2
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨nbrMem.mpr ⟨mem_univ _,flip ij⟩,ei,
    ci.symm ▸ t⟩,ci⟩

theorem remaining (h : (charges g L c e a j).Nonempty) :
    (L j).erase a ⊆ ((nbr g univ j \ paid g L c e a j).image c) := by
  intro y hy
  obtain ⟨ne,ly⟩ := mem_erase.mp hy
  obtain ⟨b,hb⟩ := h
  by_cases yq : y ∈ charges g L c e a j
  · obtain ⟨z,_,jz,nz,cz⟩ := (mem_filter.mp yq).2.2 y ly ne
    exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨nbrMem.mpr ⟨mem_univ _,jz⟩,
      fun p => nz ⟨(mem_filter.mp p).2.1,cz⟩⟩,cz⟩
  obtain ⟨z,_,jz,_,cz⟩ := (mem_filter.mp hb).2.2 y ly ne
  exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨nbrMem.mpr ⟨mem_univ _,jz⟩,
    fun p => yq (cz ▸ (mem_filter.mp p).2.2)⟩,cz⟩

def slots (g : E → Sym2 V) (e : E) (k : ℕ) (j : E) :=
  min (shared g e j).card ((nbr g univ j).card - (k - 1))

theorem capacity (sz : (L j).card = k) :
    (charges g L c e a j).card ≤ slots g e k j := by
  refine le_min (payBound.trans (card_le_card paidSub)) ?_
  by_cases h : (charges g L c e a j).Nonempty
  · have keep := (card_le_card (remaining h)).trans card_image_le
    have inside : paid g L c e a j ⊆ nbr g univ j := filter_subset ..
    have cnt := card_sdiff_add_card_eq_card inside
    have bound : (charges g L c e a j).card ≤ (paid g L c e a j).card := payBound
    have low : k - 1 ≤ ((L j).erase a).card := by
      by_cases aj : a ∈ L j
      · rw [card_erase_of_mem aj,sz]
      rw [erase_eq_of_notMem aj,sz]
      omega
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

def anchors (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ) (e : E) (a : ℕ) :=
  univ.filter fun j => (charges g L c e a j).Nonempty

structure Packing (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (a k : ℕ)
    (T : Finset E) : Prop where
  apart : ∀ i ∈ T, i ≠ e ∧ ¬ Adj g e i
  allowed : ∀ i ∈ T, a ∈ L i
  matching : ∀ i ∈ T, ∀ j ∈ T, ¬Adj g i j
  bound : k ≤ ∑ i ∈ T, slots g e k i

theorem Outside.pack (H : Outside g L c a e) (bad : ¬Sol g L)
    (sz : ∀ i, (L i).card = k) (around : ∀ i, Adj g e i → a ∈ L i) :
    Packing g L e a k (anchors g L c e a) := by
  have info (j) (hj : j ∈ anchors g L c e a) :
      c j = a ∧ j ≠ e ∧ ¬ Adj g e j := by
    obtain ⟨_,hb⟩ := (mem_filter.mp hj).2
    have back := (mem_filter.mp hb).2.1
    exact ⟨back.1,H.away back⟩
  refine ⟨fun i hi => (info _ hi).2,?_,?_,?_⟩
  · intro i hi
    exact (info i hi).1 ▸ H.fit i (info i hi).2.1
  · intro i hi j hj adj
    exact H.ok i j adj ((info i hi).1.trans (info j hj).1.symm)
  · have sub : L e ⊆ (anchors g L c e a).biUnion (charges g L c e a) := by
      intro b hb
      obtain ⟨j,h⟩ := H.held hb (fun i ij _ => around i ij) bad
      have t : b ∈ charges g L c e a j := mem_filter.mpr ⟨hb,h⟩
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,b,t⟩,t⟩
    calc
      k = (L e).card := (sz e).symm
      _ ≤ _ := card_le_card sub
      _ ≤ ∑ i ∈ anchors g L c e a, (charges g L c e a i).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun i _ => capacity (sz i)

theorem Tight.packing (D : Tight g L s B k) (miss : a ∉ L e)
    (around : ∀ i, Adj g e i → a ∈ L i) : ∃ T, Packing g L e a k T := by
  obtain ⟨c,w⟩ := D.isolated miss around
  exact ⟨_,w.pack D.bad D.size around⟩

#print axioms remaining
#print axioms capacity
#print axioms Outside.pack
#print axioms Tight.packing

end
end LECC.Hole.Junction
