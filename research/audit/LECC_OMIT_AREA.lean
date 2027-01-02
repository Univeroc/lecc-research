import LECC_OMIT_TAKE

/-! # Vertex regions and the number of their internal edges -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

/-- A vertex set closed under an edge set. -/
def Seal (g : E → Sym2 V) (H : Finset E) (J : Finset V) : Prop :=
  ∀ e ∈ H, ∀ v ∈ J, v ∈ g e → ∀ u ∈ g e, u ∈ J

def inside (g : E → Sym2 V) (H : Finset E) (J : Finset V) : Finset E :=
  H.filter fun e => ∃ v ∈ J, v ∈ g e

variable [Fintype V]

def area (g : E → Sym2 V) (H : Finset E) (v : V) :=
  univ.filter fun u => ∀ J, v ∈ J → Seal g H J → u ∈ J

theorem home : v ∈ area g H v := mem_filter.mpr ⟨mem_univ _,fun _ h _ => h⟩

theorem areaSub (hi : v ∈ J) (cl : Seal g H J) : area g H v ⊆ J :=
  fun _ hu => (mem_filter.mp hu).2 J hi cl

theorem sealArea : Seal g H (area g H v) := by
  intro e he x hx xe y ye
  exact mem_filter.mpr ⟨mem_univ _,fun J vj cl =>
    cl e he x (areaSub vj cl hx) xe y ye⟩

theorem areaStep (t : e ∈ H) (ve : v ∈ g e) (ue : u ∈ g e) :
    area g H v = area g H u := by
  exact Subset.antisymm (areaSub (sealArea _ t _ home ue _ ve) sealArea)
    (areaSub (sealArea _ t _ home ve _ ue) sealArea)

theorem areaSame (hi : u ∈ area g H v) : area g H u = area g H v := by
  have back : v ∈ area g H u := by
    by_contra no
    have cl : Seal g H (univ \ area g H u) := by
      intro e he x hx xe y ye
      exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (mem_sdiff.mp hx).2 (sealArea e he y h ye x xe)⟩
    exact (mem_sdiff.mp (areaSub (mem_sdiff.mpr ⟨mem_univ _,no⟩) cl hi)).2 home
  exact Subset.antisymm (areaSub hi sealArea) (areaSub back sealArea)

theorem areaMono (s : H ⊆ F) : area g H v ⊆ area g F v :=
  areaSub home (fun _ h => sealArea _ (s h))

theorem areaTree (g : E → Sym2 V) (H : Finset E) (v : V) :
    (area g H v).card ≤ (inside g H (area g H v)).card + 1 := by
  let J := area g H v
  let span (X : Finset V) := H.filter fun i => ∀ w ∈ g i, w ∈ X
  let grow := J.powerset.filter fun X => v ∈ X ∧ X.card ≤ (span X).card + 1
  have one : {v} ∈ grow := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr home),mem_singleton_self _,by simp⟩
  obtain ⟨X,hx,mx⟩ := exists_max_image grow Finset.card ⟨_,one⟩
  obtain ⟨xsub,vx,small⟩ := mem_filter.mp hx
  rw [mem_powerset] at xsub
  have cl : Seal g H X := by
    intro e he u hu ue w we
    by_contra out
    have ne : u ≠ w := fun p => out (p ▸ hu)
    have grow1 : span X ⊂ span (insert w X) := by
      refine ⟨?_,?_⟩
      · intro j hj
        obtain ⟨jh,rest⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨jh,fun z hz => mem_insert_of_mem (rest z hz)⟩
      intro revs
      have ei : e ∈ span (insert w X) := by
        refine mem_filter.mpr ⟨he,?_⟩
        intro z hz
        rw [(Sym2.mem_and_mem_iff ne).mp ⟨ue,we⟩,Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact mem_insert_of_mem hu
        exact mem_insert_self ..
      exact out ((mem_filter.mp (revs ei)).2 _ we)
    have plus := card_lt_card grow1
    have step : insert w X ∈ grow := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (sealArea e he u (xsub hu) ue w we) xsub),
        mem_insert_of_mem vx,by rw [card_insert_of_notMem out]; omega⟩
    have less := mx _ step
    rw [card_insert_of_notMem out] at less
    omega
  have eq : X = J := Subset.antisymm xsub (areaSub vx cl)
  have sub : span X ⊆ inside g H J := by
    intro i hi
    obtain ⟨ih,p⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ih,_,xsub (p _ (Sym2.out_fst_mem _)),Sym2.out_fst_mem _⟩
  change J.card ≤ (inside g H J).card + 1
  exact (congrArg Finset.card eq.symm).le.trans (small.trans
    (Nat.add_le_add_right (card_le_card sub) _))

#print axioms areaSame
#print axioms areaTree

end
end LECC.OmitRows
