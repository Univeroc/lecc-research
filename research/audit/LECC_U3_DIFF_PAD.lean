import LECC_U3_DIFF_BONUS
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L D : Lists n}
    {b : Row n} {i : Col n} {M N H : Finset (Row n)} {y : Row n → Word n}
    {E : Col n → Finset ℕ}

structure Pad (L D : Lists n) (N : Finset (Row n)) (z : Row n → Word n) (x : Word n) : Prop where
  size : Normalize.lengths D
  fixed : Fixed D univ
  keep : ∀ b ∈ N, ∀ i, D (b,i) = L (b,i)
  aux : ∀ b ∉ N, Function.Injective (z b) ∧ ∀ i, avail D b i = {z b i} ∧ z b i ≠ x i

theorem padding (hn : 2 ≤ n) (sz : Normalize.lengths L) (fixed : Fixed L N) (x : Word n) :
    ∃ D z, Pad L D N z x := by
  let A := univ.biUnion L ∪ univ.image x
  let m := A.sup id + 1
  let f (b : Row n) (t : ℕ) := m + Nat.pair b.val t
  have inj (b d : Row n) (u v) (e : f b u = f d v) : b = d ∧ u = v := by
    obtain ⟨p,q⟩ := Nat.pair_eq_pair.mp (Nat.add_left_cancel e)
    exact ⟨Fin.ext p,q⟩
  have fresh (b t) : f b t ∉ A := by
    intro hit
    have le : f b t ≤ A.sup id := le_sup (f := id) hit
    unfold f m at le
    omega
  let C (b) := (range n).image (f b)
  let z (b : Row n) (i : Col n) := f b (n+i.val)
  have zi (b) : Function.Injective (z b) := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (inj b b _ _ eq).2)
  have spare (b i) : z b i ∉ C b := by
    intro hit
    obtain ⟨t,mt,e⟩ := mem_image.mp hit
    have := (inj b b t (n+i.val) e).2
    rw [mem_range] at mt
    omega
  let D : Lists n := fun e => if e.1 ∈ N then L e else insert (z e.1 e.2) (C e.1)
  have orig (b) (mb : b ∈ N) (i) : D (b,i) = L (b,i) := ite_eq_left mb
  have add (b) (mb : b ∉ N) (i) : D (b,i) = insert (z b i) (C b) := ite_eq_right mb
  have src (b) (mb : b ∉ N) (i a) (ma : a ∈ D (b,i)) : ∃ t, f b t = a := by
    rw [add b mb] at ma
    rcases mem_insert.mp ma with e|m
    · exact ⟨_,e.symm⟩
    obtain ⟨t,_,eq⟩ := mem_image.mp m
    exact ⟨_,eq⟩
  have apart (b d) (mb : b ∉ N) (bd : b ≠ d) (i) : D (b,i) ∩ D (d,i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ma
    obtain ⟨e,w⟩ := mem_inter.mp ma
    obtain ⟨t,rfl⟩ := src _ mb _ _ e
    by_cases md : d ∈ N
    · rw [orig d md] at w
      exact fresh b t (mem_union.mpr (.inl (mem_biUnion.mpr ⟨_,mem_univ _,w⟩)))
    obtain ⟨v,h⟩ := src _ md _ _ w
    exact bd (inj b d _ _ h.symm).1
  refine ⟨D,z,?_,?_,orig,?_⟩
  · rintro ⟨b,i⟩
    by_cases mb : b ∈ N
    · rw [orig b mb,sz]
    rw [add b mb,card_insert_of_notMem (spare b i)]
    unfold C
    rw [card_image_of_injective _ (show Function.Injective (f b) from
      fun u v e => (inj b b u v e).2),card_range]
  · intro b _ d _ ne i j
    by_cases mb : b ∈ N
    · by_cases md : d ∈ N
      · rw [orig b mb,orig d md,orig b mb,orig d md,fixed _ mb _ md ne]
      rw [inter_comm,apart d b md ne.symm,inter_comm,apart d b md ne.symm]
    rw [apart b d mb ne,apart b d mb ne]
  intro b mb
  have eq : base D b = C b := by
    ext a
    rw [mem_base]
    constructor
    · intro all
      by_contra no
      have forced (i) : a = z b i := by
        have m := all i
        rw [add b mb] at m
        exact (mem_insert.mp m).resolve_right no
      have diff : (0 : Col n) ≠ ⟨1,by omega⟩ := by
        intro e
        have := congrArg Fin.val e
        simp at this
      exact diff (zi b ((forced _).symm.trans (forced _)))
    intro hit i
    rw [add b mb]
    exact mem_insert_of_mem hit
  refine ⟨zi b,fun i => ⟨?_,?_⟩⟩
  · rw [avail,eq,add b mb]
    ext a
    rw [mem_sdiff,mem_singleton,mem_insert]
    exact ⟨fun h => h.1.resolve_right h.2,by rintro rfl; exact ⟨Or.inl rfl,spare b i⟩⟩
  intro hit
  exact fresh b (n+i.val) (mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,hit.symm⟩)))

#print axioms padding
end U3DiffPrivate.RowCore
end
