import LECC_HOLE_CENTERGREEN

/-! # Cutting the red and blue subgraph at the three tips and the centre -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}


structure Band (l : E → U) (r : E → V) (G M K : Finset E) (u : U) : Prop where
  red : Red l r G M u
  high : u ∈ core l G
  redIn : M ⊆ K
  sub : K ⊆ G
  count : ∀ v ∈ G.image l, (pile l K v).card + (if v = u then 0 else 1) = (pile l G v).card
  right : ∀ v ∈ G.image r, (pile r K v).card = 2

theorem Red.band (d : Red l r G M u) (h : u ∈ core l G) : ∃ K, Band l r G M K u := by
  obtain ⟨I,sub,a,b⟩ := d.green
  have s : I ⊆ G := sub.trans sdiff_subset
  refine ⟨G \ I,d,h,fun e he => mem_sdiff.mpr ⟨d.sub he,
    fun ie => (mem_sdiff.mp (sub ie)).2 he⟩,sdiff_subset,?_,?_⟩
  · intro v hv
    have c := pileSubCount l v s
    rwa [a v hv] at c
  intro v hv
  have c := pileSubCount r v s
  rw [b v hv,d.shape.right _ hv] at c
  omega

def endsAt (l : E → U) (G K : Finset E) (u : U) :=
  K.filter fun i => l i = u ∨ l i ∈ tips l G

theorem endAt : e ∈ endsAt l G K u ↔ e ∈ K ∧ (l e = u ∨ l e ∈ tips l G) := mem_filter

namespace Band

variable (d : Band l r G M K u)
include d

theorem kRoot : pile l K u = pile l G u :=
  eq_of_subset_of_card_le (pileSub _ _ d.sub) (by
    have c := d.count u d.red.root
    rw [ite_eq_left rfl,Nat.add_zero] at c
    exact c.ge)

theorem mRoot : pile l M u = pile l G u :=
  eq_of_subset_of_card_le (pileSub _ _ d.red.sub) (by
    have c := d.red.left u d.red.root
    rw [ite_eq_left rfl,Nat.add_zero] at c
    exact c.ge)

theorem center (hi : i ∈ G) (eq : l i = u) : i ∈ M :=
  (atPile.mp (show i ∈ pile l M u by rw [d.mRoot]; exact atPile.mpr ⟨hi,eq⟩)).1

theorem other (vt : v ∈ tips l G) : v ≠ u :=
  fun eq => coreNotTip d.high (eq ▸ vt)

theorem tip (vt : v ∈ tips l G) : (pile l K v).card = 1 ∧ (pile l M v).card = 0 := by
  obtain ⟨hv,ct⟩ := tipMem.mp vt
  have a := d.count _ hv
  have b := d.red.left _ hv
  rw [ite_eq_right (d.other vt),ct] at a b
  omega

theorem openTip (vt : v ∈ tips l G) : ∃ i ∈ K, l i = v := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pile l K v).card by rw [(d.tip vt).1]; decide)
  exact ⟨i,atPile.mp hi⟩

theorem blueTip (vt : l i ∈ tips l G) : i ∉ M := by
  intro m
  have pos := card_pos.mpr (show (pile l M (l i)).Nonempty from ⟨i,atPile.mpr ⟨m,rfl⟩⟩)
  rw [(d.tip vt).2] at pos
  exact Nat.lt_irrefl _ pos

theorem inner (h : i ∈ K \ endsAt l G K u) :
    l i ≠ u ∧ l i ∈ core l G ∧ (pile l K (l i)).card = 2 ∧ (pile l M (l i)).card = 1 := by
  obtain ⟨ki,ni⟩ := mem_sdiff.mp h
  have nn : ¬(l i = u ∨ l i ∈ tips l G) := fun t => ni (endAt.mpr ⟨ki,t⟩)
  obtain ⟨nu,nt⟩ := not_or.mp nn
  have hv := inImage l (d.sub ki)
  have core := (d.red.shape.tip_or hv).resolve_left nt
  have a := d.count _ hv
  have b := d.red.left _ hv
  rw [ite_eq_right nu,(coreMem.mp core).2] at a b
  exact ⟨nu,core,by omega,by omega⟩

theorem mesh : Mesh r l K (endsAt l G K u) := by
  refine ⟨filter_subset ..,fun _ hi => d.right _ (inImage r (d.sub hi)),?_⟩
  intro i hi
  have same : pile l (K \ endsAt l G K u) (l i) = pile l K (l i) := by
    apply Subset.antisymm (pileSub _ _ sdiff_subset)
    intro e he
    obtain ⟨ke,eq⟩ := atPile.mp he
    refine atPile.mpr ⟨mem_sdiff.mpr ⟨ke,?_⟩,eq⟩
    intro h
    exact (mem_sdiff.mp hi).2 (endAt.mpr ⟨(mem_sdiff.mp hi).1,eq ▸ (endAt.mp h).2⟩)
  rw [same]
  exact (d.inner hi).2.2.1

end Band

#print axioms Band.mesh

end
end LECC.Splice

