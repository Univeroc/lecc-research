import LECC_HOLE_PATCH_CUT
import Mathlib.Combinatorics.Hall.Finite

/-! # A Hall bound for all edges of the distinguished matching

Deleting the last exceptional edge is not required. If a set of
legal requests has no exit, the second optimization criterion
bounds the number of members for this set. An exit gives a private
representative and hence the same bound by deletion.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s c d p q : E → ℕ} {B : Finset (V × ℕ)} {k a b r : ℕ}
  {A R S T U W X F : Finset E} {i j e f z : E}

def OpenEnd (g : E → Sym2 V) (c : E → ℕ) (a b : ℕ) (U : Finset E) : Prop :=
  ∃ j ∈ request g c b U, ∃ z ∉ U, c z = a ∧ Adj g z j

theorem Best.closedTrade (K : Best g L a p T c) (ba : b ≠ a)
    (all : U ⊆ demand g L c a b (actual c a))
    (shut : ¬OpenEnd g c a b U) : Disjoint T U ∧ U.card ≤ (request g c b U).card := by
  apply K.stops
  refine ⟨⟨?_,?_⟩,all.trans (filter_subset ..),?_,?_⟩
  · intro j hj
    obtain ⟨bj,i,hi,ij⟩ := memRequest.mp hj
    exact ⟨fun eq => ba (bj.symm.trans eq),(mem_filter.mp (all hi)).2.2 j ij bj⟩
  · intro i hi j hj ij
    exact K.ok i j ij ((memRequest.mp hi).1.trans (memRequest.mp hj).1.symm)
  · intro j hj z zj az
    exact by_contra fun no => shut ⟨j,hj,z,no,az,zj⟩
  intro i hi
  exact ⟨b,(mem_filter.mp (all hi)).2.1,ba,
    fun j ij nj eq => nj (memRequest.mpr ⟨eq,i,hi,ij⟩)⟩

theorem Best.privateBlock (K : Best g L a p T c)
    (all : U ⊆ actual c a) (ie : i ∈ U) (ij : Adj g i j)
    (nz : z ∉ U) (cz : c z = a) (zj : Adj g z j) :
    j ∉ request g c b (U.erase i) := by
  intro h
  obtain ⟨_,f,t,fj⟩ := memRequest.mp h
  obtain ⟨ne,hf⟩ := mem_erase.mp t
  have pair := third K.ok ij zj fj (memActual.mp (all ie)) cz
    (memActual.mp (all hf)) (fun eq => nz (eq ▸ ie))
  exact nz ((pair.resolve_left ne) ▸ hf)

theorem Best.hallBlock (K : Best g L a p T c) (ba : b ≠ a)
    (all : U ⊆ demand g L c a b (actual c a)) :
    U.card ≤ (request g c b U).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases op : OpenEnd g c a b U
    · obtain ⟨j,hj,z,nz,cz,zj⟩ := op
      obtain ⟨_,i,hi,ij⟩ := memRequest.mp hj
      have h := ih _ (erase_ssubset hi) ((erase_subset ..).trans all)
      have sub : request g c b (U.erase i) ⊆ (request g c b U).erase j := by
        intro e he
        obtain ⟨be,f,hf,fe⟩ := memRequest.mp he
        refine mem_erase.mpr ⟨?_,memRequest.mpr ⟨be,f,(mem_erase.mp hf).2,fe⟩⟩
        rintro rfl
        exact K.privateBlock (all.trans (filter_subset ..)) hi ij nz cz zj he
      have le := h.trans (card_le_card sub)
      have := card_erase_add_one hi
      have := card_erase_add_one hj
      omega
    exact (K.closedTrade ba all op).2

theorem Best.injectBlock (K : Best g L a p T c) (ba : b ≠ a)
    (all : U ⊆ demand g L c a b (actual c a)) :
    ∃ w : E → E, Set.InjOn w ↑U ∧ ∀ i ∈ U, Adj g i (w i) ∧ c (w i) = b := by
  let opt (i : U) := blockers g i.val c b
  have hall (J : Finset U) : J.card ≤ (J.biUnion opt).card := by
    have sub : J.image Subtype.val ⊆ U := by
      intro i t
      obtain ⟨u,_,rfl⟩ := mem_image.mp t
      exact u.property
    have h := K.hallBlock ba (sub.trans all)
    rw [card_image_of_injective J Subtype.val_injective] at h
    apply h.trans
    apply card_le_card
    intro j hj
    obtain ⟨cj,i,hi,ij⟩ := memRequest.mp hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨u,hu,blockerMem.mpr ⟨ij,cj⟩⟩
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
  let w (i : E) := if h : i ∈ U then f ⟨i,h⟩ else i
  have win (i) (hi : i ∈ U) : w i = f ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨w,?_,?_⟩
  · intro i hi j hj eq
    rw [win i hi,win j hj] at eq
    exact congrArg Subtype.val (inj eq)
  intro i hi
  rw [win i hi]
  exact blockerMem.mp (hit ⟨i,hi⟩)

#print axioms Best.hallBlock
#print axioms Best.injectBlock

end
end LECC.Hole.Junction
