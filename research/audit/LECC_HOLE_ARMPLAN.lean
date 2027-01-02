import LECC_HOLE_ARMBOTH

/-! # Left and right counts after the two changes -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}
variable {H₁ H₂ : Finset V} {R R' : Prop}
variable {H₀ : Finset V} {Q : U → Prop}

structure Plan (l : E → U) (r : E → V) (G N : Finset E) (u : U) (Q : U → Prop)
    (H : Finset V) : Prop where
  shape : Shape l r G
  root : u ∈ core l G
  sub : N ⊆ G
  high : H ⊆ G.image r
  left : ∀ v ∈ G.image l, (pile l N v).card = if v ∈ core l G ∨ Q v then 1 else 0
  right : ∀ v ∈ G.image r, (pile r N v).card = if v ∈ H then 0 else 1
  stripe : ∃ I ⊆ G \ N, (∀ v ∈ G.image l, (pile l I v).card = if v = u then 0 else 1) ∧
    ∀ v ∈ G.image r, (pile r I v).card = 1

namespace Toggles

variable (d : Band l r G M K u) (h' : Toggles l r G M K u Q D H₀)
include d h'

theorem root : (pile l (toggle M K D) u).card = 1 := by
  have same : pile l (toggle M K D) u = pile l K u \ pile l D u := by
    ext i
    rw [mem_sdiff,atPile,atPile,atPile,toggleMem]
    have mi (hi : i ∈ K) (eq : l i = u) : i ∈ M := d.center (d.sub hi) eq
    grind
  have h := pileSubCount l u h'.sub
  rw [pileDiff,h'.two,d.kRoot,(coreMem.mp d.high).2] at h
  rw [same,d.kRoot]
  omega

theorem left (hv : v ∈ G.image l) : (pile l (toggle M K D) v).card =
    if v ∈ core l G ∨ Q v then 1 else 0 := by
  by_cases vu : v = u
  · subst v
    rw [h'.root d,ite_eq_left (.inl d.high)]
  rcases d.red.shape.tip_or hv with vt|vc
  · have nc : v ∉ core l G := fun h => coreNotTip h vt
    have same (e) (ke : e ∈ K) (ev : l e = v) :
        e ∈ toggle M K D ↔ Q v := by
      have tip : l e ∈ tips l G := ev.symm ▸ vt
      have nm := d.blueTip tip
      simp only [toggleMem,ke,h'.tip e ke tip,nm,ev,true_and,iff_false,not_not]
    by_cases q : Q v
    · have eq : pile l (toggle M K D) v = pile l K v := by
        apply Subset.antisymm (pileSub _ _ (filter_subset ..))
        intro e he
        obtain ⟨ke,ev⟩ := atPile.mp he
        exact atPile.mpr ⟨(same e ke ev).mpr q,ev⟩
      rw [eq,(d.tip vt).1,ite_eq_left (.inr q)]
    rw [ite_eq_right (not_or.mpr ⟨nc,q⟩),card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨te,ev⟩ := atPile.mp he
    exact q ((same e (toggleMem.mp te).1 ev).mp te)
  rw [ite_eq_left (.inl vc)]
  have ck := d.count _ hv
  have cm := d.red.left _ hv
  rw [ite_eq_right vu,(coreMem.mp vc).2] at ck cm
  have inside (i) (hi : i ∈ K) (iv : l i = v) : i ∈ K \ endsAt l G K u :=
    mem_sdiff.mpr ⟨hi,fun he => (not_or.mpr ⟨vu,coreNotTip vc⟩) (iv ▸ (endAt.mp he).2)⟩
  exact toggleOne _ _ (by omega) (by omega) d.redIn (fun i hi j hj iv jv =>
    h'.inner (inside i hi iv) (inside j hj jv) (iv.trans jv.symm))

theorem right (hv : X ∈ G.image r) : (pile r (toggle M K D) X).card =
    if X ∈ H₀ then 0 else 1 := by
  by_cases xh : X ∈ H₀
  · rw [ite_eq_left xh,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨te,ev⟩ := atPile.mp he
    obtain ⟨ke,ne⟩ := toggleMem.mp te
    exact ne (h'.high ke (ev.symm ▸ xh))
  rw [ite_eq_right xh]
  exact toggleOne _ _ (d.right _ hv) (d.red.right _ hv) d.redIn
    (fun _ hi _ hj iv jv => h'.side hi hj (iv.trans jv.symm) (fun h => xh (iv ▸ h)))

theorem plan : Plan l r G (toggle M K D) u Q H₀ := by
  refine ⟨d.red.shape,d.high,(filter_subset ..).trans d.sub,h'.pool.trans (image_mono _ d.sub),
    fun _ hv => h'.left d hv,fun _ hv => h'.right d hv,G \ K,?_,?_,?_⟩
  · intro i hi
    obtain ⟨gi,ni⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨gi,fun ti => ni (toggleMem.mp ti).1⟩
  · intro v hv
    have count := pileSubCount l v d.sub
    have known := d.count _ hv
    omega
  intro v hv
  have count := pileSubCount r v d.sub
  rw [d.right _ hv,d.red.shape.right _ hv] at count
  omega

end Toggles

#print axioms Toggles.plan

end
end LECC.Splice

