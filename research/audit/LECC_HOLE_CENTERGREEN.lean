import LECC_HOLE_CENTERRED

/-! # A transversal of the two leftover incidences at each end -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}


theorem pileDiff (l : E → U) (G T : Finset E) (u : U) :
    pile l (G \ T) u = pile l G u \ pile l T u := by
  ext e
  simp only [atPile,mem_sdiff]
  grind

theorem pileSubCount (l : E → U) (u : U) (sub : T ⊆ G) :
    (pile l (G \ T) u).card + (pile l T u).card = (pile l G u).card := by
  rw [pileDiff]
  exact card_sdiff_add_card_eq_card (pileSub l u sub)

theorem useBoth (l : E → U) (T : Finset E) (c : E → ℕ)
    (s : Safe l T c) (lab : ∀ i ∈ T, c i ∈ ({0,1} : Finset ℕ))
    (u) (two : (pile l T u).card = 2) :
    (pile l (T.filter fun e => c e = 0) u).card = 1 := by
  obtain ⟨i,j,ij,h⟩ := card_eq_two.mp two
  have first : i ∈ pile l T u := by simp [h]
  have last : j ∈ pile l T u := by simp [h]
  obtain ⟨ti,li⟩ := atPile.mp first
  obtain ⟨tj,lj⟩ := atPile.mp last
  have ne : c i ≠ c j := fun cc => ij (s ti tj (li.trans lj.symm) cc)
  have a := lab _ ti
  have b := lab _ tj
  simp only [mem_insert,mem_singleton] at a b
  have zero : ∃ e ∈ T, l e = u ∧ c e = 0 := by
    by_cases x : c i = 0
    · exact ⟨i,ti,li,x⟩
    exact ⟨j,tj,lj,by grind⟩
  obtain ⟨e,te,le,ce⟩ := zero
  rw [card_eq_one]
  refine ⟨e,?_⟩
  ext f
  rw [mem_singleton,atPile,mem_filter]
  exact ⟨fun ⟨⟨tf,cf⟩,lf⟩ => s tf te (lf.trans le.symm) (cf.trans ce.symm),
    fun eq => eq.symm ▸ (show (e ∈ T ∧ c e = 0) ∧ l e = u from ⟨⟨te,ce⟩,le⟩)⟩

theorem Red.remaining (d : Red l r G M u) (hv : v ∈ G.image l) :
    (pile l (G \ M) v).card = if v = u then 0 else 2 := by
  have c := pileSubCount l v d.sub
  have r := d.left v hv
  omega

theorem Red.remainR (d : Red l r G M u) (hx : X ∈ G.image r) :
    (pile r (G \ M) X).card = 2 := by
  have c := pileSubCount r X d.sub
  rw [d.shape.right _ hx,d.right _ hx] at c
  omega

theorem Red.remainingOff (d : Red l r G M u) (hi : i ∈ G \ M) : l i ≠ u := by
  intro eq
  have h := d.remaining d.root
  rw [ite_eq_left rfl] at h
  have m := card_pos.mpr (show (pile l (G \ M) u).Nonempty from ⟨i,atPile.mpr ⟨hi,eq⟩⟩)
  omega

theorem Red.green (d : Red l r G M u) :
    ∃ I ⊆ G \ M, (∀ v ∈ G.image l, (pile l I v).card = if v = u then 0 else 1) ∧
      ∀ v ∈ G.image r, (pile r I v).card = 1 := by
  have mesh : Mesh l r (G \ M) ∅ := by
    refine ⟨empty_subset _,?_,?_⟩
    · intro i hi
      rw [d.remaining (inImage l (mem_sdiff.mp hi).1),ite_eq_right (d.remainingOff hi)]
    rw [sdiff_empty]
    exact fun _ hi => d.remainR (inImage r (mem_sdiff.mp hi).1)
  have labels : Labels l (G \ M) (fun _ => {0,1}) :=
    ⟨fun _ _ => card_pair (by decide),fun _ _ _ _ _ => rfl⟩
  obtain ⟨c,ok⟩ := mesh.cycles labels
  let I := (G \ M).filter fun e => c e = 0
  have sub : I ⊆ G \ M := filter_subset ..
  refine ⟨I,sub,?_,fun x hx => useBoth r (G \ M) c ok.plain
    (fun _ hi => ok.listed hi) x (d.remainR hx)⟩
  intro v hv
  by_cases vu : v = u
  · rw [ite_eq_left vu]
    have c := card_le_card (pileSub l v sub)
    rw [d.remaining hv,ite_eq_left vu] at c
    omega
  rw [ite_eq_right vu]
  exact useBoth _ _ _ ok.left (fun _ hi => ok.listed hi) _ (by rw [d.remaining hv,ite_eq_right vu])

#print axioms Red.green

end
end LECC.Splice

