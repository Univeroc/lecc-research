import LECC_HOLE_UNIVERSAL

/-! # Stop at the first edge outside a prescribed pair of rows and the original hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

structure FirstExit (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (T : Finset E) (i : E) (d : E → ℕ) : Prop where
  other : i ≠ e
  beyond : i ∉ T
  arrived : Travel g L e c i d
  fixed : ∀ j, j ≠ e → j ∉ T → d j = c j

theorem Travel.firstExit (tr : Travel g L e c i d) (ne : i ≠ e) (out : i ∉ T) :
    ∃ j b, FirstExit g L e c T j b := by
  suffices (∃ j b, FirstExit g L e c T j b) ∨
      ((i = e ∨ i ∈ T) ∧ ∀ j, j ≠ e → j ∉ T → d j = c j) from
    this.resolve_right fun h => out (h.1.resolve_left ne)
  clear ne out
  induction tr with
  | start => exact .inr ⟨.inl rfl,fun _ _ _ => rfl⟩
  | @step i j d prev a mv ih =>
    rcases ih with done|⟨edge,fixed⟩
    · exact .inl done
    have keep (z) (ze : z ≠ e) (zo : z ∉ T) : Function.update d i (d j) z = c z := by
      have zi : z ≠ i := fun h => ze (h.trans (edge.resolve_right fun it => zo (h.symm ▸ it)))
      rw [Function.update_of_ne zi,fixed _ ze zo]
    by_cases ok : j = e ∨ j ∈ T
    · exact .inr ⟨ok,keep⟩
    push Not at ok
    exact .inl ⟨j,_,ok.1,ok.2,prev.step a mv,keep⟩

theorem Instance.firstOutside (H : Instance g L k) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (mix : MixedZone g L e c) (rows : TwoRows g T) :
    ∃ i d, FirstExit g L e c T i d ∧ Near g L i d ∧ region g L i d = region g L e c := by
  have diff : ∃ i ∈ region g L e c, L i ≠ L e := by
    obtain ⟨i,hi,j,hj,ne⟩ := mix
    by_cases eq : L i = L e
    · exact ⟨j,hj,fun h => ne (eq.trans h.symm)⟩
    exact ⟨i,hi,eq⟩
  obtain ⟨j,_,ne,out,tr,_⟩ := H.leaveTwo nl base diff rows
  obtain ⟨i,d,P⟩ := tr.firstExit ne out
  exact ⟨i,d,P,P.arrived.near base,P.arrived.regionEq base⟩

theorem Instance.rowTransfer (H : Instance g L 3) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (mix : MixedZone g L e c)
    (pr : Proper g s) (bound : ∀ j, s j < 3) (a : ℕ) (ha : a < 3) :
    ∃ i d, i ≠ e ∧ s i = a ∧ Near g L i d ∧ Travel g L e c i d ∧
      (∀ j, j ≠ e → s j = a → d j = c j) ∧ region g L i d = region g L e c := by
  let T := univ.filter fun j => s j ≠ a
  have rows : TwoRows g T := ⟨s,(range 3).erase a,pr,
    by rw [card_erase_of_mem (mem_range.mpr ha),card_range],
    fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2,mem_range.mpr (bound i)⟩⟩
  obtain ⟨i,d,P,near,eq⟩ := H.firstOutside nl base mix rows
  refine ⟨i,d,P.other,?_,near,P.arrived,?_,eq⟩
  · by_contra ne
    exact P.beyond (mem_filter.mpr ⟨mem_univ _,ne⟩)
  intro j jne ja
  exact P.fixed _ jne fun jt => (mem_filter.mp jt).2 ja

#print axioms Instance.firstOutside
#print axioms Instance.rowTransfer

end
end LECC.Hole
