import LECC_HOLE_LEAVE

/-! # Re-rooting a walk without assigning a meaning to the stored value of the hole -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}

theorem Travel.append (r : Travel g L e c i d) (t : Travel g L i d j b) :
    Travel g L e c j b := by
  induction t with
  | start => exact r
  | step _ adj mv ih => exact ih.step adj mv

theorem Travel.follows (r : Travel g L e c i d)
    (same : ∀ j, j ≠ e → s j = c j) :
    ∃ b, Travel g L e s i b ∧ ∀ j, j ≠ i → b j = d j := by
  induction r with
  | start => exact ⟨s,.start,same⟩
  | @step i j d _ adj mv ih =>
    obtain ⟨b,tr,keep⟩ := ih
    have eq : moves g L i b = moves g L i d := by
      have ex (t : ℕ) : blockers g i b t = blockers g i d t := by
        ext z
        rw [blockerMem,blockerMem]
        exact ⟨fun a => ⟨a.1,(keep z a.1.1.symm).symm.trans a.2⟩,
          fun a => ⟨a.1,(keep z a.1.1.symm).trans a.2⟩⟩
      simp [moves,ex]
    have he : b j ∈ moves g L i b := by rw [eq,keep _ adj.1.symm]; exact mv
    refine ⟨_,tr.step adj he,?_⟩
    intro z _
    by_cases zi : z = i
    · simp [zi,keep _ adj.1.symm]
    rw [Function.update_of_ne zi,Function.update_of_ne zi,keep _ zi]

theorem Travel.back (r : Travel g L e c i d) (base : Near g L e c) :
    ∃ b, Travel g L i d e b ∧ ∀ j, j ≠ e → b j = c j := by
  induction r with
  | start => exact ⟨c,.start,fun _ _ => rfl⟩
  | @step i j d prev adj mv ih =>
    obtain ⟨b,r,h⟩ := ih
    let a := Function.update d i (d j)
    have rev : a i ∈ moves g L j a := by
      unfold a; rw [Function.update_self]; exact slideBack (prev.near base) adj
    have t : Travel g L j a i (Function.update a j (a i)) :=
      Travel.step .start (flip adj) rev
    have eq (z) (nz : z ≠ i) : Function.update a j (a i) z = d z := by
      by_cases zj : z = j
      · simp [zj,a]
      simp [a,nz,zj]
    obtain ⟨s,q,k⟩ := r.follows eq
    exact ⟨s,t.append q,fun z nz => (k z nz).trans (h z nz)⟩

theorem Travel.regionEq (r : Travel g L e c i d) (base : Near g L e c) :
    region g L i d = region g L e c := by
  ext j
  rw [regionMem,regionMem]
  constructor
  · rintro ⟨b,u⟩
    exact ⟨b,r.append u⟩
  rintro ⟨b,u⟩
  obtain ⟨s,v,h⟩ := r.back base
  obtain ⟨t,w,_⟩ := u.follows h
  exact ⟨t,v.append w⟩

def MixedZone (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) : Prop :=
  ∃ i ∈ region g L e c, ∃ j ∈ region g L e c, L i ≠ L j

theorem Instance.pairOutside (H : Instance g L k) (nl : ∀ z, ¬ (g z).IsDiag)
    (base : Near g L e c) (mix : MixedZone g L e c)
    (rows : TwoRows g T) : 2 ≤ (region g L e c \ T).card := by
  have start (z : E) (b) (tr : Travel g L e c z b) :
      ∃ i ∈ region g L e c \ T, i ≠ z := by
    have diff : ∃ i ∈ region g L z b, L i ≠ L z := by
      rw [tr.regionEq base]
      obtain ⟨i,hi,j,hj,ne⟩ := mix
      by_cases eq : L i = L z
      · exact ⟨j,hj,fun h => ne (eq.trans h.symm)⟩
      exact ⟨i,hi,eq⟩
    obtain ⟨i,d,iz,out,t,_⟩ := H.leaveTwo nl (tr.near base) diff rows
    exact ⟨i,mem_sdiff.mpr ⟨(tr.append t).here,out⟩,iz⟩
  obtain ⟨i,hi,_⟩ := start e c .start
  obtain ⟨d,tr⟩ := regionMem.mp (mem_sdiff.mp hi).1
  obtain ⟨j,hj,ji⟩ := start i d tr
  exact one_lt_card.mpr ⟨j,hj,i,hi,ji⟩

#print axioms Travel.regionEq
#print axioms Instance.pairOutside

end
end LECC.Hole
