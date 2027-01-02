import LECC_SIGNED_PARITY
import LECC_ROW_RESERVE

/-!
# Recovering the orientation from a supplied ordinary colouring

For a finite cubic multigraph with edge colours 0, 1, 2 we keep colour 2
as the middle row. Hall's theorem orients 0 and 1 with one edge going out
of each vertex, giving the permutation used in the sign argument.
-/

open LECC.General LECC.RowReserve Finset
open scoped Classical
namespace LECC.PrivateRows
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {r : E → ℕ}

def Full (g : E → Sym2 V) (r : E → ℕ) : Prop :=
  ∀ v i, i < 3 → ∃ e, v ∈ g e ∧ r e = i

private theorem sameEdge (hr : Proper g r) (v : V) (e f : E) (he : v ∈ g e)
    (hf : v ∈ g f) (h : r e = r f) : e = f := by
  by_contra hne
  exact hr e f ⟨hne,v,he,hf⟩ h

variable [Fintype V] [Fintype E]

private theorem countPair (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g r) (all : Full g r) :
    Fintype.card {e // r e < 2} = Fintype.card V := by
  let F := {e // r e < 2}
  let a (e : F) := g e.val
  have row (v : V) : (univ.filter (fun e : F => v ∈ a e)).card = 2 := by
    obtain ⟨u,hu,cu⟩ := all v 0 (by decide)
    obtain ⟨w,hw,cw⟩ := all v 1 (by decide)
    let i : F := ⟨u,by omega⟩
    let j : F := ⟨w,by omega⟩
    have ne : i ≠ j := by
      intro h
      have he : u = w := congrArg Subtype.val h
      rw [he,cw] at cu
      contradiction
    apply card_eq_two.mpr
    refine ⟨i,j,ne,?_⟩
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro h
      have b : r e.val < 2 := e.property
      rcases (show r e.val = 0 ∨ r e.val = 1 by omega) with h0|h1
      · exact Or.inl (Subtype.ext (sameEdge hr v e.val u h hu (h0.trans cu.symm)))
      · exact Or.inr (Subtype.ext (sameEdge hr v e.val w h hw (h1.trans cw.symm)))
    rintro (rfl|rfl)
    · exact hu
    · exact hw
  have col (e : F) : (univ.filter (fun v => v ∈ a e)).card = 2 := by
    have eq : (univ.filter (fun v => v ∈ a e)) = (a e).toFinset := by ext; simp
    rw [eq]
    exact Sym2.card_toFinset_of_not_isDiag _ (nl e.val)
  have h (v : V) : ∑ e : F, (if v ∈ a e then 1 else 0 : ℕ) = 2 := by
    rw [← sum_filter]
    simpa using row v
  have h' (e : F) : ∑ v, (if v ∈ a e then 1 else 0 : ℕ) = 2 := by
    rw [← sum_filter]
    simpa using col e
  have heq : Fintype.card F * 2 = Fintype.card V * 2 := by
    calc
      _ = ∑ e : F, ∑ v, (if v ∈ a e then 1 else 0 : ℕ) := by simp [h']
      _ = ∑ v, ∑ e : F, (if v ∈ a e then 1 else 0 : ℕ) := sum_comm
      _ = _ := by simp [h]
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) heq

private theorem outgoing (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g r) (all : Full g r) :
    ∃ o : V → E, Function.Injective o ∧ ∀ v, v ∈ g (o v) ∧ r (o v) < 2 := by
  let F := {e // r e < 2}
  let b (e : F) := decide (r e.val = 0)
  let a (e : F) := g e.val
  have two : TwoRows a b := by
    rintro e d ⟨ne,v,he,hd⟩ eq
    apply ne
    apply Subtype.ext
    apply sameEdge hr v e.val d.val he hd
    have h := Bool.eq_iff_iff.mp eq
    simp only [b,decide_eq_true_eq] at h
    have : r e.val < 2 := e.property
    have : r d.val < 2 := d.property
    omega
  obtain ⟨f,hf,mem⟩ := ownerExists (fun e : F => nl e.val) two
  let t : F ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,countPair nl hr all⟩)
  refine ⟨fun v => (t.symm v).val,
    fun _ _ h => t.symm.injective (Subtype.ext h),fun v => ⟨?_,(t.symm v).property⟩⟩
  have h : t (t.symm v) ∈ a (t.symm v) := mem _
  rw [t.apply_symm_apply] at h
  exact h

theorem frameExists (nl : ∀ e, ¬ (g e).IsDiag) (hr : Proper g r) (bound : ∀ e, r e < 3)
    (all : Full g r) : ∃ F : Frame g, ∀ v, r (F.s v).m = 2 := by
  obtain ⟨o,ho,ho'⟩ := outgoing nl hr all
  have opposite (v : V) : ∃ e, v ∈ g e ∧ r e < 2 ∧ r e ≠ r (o v) := by
    obtain ⟨e,he,hc⟩ := all v (1 - r (o v)) (by omega)
    have := (ho' v).2
    exact ⟨e,he,by omega,by omega⟩
  choose i hi using opposite
  choose m hm using fun v => all v 2 (by decide)
  let s : V → Cell E := fun v => ⟨o v,m v,i v⟩
  have around (v : V) : Around g v (s v) := by
    obtain ⟨hv,cv⟩ := ho' v
    obtain ⟨hv',cv',ne⟩ := hi v
    obtain ⟨hv'',cm⟩ := hm v
    refine ⟨ne_of_apply_ne r (show r (o v) ≠ r (m v) by omega),
      ne_of_apply_ne r (Ne.symm ne),ne_of_apply_ne r (show r (m v) ≠ r (i v) by omega),?_⟩
    intro e
    change v ∈ g e ↔ e = o v ∨ e = m v ∨ e = i v
    constructor
    · intro h
      have := bound e
      rcases (show r e = r (o v) ∨ r e = r (m v) ∨ r e = r (i v) by omega) with h'|h'|h'
      · exact Or.inl (sameEdge hr v e _ h hv h')
      · exact Or.inr (.inl (sameEdge hr v e _ h hv'' h'))
      · exact Or.inr (.inr (sameEdge hr v e _ h hv' h'))
    rintro (rfl|rfl|rfl) <;> assumption
  let n (v : V) := Sym2.Mem.other (ho' v).1
  let mate (v : V) := Sym2.Mem.other (hm v).1
  have link (v : V) : o v = i (n v) := by
    have hv : n v ∈ g (o v) := Sym2.other_mem (ho' v).1
    rcases ((around (n v)).covers _).mp hv with he|he|he
    · exact (Sym2.other_ne (nl (o v)) (ho' v).1 (ho he).symm).elim
    · have ce : r (o v) = 2 := (congrArg r he).trans (hm (n v)).2
      have := (ho' v).2
      omega
    · exact he
  have inj : Function.Injective n := by
    intro v w h
    exact ho ((link v).trans ((congrArg i h).trans (link w).symm))
  let next : Equiv.Perm V := Equiv.ofBijective n ⟨inj,Finite.surjective_of_injective inj⟩
  let bit (v : V) := decide (r (o v) = 0)
  have alt (v : V) : bit (next v) = !(bit v) := by
    have h := (hi (n v)).2.2
    rw [← link v] at h
    have u := (ho' (n v)).2
    have w := (ho' v).2
    change bit (n v) = !(bit v)
    apply Bool.eq_iff_iff.mpr
    simp [bit]
    omega
  have mid (v : V) : m v = m (mate v) := by
    exact sameEdge hr _ _ _ (Sym2.other_mem (hm v).1) (hm (mate v)).1
      ((hm v).2.trans (hm (mate v)).2.symm)
  let F : Frame g := ⟨s,around,next,mate,bit,alt,link,mid,
    fun v => (Sym2.other_spec (ho' v).1).symm,fun v => (Sym2.other_spec (hm v).1).symm⟩
  exact ⟨F,fun v => (hm v).2⟩

#print axioms frameExists

end
end LECC.PrivateRows
