import LECC_OMIT_MARKED

/-! # A joint choice of local rows and receiving ends -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}


variable {J I O Rv Sv Tv Uv : Finset V} {w : V}

structure Plan (g : E → Sym2 V) (s : E → ℕ) (D : Finset E)
    (p : V → ℕ) (slot : V → Finset V) (I : Finset V) : Prop where
  bound : ∀ v, p v < 3
  const : ∀ e, e ∉ D → ∀ v ∈ g e, ∀ u ∈ g e, p v = p u
  track : ∀ e, e ∉ D → ∀ v ∈ g e, ∀ u ∈ g e, s e ≠ p v → slot v = slot u
  high : ∀ e ∈ D, ∀ v ∈ g e, s e = p v → v ∉ I ∧ ∃ u ∈ I, u ∈ g e
  apart : ∀ v ∈ I, ∀ u ∈ I, slot v = slot u → v = u

variable [Fintype V] [Fintype E]

def region (g : E → Sym2 V) (D : Finset E) (v : V) := area g (univ \ D) v

def Room (g : E → Sym2 V) (s : E → ℕ) (D T : Finset E) :=
  ∀ v, Intact g s D (region g D v) ∨ Marked g s D T (region g D v)

theorem Tait.arrange (G : Tait g s) (d0 : Matching g D) (sub : T ⊆ D)
    (ok : Room g s D T) : ∃ p slot I, Plan g s D p slot I := by
  have pick (J : Finset V) : ∃ k, Intact g s D J →
      k < 3 ∧ ∀ e ∈ D, ∀ v ∈ J, v ∈ g e → s e ≠ k := by
    by_cases r : Intact g s D J
    · obtain ⟨k,h⟩ := r
      exact ⟨k,fun _ => h⟩
    exact ⟨0,fun h => (r h).elim⟩
  choose r hr using pick
  let B (v) := region g D v
  let slot (v : V) := if Intact g s D (B v) then area g (after s D (r (B v))) v else B v
  have self (v) : v ∈ slot v := by unfold slot; split <;> exact home
  have cap (v) : (slot v ∩ tips g T).card ≤ 2 := by
    unfold slot
    split
    next yes =>
      have sm : tips g T ⊆ tips g D := by
        intro u hu
        obtain ⟨e,he,ue⟩ := mem_tips.mp hu
        exact mem_tips.mpr ⟨e,sub he,ue⟩
      have act := hr _ yes
      refine (card_le_card (inter_subset_inter (Subset.refl _) sm)).trans
        (G.twoTips act.1 rfl ?_)
      have shr : area g (after s D (r (B v))) v ⊆ B v :=
        areaMono fun _ he => mem_sdiff.mpr ⟨mem_univ _,(mem_after.mp he).1⟩
      exact fun e he u hu => act.2 e he u (shr hu)
    next no => exact ((ok v).resolve_left no).1
  obtain ⟨I,found⟩ := (d0.sub sub).receivers G.noLoop slot self cap
  have pick2 (J : Finset V) : ∃ k,
      (Intact g s D J → k = r J) ∧
      (∀ v, B v = J → Permitted g s D T J I k) := by
    by_cases yes : Intact g s D J
    · obtain ⟨lt,none⟩ := hr J yes
      exact ⟨r J,fun _ => rfl,fun _ _ => ⟨lt,fun e he v hj ve eq =>
        False.elim (none e he v hj ve eq)⟩⟩
    by_cases seen : ∃ v, B v = J
    · obtain ⟨v,rfl⟩ := seen
      have ma := (ok v).resolve_left yes
      have single (u) (hu : u ∈ B v) : slot u = B v := by
        have h : B u = B v := areaSame hu
        unfold slot
        rw [h,ite_eq_right yes]
      obtain ⟨k,good⟩ := ma.choose (I := I) d0 (fun x hx h y hy m =>
        found.unique x hx y hy ((single _ h).trans (single _ m).symm))
      exact ⟨k,fun h => (yes h).elim,fun _ _ => good⟩
    exact ⟨0,fun h => (yes h).elim,fun v eq => (seen ⟨v,eq⟩).elim⟩
  choose p hp using pick2
  have same (e) (ed : e ∉ D) (u) (ue : u ∈ g e) (v) (ve : v ∈ g e) :
      B u = B v := areaStep (mem_sdiff.mpr ⟨mem_univ _,ed⟩) ue ve
  have use (v) := (hp (B v)).2 v rfl
  refine ⟨fun v => p (B v),slot,I,fun v => (use v).1,fun e ed v ve u ue =>
    congrArg p (same e ed v ve u ue),?_,?_,found.unique⟩
  · intro e ed v ve u ue ne
    unfold slot
    rw [← same e ed v ve u ue]
    split
    next yes =>
      rw [(hp _).1 yes] at ne
      exact areaStep (mem_after.mpr ⟨ed,ne⟩) ve ue
    rfl
  intro e ed v ve eq
  obtain ⟨et,out⟩ := (use v).2 e ed v home ve eq
  exact ⟨out,found.receives e et⟩

#print axioms Tait.arrange

end
end LECC.OmitRows
