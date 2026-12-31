import LECC_OMIT_RUN

/-! # Simultaneous choices at the prescribed first edges of paths -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

def Leftover (W : Finset ℕ) (t x y : ℕ) : Prop :=
  ∃ z ∈ W, z ≠ t ∧ z ≠ x ∧ z ≠ y

def Safe (W J : Finset ℕ) (t : ℕ) : Prop :=
  ∃ z ∈ W, z ≠ t ∧ z ∉ J

theorem avoidOne {J : Finset ℕ} (size : J.card = 2) (y : ℕ) :
    ∃ z ∈ J, z ≠ y := by
  obtain ⟨z,zj,zy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset ℕ).card < J.card by simp [size])
  exact ⟨z,zj,fun t => zy (mem_singleton.mpr t)⟩

theorem safeStart {W J F : Finset ℕ} (size : W.card = 3) (two : F.card = 2)
    (small : J.card ≤ 2) : ∃ t ∈ F, Safe W J t := by
  obtain ⟨z,zw,zj⟩ := exists_mem_notMem_of_card_lt_card (show J.card < W.card by omega)
  obtain ⟨t,tf,tz⟩ := avoidOne two z
  exact ⟨t,tf,z,zw,tz.symm,zj⟩

theorem Safe.extend {W J : Finset ℕ} (safe : Safe W J t)
    (size : W.card = 3) (two : J.card = 2) (x : ℕ) :
    ∃ y ∈ J, y ≠ x ∧ Leftover W t x y := by
  obtain ⟨z,zw,zt,zj⟩ := safe
  by_cases eq : z = x
  · subst x
    have small : ({t,z} : Finset ℕ).card < W.card :=
      (card_le_two ..).trans_lt (by omega)
    obtain ⟨w,hw,miss⟩ := exists_mem_notMem_of_card_lt_card small
    simp only [mem_insert,mem_singleton,not_or] at miss
    obtain ⟨y,yj,yw⟩ := avoidOne two w
    exact ⟨y,yj,fun h => zj (h ▸ yj),w,hw,miss.1,miss.2,yw.symm⟩
  obtain ⟨y,yj,yx⟩ := avoidOne two x
  exact ⟨y,yj,yx,z,zw,zt,eq,fun h => zj (h.symm ▸ yj)⟩

structure Tasks (g : E → Sym2 V) (L : E → Finset ℕ) (H D S : Finset E)
    (h : E → ℕ) (ρ ξ η : E → E) : Prop where
  size : ∀ e ∈ D, (L e).card = 3
  start : ∀ e ∈ D, ρ e ∈ S ∧ h (ρ e) = 0
  distinct : Set.InjOn ρ ↑D
  pair : ∀ e ∈ D, ξ e ∈ H ∧ η e ∈ H ∧ Adj g (ξ e) (η e)
  side : ∀ e ∈ D, (ξ e ∉ S ∧ η e ∉ S) ∨
    (ξ e ∈ S ∧ η e ∈ S ∧ h (ξ e) < h (η e))
  unique : ∀ e ∈ D, ∀ f ∈ D, η e ∈ S → ξ e = ξ f → η e = η f → e = f

theorem Tasks.before (J : Tasks g L H D S h ρ ξ η) (he : e ∈ D) (inS : η e ∈ S) :
    ξ e ∈ S ∧ h (ξ e) < h (η e) := by
  have t := (J.side e he).resolve_left fun n => n.2 inS
  exact ⟨t.1,t.2.2⟩

theorem Tasks.oneEnd (J : Tasks g L H D S h ρ ξ η) (ord : Order g S h)
    (he : e ∈ D) (hf : f ∈ D) (inS : η e ∈ S) (eq : η e = η f) : e = f := by
  obtain ⟨xs,xl⟩ := J.before he inS
  obtain ⟨ys,yl⟩ := J.before hf (eq ▸ inS)
  have adj := rev (J.pair f hf).2.2
  rw [← eq] at adj yl
  exact J.unique e he f hf inS (card_le_one.mp (ord.one _ inS) _
    (mem_filter.mpr ⟨mem_nb.mpr ⟨xs,rev (J.pair e he).2.2⟩,xl⟩) _
    (mem_filter.mpr ⟨mem_nb.mpr ⟨ys,adj⟩,yl⟩)) eq

structure Preset (L K : E → Finset ℕ) (D S : Finset E) (ρ ξ η : E → E)
    (c p : E → ℕ) : Prop where
  fit : ∀ i ∈ S, p i ∈ K i
  warm : ∀ e ∈ D, η e ∈ S → Safe (L e) (K (η e)) (p (ρ e))
  cold : ∀ e ∈ D, η e ∉ S → Leftover (L e) (p (ρ e)) (c (ξ e)) (c (η e))

theorem Tasks.preset (J : Tasks g L H D S h ρ ξ η) (sub : S ⊆ H)
    (two : ∀ i ∈ H, (K i).card = 2) (c : E → ℕ) :
    ∃ p, Preset L K D S ρ ξ η c p := by
  let target (e : E) := if η e ∈ S then K (η e) else {c (ξ e),c (η e)}
  have chooseAt (i) : ∃ t, (i ∈ S → t ∈ K i) ∧
      ∀ e ∈ D, ρ e = i → Safe (L e) (target e) t := by
    by_cases hit : ∃ e ∈ D, ρ e = i
    · obtain ⟨e,he,rfl⟩ := hit
      have small : (target e).card ≤ 2 := by
        unfold target
        split
        · exact (two _ (J.pair e he).2.1).le
        exact card_le_two ..
      obtain ⟨t,lt,st⟩ := safeStart (J.size e he) (two _ (sub (J.start e he).1)) small
      exact ⟨t,fun _ => lt,fun f hf eq => (J.distinct hf he eq).symm ▸ st⟩
    have easy : ∃ t, i ∈ S → t ∈ K i := by
      by_cases si : i ∈ S
      · obtain ⟨t,lt,_⟩ := avoidOne (two _ (sub si)) 0
        exact ⟨t,fun _ => lt⟩
      exact ⟨0,fun h => False.elim (si h)⟩
    obtain ⟨t,lt⟩ := easy
    exact ⟨t,lt,fun e he eq => False.elim (hit ⟨e,he,eq⟩)⟩
  choose p fit req using chooseAt
  refine ⟨p,fit,?_,?_⟩
  · intro e he se
    simpa only [target,ite_eq_left se] using req _ _ he rfl
  intro e he ne
  have t := req _ _ he rfl
  unfold target at t
  rw [ite_eq_right ne] at t
  obtain ⟨z,hz,zt,n⟩ := t
  simp only [mem_insert,mem_singleton,not_or] at n
  exact ⟨z,hz,zt,n⟩

#print axioms Safe.extend
#print axioms Tasks.oneEnd
#print axioms Tasks.preset

end
end LECC.OmitRows
