import LECC_U3_DIFF_ALMOST

/-!
# Preparing the residual board with one prescribed unpainted row
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {p j : Row n → Col n} {q b : Row n} {c z : Col n}
    {L : Lists n} {x : Word n} {T : Finset (Row n)}

theorem next_prescribed {d : Row n} (mb : b ∈ T) (md : d ∈ T) (diff : b ≠ d) :
    ∃ a : Row n → Row n, Set.InjOn a ↑T ∧ a b = d ∧ ∀ r ∈ T, a r ∈ T ∧ a r ≠ r := by
  have le : 1 < T.card := by
    by_contra! lo
    exact diff (card_le_one.mp lo _ mb _ md)
  obtain ⟨a,ai,good⟩ := next_row T le
  let s := Equiv.swap (a b) d
  have same : s b = b := Equiv.swap_apply_of_ne_of_ne (good _ mb).2.symm diff
  have keep (r) (mr : r ∈ T) : s r ∈ T := by
    by_cases eq : r = a b
    · rw [eq,show s (a b) = d from Equiv.swap_apply_left _ _]
      exact md
    by_cases eq' : r = d
    · rw [eq',show s d = a b from Equiv.swap_apply_right _ _]
      exact (good _ mb).1
    rw [show s r = r from Equiv.swap_apply_of_ne_of_ne eq eq']
    exact mr
  have inv (r) : s (s r) = r := Equiv.swap_apply_self _ _ _
  refine ⟨fun i => s (a (s i)),?_,?_,?_⟩
  · intro r mr t mt eq
    exact s.injective (ai (keep r mr) (keep t mt) (s.injective eq))
  · change s (a (s b)) = d
    rw [same]
    exact Equiv.swap_apply_left _ _
  intro i mi
  obtain ⟨yes,no⟩ := good (s i) (keep _ mi)
  exact ⟨keep _ yes,fun eq => no (s.injective (eq.trans (inv i).symm))⟩

structure Choice (p : Row n → Col n) (T : Finset (Row n)) (q b : Row n)
    (c : Col n) (j : Row n → Col n) : Prop where
  mb : b ∈ T
  off : q ∉ T
  inj : Set.InjOn p ↑T
  separate : Set.InjOn j ↑T
  hit : j b = c
  ne : ∀ r ∈ T, j r ≠ p r
  img : T.image j = T.image p

def boardSet (p j : Row n → Col n) (q b : Row n) (c : Col n)
    (T : Finset (Row n)) := residual (switch p q c) j (T.erase b)

theorem Almost.arrange (h : Almost q p L)
    (mb : b ∈ active q p L x) (mc : c ∈ special q p L x) (diff : c ≠ p b) :
    ∃ j, Choice p (active q p L x) q b c j := by
  obtain ⟨d,md,eq⟩ := mem_image.mp mc
  have db : b ≠ d := fun same => diff (eq.symm.trans (congrArg p same.symm))
  obtain ⟨a,inj,hit,good⟩ := next_prescribed mb md db
  have img : (active q p L x).image a = active q p L x := by
    apply eq_of_subset_of_card_le
    · intro i mi
      obtain ⟨r,mr,rfl⟩ := mem_image.mp mi
      exact (good _ mr).1
    rw [card_image_of_injOn inj]
  refine ⟨p ∘ a,mb,by simp,h.inj x,?_,by rw [Function.comp_apply,hit,eq],?_,?_⟩
  · intro i mi r mr e
    exact inj mi mr (h.inj x (good i mi).1 (good r mr).1 e)
  · intro r mr same
    exact (good _ mr).2 (h.inj x (good r mr).1 mr same)
  rw [← image_image,img]

namespace Choice
variable (a : Choice p T q b c j)
include a

theorem outside (r) (mr : r ∈ T) : r ≠ q := fun e => a.off (e ▸ mr)

theorem special : c ∈ T.image p := by
  rw [← a.img,← a.hit]
  exact mem_image.mpr ⟨b,a.mb,rfl⟩

theorem free (r) (mr : r ∈ T.erase b) : j r ≠ c := by
  obtain ⟨ne,mem⟩ := mem_erase.mp mr
  exact fun eq => ne (a.separate mem a.mb (eq.trans a.hit.symm))

theorem cover (i) (mi : i ∈ T.image p) (diff : i ≠ c) :
    ∃ r ∈ T.erase b, j r = i := by
  rw [← a.img] at mi
  obtain ⟨r,mr,rfl⟩ := mem_image.mp mi
  exact ⟨r,mem_erase.mpr ⟨fun eq => diff ((congrArg j eq).trans a.hit),mr⟩,rfl⟩

theorem missing (r) (mr : r ∈ T) :
    p r ∉ boardSet p j q b c T r := by
  intro present
  exact (in_residual.mp present).1 (switch_other (a.outside _ mr)).symm

theorem thin (i) (mi : i ∈ T.image p) :
    (occ (boardSet p j q b c T) i).card ≤ n-2 := by
  let P := boardSet p j q b c T
  obtain ⟨r,mr,eq⟩ := mem_image.mp mi
  have first : i ∉ P r := by rw [← eq]; exact a.missing _ mr
  have second : ∃ t, t ≠ r ∧ i ∉ P t := by
    by_cases ic : i = c
    · exact ⟨q,(a.outside _ mr).symm,fun h =>
        (in_residual.mp h).1 (ic.trans switch_self.symm)⟩
    obtain ⟨t,mt,hit⟩ := a.cover _ mi ic
    refine ⟨t,?_,fun h => (in_residual.mp h).2 mt hit.symm⟩
    exact fun same => a.ne _ (mem_erase.mp mt).2
      (hit.trans (eq.symm.trans (congrArg p same.symm)))
  obtain ⟨t,diff,no⟩ := second
  have sub : ({t,r} : Finset (Row n)) ⊆ (occ P i)ᶜ := by
    intro v mv
    apply mem_compl.mpr
    intro h
    have inP := mem_occ.mp h
    rcases mem_insert.mp mv with vt|vr
    · exact no (vt ▸ inP)
    exact first ((mem_singleton.mp vr) ▸ inP)
  have le := card_le_card sub
  rw [card_pair diff,card_compl,Fintype.card_fin] at le
  change (occ P i).card ≤ _
  omega

theorem shape : Shape (boardSet p j q b c T) (T.erase b) q b c (T.image p) := by
  have qb := a.outside b a.mb
  refine ⟨qb,notMem_erase _ _,fun m => a.off (mem_erase.mp m).2,a.special,?_,?_,
    ?_,?_,?_,a.thin,?_,?_⟩
  · intro mem
    exact (in_residual.mp mem).1 switch_self.symm
  · refine in_residual.mpr ⟨?_,fun yes => (notMem_erase _ _ yes).elim⟩
    rw [switch_other qb,← a.hit]
    exact a.ne _ a.mb
  · rw [card_image_of_injOn a.inj,card_erase_of_mem a.mb]
    have pos := card_pos.mpr (show T.Nonempty from ⟨b,a.mb⟩)
    omega
  · intro r no
    rw [boardSet,residual,ite_eq_right no,size_pub]
  · intro r m
    have mem := (mem_erase.mp m).2
    have yes : j r ∈ pub (switch p q c) r := by
      rw [in_pub,switch_other (a.outside _ mem)]
      exact a.ne _ mem
    rw [boardSet,residual,ite_eq_left m,card_erase_of_mem yes,size_pub]
  · intro r pick i out
    apply in_residual.mpr
    constructor
    · by_cases eq : r = q
      · rw [eq,switch_self]
        exact fun e => out (e.symm ▸ a.special)
      rw [switch_other eq]
      have mem : r ∈ T := by
        rcases pick with m|k|k
        · exact (mem_erase.mp m).2
        · exact (eq k).elim
        rw [k]; exact a.mb
      exact fun e => out (mem_image.mpr ⟨r,mem,e.symm⟩)
    intro m e
    rw [← a.img] at out
    exact out (mem_image.mpr ⟨r,(mem_erase.mp m).2,e.symm⟩)
  obtain ⟨r,mr,eq⟩ := mem_image.mp a.special
  have diff : r ≠ b := fun same =>
    a.ne _ a.mb (a.hit.trans (eq.symm.trans (congrArg p same)))
  exact ⟨r,mem_erase.mpr ⟨diff,mr⟩,fun yes => a.missing _ mr (Eq.mpr (congrArg (fun i => i ∈ boardSet p j q b c T r) eq) yes)⟩

#print axioms shape
#print axioms Almost.arrange

end Choice
end U3DiffPrivate
end
