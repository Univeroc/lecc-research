import LECC_U3_DIFF_UNMARKED

/-!
# Designated private cells outside one unrestricted row
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {p : Row n → Col n} {q b : Row n} {c z : Col n}
    {L : Lists n} {x : Word n} {w : Cell n → ℕ}

structure Almost (q : Row n) (p : Row n → Col n) (L : Lists n) : Prop where
  size : ∀ e, (L e).card = n+1
  apart : ∀ b, b ≠ q → ∀ r, b ≠ r → Disjoint (L (b,p b)) (L (r,p b))

def active (q : Row n) (p : Row n → Col n) (L : Lists n) (x : Word n) :=
  (tight p L x).erase q

def special (q : Row n) (p : Row n → Col n) (L : Lists n) (x : Word n) :=
  (active q p L x).image p

@[simp] theorem in_active {r : Row n} :
    r ∈ active q p L x ↔ r ≠ q ∧ x (p r) ∈ L (r,p r) := by simp [active]

def Served (q : Row n) (p : Row n → Col n) (L : Lists n) (x : Word n)
    (w : Cell n → ℕ) : Prop :=
  Painted (exposed p q) (Residue L x) w ∧
  ∀ b ∈ active q p L x, ∃ i ∈ pub p b, w (b,i) ∉ Residue L x (b,p b)

namespace Almost

variable (h : Almost q p L)
include h

theorem sizeD (x : Word n) (e : Cell n) : n ≤ (Residue L x e).card :=
  erase_lower (h.size e) _

theorem exactD (m : b ∈ active q p L x) : (Residue L x (b,p b)).card = n := by
  change ((L (b,p b)).erase (x (p b))).card = n
  rw [card_erase_of_mem (in_active.mp m).2,h.size]
  rfl

theorem untouched {r : Row n} (m : b ∈ active q p L x) (ne : b ≠ r) :
    x (p b) ∉ L (r,p b) := by
  obtain ⟨nq,hit⟩ := in_active.mp m
  exact disjoint_left.mp (h.apart b nq r ne) hit

theorem inj (x : Word n) : Set.InjOn p ↑(active q p L x) := by
  intro r mr t mt eq
  by_contra ne
  have mem := (in_active.mp mt).2
  rw [← eq] at mem
  exact h.untouched mr ne mem

theorem special_free {r : Row n} (sp : c ∈ special q p L x) (pubr : c ∈ exposed p q r) :
    x c ∉ L (r,c) := by
  obtain ⟨t,mt,rfl⟩ := mem_image.mp sp
  apply h.untouched mt
  intro same
  subst r
  exact (in_exposed.mp pubr).elim (in_active.mp mt).1 (fun hi => hi rfl)

theorem special_full {r : Row n} (sp : c ∈ special q p L x) (pubr : c ∈ exposed p q r) :
    (Residue L x (r,c)).card = n+1 := by
  change ((L (r,c)).erase (x c)).card = n+1
  rw [erase_eq_of_notMem (h.special_free sp pubr),h.size]

theorem marked_any (m : b ∈ active q p L x)
    (sp : c ∈ special q p L x) (ne : c ≠ p b) : ∃ θ, Mark p L x b c θ := by
  have more : (Residue L x (b,p b)).card < (Residue L x (b,c)).card := by
    rw [h.exactD m,h.special_full sp (in_exposed.mpr (.inr ne))]
    omega
  obtain ⟨θ,hit,no⟩ := exists_mem_notMem_of_card_lt_card more
  exact ⟨θ,in_pub.mpr ne,hit,no⟩

theorem mark_of_clear (clear : Clear L x) (m : b ∈ active q p L x) :
    ∃ i θ, Mark p L x b i θ := by
  by_contra no
  apply clear b _ (h.exactD m)
  intro i
  apply eq_of_subset_of_card_le _ ((h.exactD m).le.trans (h.sizeD x _))
  intro θ hit
  by_contra diff
  by_cases eq : i = p b
  · exact diff (eq ▸ hit)
  exact no ⟨i,θ,in_pub.mpr eq,hit,diff⟩

theorem last (ok : Served q p L x w) (b : Row n) :
    ∃ v : ℕ, b ≠ q → v ∈ Residue L x (b,p b) ∧ ∀ i ∈ pub p b, v ≠ w (b,i) := by
  by_cases eq : b = q
  · exact ⟨0,fun no => (no eq).elim⟩
  let U := (pub p b).image (fun i => w (b,i))
  let W := Residue L x (b,p b)
  have le : U.card ≤ n := card_image_le.trans_eq (size_pub p b)
  have miss : ¬ W ⊆ U := by
    intro sub
    have same : W = U := eq_of_subset_of_card_le sub (le.trans (h.sizeD x _))
    by_cases m : b ∈ active q p L x
    · obtain ⟨i,mi,out⟩ := ok.2 b m
      have mem : w (b,i) ∈ U := mem_image.mpr ⟨i,mi,rfl⟩
      exact out (show w (b,i) ∈ W by rw [same]; exact mem)
    have absent : x (p b) ∉ L (b,p b) := fun j => m (in_active.mpr ⟨eq,j⟩)
    have large : W.card = n+1 := by
      change ((L (b,p b)).erase (x (p b))).card = n+1
      rw [erase_eq_of_notMem absent,h.size]
    rw [same] at large
    omega
  obtain ⟨v,mv⟩ := sdiff_nonempty.mpr miss
  obtain ⟨inside,out⟩ := mem_sdiff.mp mv
  exact ⟨v,fun _ => ⟨inside,fun i mi same => out (mem_image.mpr ⟨i,mi,same.symm⟩)⟩⟩


theorem fill (ok : Served q p L x w) : Extends L x := by
  choose y pick using h.last ok
  let f (e : Cell n) := if e.2 ∈ exposed p q e.1 then w e else y e.1
  have missed (e : Cell n) (off : e.2 ∉ exposed p q e.1) :
      e.1 ≠ q ∧ e.2 = p e.1 := by
    simpa [not_or] using off
  have all (e : Cell n) : f e ∈ Residue L x e := by
    unfold f
    split
    next m => exact ok.1.1 e m
    next no =>
      obtain ⟨ne,eq⟩ := missed e no
      have yes : (e.1,p e.1) = e := Prod.ext rfl eq.symm
      exact (show Residue L x (e.1,p e.1) = Residue L x e by rw [yes]) ▸ (pick _ ne).1
  have off_equal (a d : Cell n) (off : a.2 ∉ exposed p q a.1)
      (meet : a.1 = d.1 ∨ a.2 = d.2) (same : f a = f d) : a = d := by
    obtain ⟨ne,pa⟩ := missed a off
    rcases meet with row|col
    · by_cases mo : d.2 ∈ exposed p q d.1
      · have private_col : d.2 ∈ pub p a.1 := by
          apply in_pub.mpr
          rw [row]
          exact (in_exposed.mp mo).resolve_left (fun eq => ne (row.trans eq))
        change (if a.2 ∈ exposed p q a.1 then w a else y a.1) =
          (if d.2 ∈ exposed p q d.1 then w d else y d.1) at same
        rw [ite_eq_right off,ite_eq_left mo] at same
        have deq : (a.1,d.2) = d := Prod.ext row rfl
        exact ((pick _ ne).2 _ private_col (by rw [deq]; exact same)).elim
      have pd := (missed d mo).2
      exact Prod.ext row (pa.trans ((congrArg p row).trans pd.symm))
    have row : a.1 = d.1 := by
      by_contra diff
      have m1 : f a ∈ L (a.1,p a.1) := by
        rw [← pa]
        exact (mem_erase.mp (all a)).2
      have m2 : f a ∈ L (d.1,p a.1) := by
        rw [← pa,col,same]
        exact (mem_erase.mp (all d)).2
      exact disjoint_left.mp (h.apart _ ne _ diff) m1 m2
    exact Prod.ext row col
  refine ⟨f,all,?_⟩
  intro a d meet eq
  by_cases ma : a.2 ∈ exposed p q a.1
  · by_cases md : d.2 ∈ exposed p q d.1
    · unfold f at eq
      rw [ite_eq_left ma,ite_eq_left md] at eq
      exact ok.1.2 _ ma _ md meet eq
    exact (off_equal d a md (meet.imp Eq.symm Eq.symm) eq.symm).symm
  exact off_equal a d ma meet eq

theorem none (clear : Clear L x) (empty : active q p L x = ∅) : Extends L x := by
  obtain ⟨w,good⟩ := unmarked p q h.size clear
  exact h.fill ⟨good,by simp [empty]⟩

theorem singleton (clear : Clear L x) (only : active q p L x = {b}) : Extends L x := by
  have mb : b ∈ active q p L x := by simp [only]
  have ne := (in_active.mp mb).1
  have sp : p b ∈ special q p L x := mem_image.mpr ⟨b,mb,rfl⟩
  obtain ⟨z,θ,zp,hit,out⟩ := h.mark_of_clear clear mb
  let a := switch p q (p b)
  have gap : p b ∉ pub a q := by simp [a]
  have inside : z ∈ pub a b := by simpa [a,switch_other ne] using zp
  obtain ⟨u,num,top⟩ := number_top (size_pub a) (cap_pub a) (b,z) inside
  have plan : Plan (pub a) q (p b) u (fun _ => 1) := ⟨gap,num,num.lo,fun _ => le_rfl⟩
  have low : n < (Residue L x (q,p b)).card := by
    rw [h.special_full sp (in_exposed.mpr (.inl rfl))]
    omega
  have good : plan.Fine (Residue L x) := by
    apply plan.blocked (fun e _ => Nat.lt_succ_of_le (h.sizeD x _))
    left
    rintro ⟨r,i⟩ me eq
    change i = p b at eq
    subst i
    have mem : p b ∈ exposed p q r := by
      apply in_exposed.mpr
      by_cases rq : r = q
      · exact .inl rq
      right
      change p b ∈ pub a r at me
      simpa [a,switch_other rq] using me
    rw [h.special_full sp mem]
    omega
  obtain ⟨v,ok,f,me,row,eq⟩ := plan.demand good low inside top hit (.inl (in_pub.mp zp))
  unfold a at ok me
  rw [recover] at ok me
  apply h.fill (w := v)
  refine ⟨ok,?_⟩
  intro t mt
  rw [only,mem_singleton] at mt
  subst t
  rcases f with ⟨r,i⟩
  change r = b at row
  subst r
  refine ⟨i,in_pub.mpr ((in_exposed.mp me).resolve_left ne),?_⟩
  rw [eq]
  exact out

#print axioms fill
#print axioms none
#print axioms singleton
end Almost
end U3DiffPrivate
end
