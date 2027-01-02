import LECC_U3_DIFF_GEOMETRY

/-!
# Preserving the true lists during the preliminary partial coloring
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {p j : Row n → Col n} {q b : Row n} {c z : Col n}
    {L : Lists n} {x : Word n} {T : Finset (Row n)} {w : Cell n → ℕ}

theorem Choice.visible (a : Choice p T q b c j)
    (e : Cell n) :
    e.2 ∈ extra (boardSet p j q b c T) q c e.1 ↔
      e.2 ∈ exposed p q e.1 ∧ ¬ Marked j (T.erase b) e := by
  have m : q ∉ T.erase b := fun h => a.off (mem_erase.mp h).2
  by_cases eq : e.1 = q
  · rcases e with ⟨r,i⟩
    change r = q at eq
    subst r
    simp [extra,exposed,boardSet,residual,m,pub,Marked]
  rcases e with ⟨r,i⟩
  change r ≠ q at eq
  simp [extra,exposed,boardSet,residual,Marked,pub,eq,switch_other eq]
  split <;> grind

structure Prepare (q : Row n) (p : Row n → Col n) (L : Lists n) (x : Word n)
    (b : Row n) (c : Col n) (j : Row n → Col n) (θ : Row n → ℕ) (α : Word n) : Prop where
  h : Almost q p L
  sel : Choice p (active q p L x) q b c j
  pick : ∀ r ∈ (active q p L x).erase b, Mark p L x r (j r) (θ r)
  ends : ∀ r ∈ (active q p L x).erase b, α (j r) = θ r
  off : ∀ i ∉ ((active q p L x).erase b).image j, α i = x i

theorem Almost.prepare (h : Almost q p L)
    (mb : b ∈ active q p L x) (mc : c ∈ special q p L x) (diff : c ≠ p b) :
    ∃ j θ α, Prepare q p L x b c j θ α := by
  obtain ⟨j,a⟩ := h.arrange mb mc diff
  let R := (active q p L x).erase b
  have each (r : Row n) : ∃ θ, r ∈ R → Mark p L x r (j r) θ := by
    by_cases mr : r ∈ R
    · have m := (mem_erase.mp mr).2
      have sp : j r ∈ special q p L x := by
        unfold special
        rw [← a.img]
        exact mem_image.mpr ⟨r,m,rfl⟩
      obtain ⟨θ,ok⟩ := h.marked_any m sp (a.ne _ m)
      exact ⟨θ,fun _ => ok⟩
    exact ⟨0,fun k => (mr k).elim⟩
  choose θ good using each
  let g := fun r : R => j r.val
  have inj : Function.Injective g := fun r t eq =>
    Subtype.ext (a.separate (mem_erase.mp r.property).2 (mem_erase.mp t.property).2 eq)
  let α := Function.extend g (fun r => θ r.val) x
  have same (i) (o : i ∉ R.image j) : α i = x i := by
    apply Function.extend_apply'
    rintro ⟨r,eq⟩
    exact o (mem_image.mpr ⟨r.val,r.property,eq⟩)
  exact ⟨j,θ,α,h,a,good,fun r m => inj.extend_apply _ _ ⟨r,m⟩,same⟩

variable {θ : Row n → ℕ} {α : Word n}

namespace Prepare

variable (a : Prepare q p L x b c j θ α)

abbrev R (_ : Prepare q p L x b c j θ α) := (active q p L x).erase b
abbrev P (_ : Prepare q p L x b c j θ α) := boardSet p j q b c (active q p L x)
abbrev B (_ : Prepare q p L x b c j θ α) := Remaining L α θ ((active q p L x).erase b)

include a

theorem free (r i) (me : i ∈ exposed p q r) : α i = x i ∨ x i ∉ L (r,i) := by
  by_cases hit : i ∈ a.R.image j
  · obtain ⟨t,mt,rfl⟩ := mem_image.mp hit
    have sp : j t ∈ special q p L x := by
      unfold special
      rw [← a.sel.img]
      exact mem_image.mpr ⟨t,(mem_erase.mp mt).2,rfl⟩
    exact .inr (a.h.special_free sp me)
  exact .inl (a.off i hit)

theorem same_c : α c = x c := by
  apply a.off
  intro hit
  obtain ⟨r,mr,eq⟩ := mem_image.mp hit
  exact a.sel.free _ mr eq

theorem same_z (out : z ∉ special q p L x) : α z = x z := by
  apply a.off
  intro hit
  obtain ⟨r,mr,rfl⟩ := mem_image.mp hit
  unfold special at out
  rw [← a.sel.img] at out
  exact out (mem_image.mpr ⟨r,(mem_erase.mp mr).2,rfl⟩)

theorem original {r : Row n} {i : Col n} (fresh : r ∉ a.R) (un : α i = x i) :
    a.B (r,i) = Residue L x (r,i) := by
  change (if r ∈ a.R then _ else Residue L α (r,i)) = _
  rw [ite_eq_right fresh]
  change (L (r,i)).erase (α i) = _
  rw [un]
  rfl

theorem at_q : a.B (q,c) = L (q,c) := by
  rw [a.original a.sel.shape.qr a.same_c]
  exact erase_eq_of_notMem (a.h.special_free a.sel.special (in_exposed.mpr (.inl rfl)))

theorem at_b : a.B (b,c) = L (b,c) := by
  rw [a.original a.sel.shape.br a.same_c]
  have ne : c ≠ p b := a.sel.hit ▸ a.sel.ne _ a.sel.mb
  exact erase_eq_of_notMem (a.h.special_free a.sel.special (in_exposed.mpr (.inr ne)))

theorem margin (e) (_ : e.2 ∈ a.P e.1) :
    n < (a.B e).card + floor a.R e.1 := by
  have ge := a.h.sizeD α e
  unfold B Remaining floor
  by_cases m : e.1 ∈ a.R
  · rw [ite_eq_left m,ite_eq_left m]
    by_cases yes : θ e.1 ∈ Residue L α e
    · rw [card_erase_of_mem yes]
      omega
    rw [erase_eq_of_notMem yes]
    omega
  rw [ite_eq_right m,ite_eq_right m]
  omega

theorem bonus (e) (m : e.2 ∈ a.P e.1) (eq : e.2 = c) :
    n+1 < (a.B e).card + floor a.R e.1 := by
  rcases e with ⟨r,i⟩
  change i = c at eq
  subst i
  have pubr : c ∈ exposed p q r :=
    ((a.sel.visible (r,c)).mp (in_extra.mpr (.inr m))).1
  have size : (Residue L α (r,c)).card = n+1 := by
    change ((L (r,c)).erase (α c)).card = n+1
    rw [a.same_c,erase_eq_of_notMem (a.h.special_free a.sel.special pubr),a.h.size]
  change n+1 < (if r ∈ a.R then (Residue L α (r,c)).erase (θ r)
    else Residue L α (r,c)).card + floor a.R r
  unfold floor
  by_cases yes : r ∈ a.R
  · rw [ite_eq_left yes,ite_eq_left yes]
    by_cases hit : θ r ∈ Residue L α (r,c)
    · rw [card_erase_of_mem hit,size]
      omega
    rw [erase_eq_of_notMem hit,size]
    omega
  rw [ite_eq_right yes,ite_eq_right yes,size]
  omega


theorem unpainted (e : Cell n) (me : e.2 ∈ exposed p q e.1)
    (no : ¬ Marked j a.R e) : e.2 ∈ extra a.P q c e.1 :=
  (a.sel.visible e).mpr ⟨me,no⟩

theorem restored (fit : Painted (extra a.P q c) a.B w) :
    Painted (exposed p q) (Residue L x) (add_back j θ a.R w) := by
  constructor
  · rintro ⟨r,i⟩ mi
    unfold add_back
    split
    next yes =>
      change r ∈ a.R ∧ i = j r at yes
      rw [yes.2]
      exact (a.pick r yes.1).2.1
    next no =>
      obtain ⟨listed,col,_⟩ := keep_color (fit.1 _ (a.unpainted _ mi no))
      apply mem_erase.mpr
      refine ⟨?_,listed⟩
      rcases a.free _ _ mi with eq|diff
      · change w (r,i) ≠ x i
        rw [← eq]
        exact col
      · exact fun eq => diff (eq ▸ listed)
  intro e me f mf meet eq
  unfold add_back at eq
  split at eq <;> split at eq
  next l r =>
    have same : e.1 = f.1 := by
      rcases meet with row|col
      · exact row
      exact a.sel.separate (mem_erase.mp l.1).2 (mem_erase.mp r.1).2
        (l.2.symm.trans (col.trans r.2))
    exact Prod.ext same (l.2.trans ((congrArg j same).trans r.2.symm))
  next l r =>
    exfalso
    exact off_selected a.ends (fit.1 f (a.unpainted f mf r)) l
      (meet.imp Eq.symm Eq.symm) eq.symm
  next l r =>
    exfalso
    exact off_selected a.ends (fit.1 e (a.unpainted e me l)) r meet eq
  next l r => exact fit.2 e (a.unpainted e me l) f (a.unpainted f mf r) meet eq

theorem finish {κ : ℕ} (out : κ ∉ Residue L x (b,p b))
    (res : ∃ w, Painted (extra a.P q c) a.B w ∧
      ∃ f : Cell n, f.2 ∈ extra a.P q c f.1 ∧ f.1 = b ∧ w f = κ) : Extends L x := by
  obtain ⟨v,fit,⟨r,i⟩,me,eq,hi⟩ := res
  change r = b at eq
  subst r
  apply a.h.fill (w := add_back j θ a.R v)
  refine ⟨a.restored fit,?_⟩
  intro t mt
  by_cases tb : t = b
  · subst t
    obtain ⟨pubr,no⟩ := (a.sel.visible _).mp me
    have mi : i ∈ pub p b := in_pub.mpr ((in_exposed.mp pubr).resolve_left a.sel.shape.diff)
    exact ⟨i,mi,by rw [add_back,ite_eq_right no,hi]; exact out⟩
  have inR : t ∈ a.R := mem_erase.mpr ⟨tb,mt⟩
  have yes : Marked j a.R (t,j t) := ⟨inR,rfl⟩
  refine ⟨j t,(a.pick _ inR).1,?_⟩
  rw [add_back,ite_eq_left yes]
  exact (a.pick _ inR).2.2

#print axioms Almost.prepare
#print axioms margin
#print axioms bonus
#print axioms restored
#print axioms finish
end Prepare
end U3DiffPrivate
end
