import LECC_U3_DIFF_MATCH

/-!
# Proper public cells and one outside choice per tight row
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ}

abbrev Lists (n : ℕ) := Cell n → Finset ℕ
abbrev Word (n : ℕ) := Col n → ℕ

def Residue (L : Lists n) (x : Word n) (e : Cell n) :=
  (L e).erase (x e.2)

def Clear (L : Lists n) (x : Word n) : Prop :=
  ∀ b : Row n, ∀ W : Finset ℕ, W.card = n → ¬ ∀ i, Residue L x (b,i) = W

structure Private (p : Row n → Col n) (L : Lists n) : Prop where
  size : ∀ e, (L e).card = n+1
  apart : ∀ b r, b ≠ r → Disjoint (L (b,p b)) (L (r,p b))

variable (p : Row n → Col n) (L : Lists n) (x : Word n)

def tight := univ.filter (fun b : Row n => x (p b) ∈ L (b,p b))

@[simp] theorem is_tight {b} : b ∈ tight p L x ↔ x (p b) ∈ L (b,p b) := by
  simp [tight]

def Success (w : Cell n → ℕ) : Prop :=
  Painted (pub p) (Residue L x) w ∧
  ∀ b ∈ tight p L x, ∃ i ∈ pub p b, w (b,i) ∉ Residue L x (b,p b)

def Mark (b : Row n) (i : Col n) (θ : ℕ) : Prop :=
  i ∈ pub p b ∧ θ ∈ Residue L x (b,i) ∧ θ ∉ Residue L x (b,p b)

variable {p L x}

theorem erase_lower {A : Finset ℕ} (size : A.card = n+1) (q : ℕ) :
    n ≤ (A.erase q).card := by
  by_cases hit : q ∈ A
  · rw [card_erase_of_mem hit,size]
    omega
  rw [erase_eq_of_notMem hit,size]
  omega

theorem Private.sizeD (h : Private p L) (x : Word n) (e) :
    n ≤ (Residue L x e).card := erase_lower (h.size e) _

theorem Private.tight_size (h : Private p L) {b} (m : b ∈ tight p L x) :
    (Residue L x (b,p b)).card = n := by
  change ((L (b,p b)).erase (x (p b))).card = n
  rw [card_erase_of_mem ((is_tight p L x).mp m),h.size]
  rfl

theorem Private.untouched (h : Private p L) {b r} (m : b ∈ tight p L x)
    (ne : b ≠ r) : x (p b) ∉ L (r,p b) :=
  disjoint_left.mp (h.apart b r ne) ((is_tight p L x).mp m)

theorem Private.inj (h : Private p L) (x : Word n) : Set.InjOn p ↑(tight p L x) := by
  intro b mb r mr eq
  by_contra ne
  have m := (is_tight p L x).mp mr
  rw [← eq] at m
  exact h.untouched mb ne m

theorem Private.public_full (h : Private p L) {b} (m : b ∈ tight p L x)
    {i} (r : Row n) (eq : i = p b) (pubr : i ∈ pub p r) :
    x i ∉ L (r,i) := by
  subst i
  exact h.untouched m (fun same => (in_pub.mp pubr) (congrArg p same))

theorem Private.one_mark (h : Private p L) (c : Clear L x) {b} (m : b ∈ tight p L x) :
    ∃ i θ, Mark p L x b i θ := by
  by_contra no
  apply c b _ (h.tight_size m)
  intro i
  apply eq_of_subset_of_card_le _ ((h.tight_size m).le.trans (h.sizeD x _))
  intro θ fit
  by_contra out
  by_cases eq : i = p b
  · exact out (eq ▸ fit)
  exact no ⟨i,θ,in_pub.mpr eq,fit,out⟩

theorem Private.multi_marks (h : Private p L) (big : 1 < (tight p L x).card) :
    ∃ (j : Row n → Col n) (θ : Row n → ℕ), Set.InjOn j ↑(tight p L x) ∧
      ∀ r ∈ tight p L x, Mark p L x r (j r) (θ r) ∧
        ∃ b ∈ tight p L x, j r = p b := by
  let T := tight p L x
  obtain ⟨next,ni,active⟩ := next_row T big
  let j := p ∘ next
  have ji : Set.InjOn j ↑T := fun r mr s ms eq =>
    ni mr ms (h.inj x (active r mr).1 (active s ms).1 eq)
  have success (r : Row n) : ∃ θ : ℕ, r ∈ T → Mark p L x r (j r) θ := by
    by_cases m : r ∈ T
    · obtain ⟨nr,ne⟩ := active r m
      have pubr : j r ∈ pub p r := in_pub.mpr (fun eq => ne (h.inj x nr m eq))
      have hi : (Residue L x (r,j r)).card = n+1 := by
        change ((L (r,j r)).erase (x (j r))).card = n+1
        have free : x (j r) ∉ L (r,j r) := h.untouched nr ne
        rw [erase_eq_of_notMem free,h.size]
      have lt : (Residue L x (r,p r)).card < (Residue L x (r,j r)).card := by
        rw [hi,h.tight_size m]
        omega
      obtain ⟨θ,fit,out⟩ := exists_mem_notMem_of_card_lt_card lt
      exact ⟨θ,fun _ => ⟨pubr,fit,out⟩⟩
    exact ⟨0,fun k => (m k).elim⟩
  choose θ ok using success
  exact ⟨j,θ,ji,fun r mr => ⟨ok r mr,next r,(active r mr).1,rfl⟩⟩

theorem Private.none (h : Private p L) (empty : tight p L x = ∅) :
    ∃ w, Success p L x w := by
  obtain ⟨w,fit⟩ := paint_plain (Residue L x) (size_pub p) (cap_pub p)
    (fun e _ => h.sizeD x e)
  exact ⟨w,fit,by simp [empty]⟩

theorem Private.singleton (h : Private p L) (c : Clear L x) {b}
    (one : tight p L x = {b}) : ∃ w, Success p L x w := by
  obtain ⟨i,θ,mi,hit,out⟩ := h.one_mark c (b := b) (by simp [one])
  obtain ⟨u,hu,top⟩ := number_top (size_pub p) (cap_pub p) (b,i) mi
  have len (e) (_ : e.2 ∈ pub p e.1) : n < (Residue L x e).card + 1 :=
    Nat.lt_succ_of_le (h.sizeD x e)
  obtain ⟨w,fit,f,m,eq,fw⟩ := paint_request (Residue L x) hu (fun _ => 1)
    hu.lo len (b,i) mi top θ hit
  refine ⟨w,fit,?_⟩
  intro d md
  rw [one,mem_singleton] at md
  subst d
  rcases f with ⟨r,j⟩
  change r = b at eq
  subst r
  exact ⟨j,m,by rw [fw]; exact out⟩


/-- At any prepainted column the port color is absent in every public
cell, so the column ban can replace that port color instead of adding to it. -/
theorem Private.bans (h : Private p L)
    (j : Row n → Col n) (θ : Row n → ℕ) (R : Finset (Row n))
    (inj : Set.InjOn j ↑R)
    (active : ∀ r ∈ R, ∃ b ∈ tight p L x, j r = p b) :
    ∃ α : Word n, (∀ r ∈ R, α (j r) = θ r) ∧
      (∀ i ∉ R.image j, α i = x i) ∧
      ∀ r i, i ∈ pub p r → α i = x i ∨ x i ∉ L (r,i) := by
  let g := fun r : R => j r.val
  have gi : Function.Injective g := fun r s eq =>
    Subtype.ext (inj r.property s.property eq)
  let α := Function.extend g (fun r => θ r.val) x
  have same (i) (off : i ∉ R.image j) : α i = x i := by
    apply Function.extend_apply'
    rintro ⟨r,eq⟩
    exact off (mem_image.mpr ⟨r.val,r.property,eq⟩)
  refine ⟨α,fun r m => gi.extend_apply _ _ ⟨r,m⟩,same,?_⟩
  intro r i mi
  by_cases used : i ∈ R.image j
  · obtain ⟨s,ms,rfl⟩ := mem_image.mp used
    obtain ⟨t,mt,eq⟩ := active s ms
    exact .inr (h.public_full mt r eq mi)
  exact .inl (same i used)

def Remaining (L : Lists n) (α : Word n) (θ : Row n → ℕ) (R : Finset (Row n))
    (e : Cell n) := if e.1 ∈ R then (Residue L α e).erase (θ e.1) else Residue L α e

def floor (R : Finset (Row n)) (r : Row n) : ℕ := if r ∈ R then 2 else 1

theorem Private.remaining_len (h : Private p L) (α : Word n) (θ : Row n → ℕ)
    (R : Finset (Row n)) (e : Cell n) :
    n < (Remaining L α θ R e).card + floor R e.1 := by
  have le := h.sizeD α e
  unfold Remaining floor
  by_cases m : e.1 ∈ R
  · rw [ite_eq_left m,ite_eq_left m]
    by_cases hit : θ e.1 ∈ Residue L α e
    · rw [card_erase_of_mem hit]
      omega
    rw [erase_eq_of_notMem hit]
    omega
  rw [ite_eq_right m,ite_eq_right m]
  omega

variable {j : Row n → Col n} {θ : Row n → ℕ} {R : Finset (Row n)}
    {α : Word n} {w : Cell n → ℕ}

def Marked (j : Row n → Col n) (R : Finset (Row n)) (e : Cell n) :=
  e.1 ∈ R ∧ e.2 = j e.1

theorem rem_mem (e : Cell n) (m : e.2 ∈ pub p e.1) (un : ¬ Marked j R e) :
    e.2 ∈ residual p j R e.1 :=
  in_residual.mpr ⟨in_pub.mp m,fun r h => un ⟨r,h⟩⟩

theorem keep_color {e : Cell n} (mem : w e ∈ Remaining L α θ R e) :
    w e ∈ L e ∧ w e ≠ α e.2 ∧ (e.1 ∈ R → w e ≠ θ e.1) := by
  unfold Remaining at mem
  split at mem
  next r =>
    obtain ⟨row,m⟩ := mem_erase.mp mem
    obtain ⟨col,listed⟩ := mem_erase.mp m
    exact ⟨listed,col,fun _ => row⟩
  next r =>
    obtain ⟨col,listed⟩ := mem_erase.mp mem
    exact ⟨listed,col,fun h => (r h).elim⟩

theorem off_selected (ends : ∀ r ∈ R, α (j r) = θ r)
    {e f : Cell n} (me : w e ∈ Remaining L α θ R e) (mf : Marked j R f)
    (meet : e.1 = f.1 ∨ e.2 = f.2) : w e ≠ θ f.1 := by
  obtain ⟨_,col,row⟩ := keep_color me
  rcases meet with eq|eq
  · rw [← eq]
    exact row (eq.symm ▸ mf.1)
  · rw [← ends _ mf.1,← mf.2,← eq]
    exact col

open scoped Classical in
def add_back (j : Row n → Col n) (θ : Row n → ℕ) (R : Finset (Row n))
    (w : Cell n → ℕ) (e : Cell n) := if Marked j R e then θ e.1 else w e

theorem paint_back (inj : Set.InjOn j ↑R) (ends : ∀ r ∈ R, α (j r) = θ r)
    (free : ∀ r i, i ∈ pub p r → α i = x i ∨ x i ∉ L (r,i))
    (mark : ∀ r ∈ R, Mark p L x r (j r) (θ r))
    (fit : Painted (residual p j R) (Remaining L α θ R) w) :
    Painted (pub p) (Residue L x) (add_back j θ R w) := by
  constructor
  · rintro ⟨r,i⟩ mi
    unfold add_back
    split
    next yes =>
      change r ∈ R ∧ i = j r at yes
      rw [yes.2]
      exact (mark r yes.1).2.1
    next no =>
      obtain ⟨listed,col,_⟩ := keep_color (fit.1 _ (rem_mem _ mi no))
      apply mem_erase.mpr
      refine ⟨?_,listed⟩
      rcases free r i mi with eq|diff
      · change w (r,i) ≠ x i
        rw [← eq]
        exact col
      · exact fun eq => diff (eq ▸ listed)
  intro e me f mf meet eq
  unfold add_back at eq
  split at eq <;> split at eq
  next a b =>
    have same : e.1 = f.1 := by
      rcases meet with r|r
      · exact r
      exact inj a.1 b.1 (a.2.symm.trans (r.trans b.2))
    exact Prod.ext same (a.2.trans ((congrArg j same).trans b.2.symm))
  next a b =>
    exfalso
    exact off_selected ends (fit.1 f (rem_mem f mf b)) a
      (meet.imp Eq.symm Eq.symm) eq.symm
  next a b =>
    exfalso
    exact off_selected ends (fit.1 e (rem_mem e me a)) b meet eq
  next a b => exact fit.2 e (rem_mem e me a) f (rem_mem f mf b) meet eq


theorem Private.many (h : Private p L) (big : 1 < (tight p L x).card) :
    ∃ w, Success p L x w := by
  obtain ⟨j,θ,ji,success⟩ := h.multi_marks big
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < (tight p L x).card by omega)
  let R := (tight p L x).erase b
  have ne : R.Nonempty := by
    apply card_pos.mp
    unfold R
    rw [card_erase_of_mem mb]
    omega
  have b0 : b ∉ R := notMem_erase b _
  have eq : insert b R = tight p L x := insert_erase mb
  have sub : R ⊆ tight p L x := erase_subset _ _
  have ri : Set.InjOn j ↑R := fun _ m _ k w => ji (sub m) (sub k) w
  have pi : Set.InjOn p ↑(insert b R) := by rw [eq]; exact h.inj x
  have outside (r) (mr : r ∈ insert b R) : j r ≠ p r :=
    in_pub.mp (success r (eq ▸ mr)).1.1
  have hole : j b ∉ full p := by
    obtain ⟨t,_,jt⟩ := (success b mb).2
    exact fun ins => in_full.mp ins t jt
  obtain ⟨v,num,hi,low⟩ := special_numbering p j R b ne b0 pi outside hole
  obtain ⟨α,ends,off,free⟩ := h.bans j θ R ri (fun r mr => (success r (sub mr)).2)
  have len (e) (_ : e.2 ∈ residual p j R e.1) :
      n < (Remaining L α θ R e).card + floor R e.1 :=
    h.remaining_len α θ R _
  have miss (e : Cell n) (m : e.2 ∈ residual p j R e.1) : floor R e.1 ≤ v e := by
    unfold floor
    split
    next yes => exact low e m yes
    next => exact num.lo e m
  have fresh : j b ∉ R.image j := by
    intro hit
    obtain ⟨a,ma,eqj⟩ := mem_image.mp hit
    exact b0 ((ji (sub ma) mb eqj) ▸ ma)
  have mem : j b ∈ residual p j R b :=
    in_residual.mpr ⟨in_pub.mp (success b mb).1.1,fun yes => (b0 yes).elim⟩
  have hit : θ b ∈ Remaining L α θ R (b,j b) := by
    simpa only [Remaining,ite_eq_right b0,Residue,off _ fresh] using
      (success b mb).1.2.1
  obtain ⟨w,fit,f,mf,row,fw⟩ :=
    paint_request _ num (floor R) miss len (b,j b) mem hi (θ b) hit
  have paint := paint_back ri ends free (fun r mr => (success r (sub mr)).1) fit
  refine ⟨_,paint,?_⟩
  intro r mr
  by_cases rb : r = b
  · subst r
    rcases f with ⟨t,i⟩
    change t = b at row
    subst t
    have no : ¬ Marked j R (b,i) := fun m => b0 m.1
    refine ⟨i,in_pub.mpr (in_residual.mp mf).1,?_⟩
    rw [add_back,ite_eq_right no,fw]
    exact (success b mb).1.2.2
  have inR : r ∈ R := mem_erase.mpr ⟨rb,mr⟩
  have yes : Marked j R (r,j r) := ⟨inR,rfl⟩
  refine ⟨j r,(success r mr).1.1,?_⟩
  rw [add_back,ite_eq_left yes]
  exact (success r mr).1.2.2

theorem Private.paint (h : Private p L) (c : Clear L x) :
    ∃ w, Success p L x w := by
  by_cases many : 1 < (tight p L x).card
  · exact h.many many
  by_cases one : (tight p L x).card = 1
  · obtain ⟨b,eq⟩ := card_eq_one.mp one
    exact h.singleton c eq
  exact h.none (card_eq_zero.mp (by omega))

#print axioms Private.multi_marks
#print axioms Private.bans
#print axioms paint_back
#print axioms Private.paint


/-- A completed rectangle in true colors and with the specified ports. -/
def Extends (L : Lists n) (x : Word n) : Prop :=
  ∃ f : Cell n → ℕ, (∀ e, f e ∈ Residue L x e) ∧
    ∀ a b, (a.1 = b.1 ∨ a.2 = b.2) → f a = f b → a = b

theorem Private.last (h : Private p L) (ok : Success p L x w) (b : Row n) :
    ∃ c ∈ Residue L x (b,p b), ∀ i ∈ pub p b, c ≠ w (b,i) := by
  let U := (pub p b).image (fun i => w (b,i))
  let W := Residue L x (b,p b)
  have le : U.card ≤ n := card_image_le.trans_eq (size_pub p b)
  have miss : ¬ W ⊆ U := by
    intro sub
    have eq : W = U := eq_of_subset_of_card_le sub (le.trans (h.sizeD x _))
    by_cases m : b ∈ tight p L x
    · obtain ⟨i,mi,out⟩ := ok.2 b m
      have mem : w (b,i) ∈ U := mem_image.mpr ⟨i,mi,rfl⟩
      exact out (show w (b,i) ∈ W by rw [eq]; exact mem)
    have absent : x (p b) ∉ L (b,p b) := fun j => m ((is_tight p L x).mpr j)
    have large : W.card = n+1 := by
      change ((L (b,p b)).erase (x (p b))).card = n+1
      rw [erase_eq_of_notMem absent,h.size]
    rw [eq] at large
    omega
  obtain ⟨c,mc⟩ := sdiff_nonempty.mpr miss
  obtain ⟨inside,out⟩ := mem_sdiff.mp mc
  exact ⟨c,inside,fun i mi eq => out (mem_image.mpr ⟨i,mi,eq.symm⟩)⟩

theorem Private.complete (h : Private p L) (c : Clear L x) : Extends L x := by
  obtain ⟨w,ok⟩ := h.paint c
  choose y listed avoid using h.last ok
  let f := fun e : Cell n => if e.2 = p e.1 then y e.1 else w e
  have all (e) : f e ∈ Residue L x e := by
    rcases e with ⟨r,i⟩
    change (if i = p r then y r else w (r,i)) ∈ Residue L x (r,i)
    split
    next eq => subst i; exact listed r
    next ne => exact ok.1.1 (r,i) (in_pub.mpr ne)
  have same (a b) (eq : a.2 = p a.1) (col : a.2 = b.2) (hit : f a = f b) :
      a = b := by
    have l := (mem_erase.mp (all a)).2
    have r := (mem_erase.mp (all b)).2
    have row : a.1 = b.1 := by
      by_contra ne
      have m1 : f a ∈ L (a.1,p a.1) := by rw [← eq]; exact l
      have m2 : f a ∈ L (b.1,p a.1) := by rw [← eq,col,hit]; exact r
      exact disjoint_left.mp (h.apart _ _ ne) m1 m2
    exact Prod.ext row col
  have in_row (r : Row n) (i j) (hit : f (r,i) = f (r,j)) : (r,i) = (r,j) := by
    change (if i = p r then y r else w (r,i)) =
      (if j = p r then y r else w (r,j)) at hit
    split at hit <;> split at hit
    next a b => rw [a,b]
    next a b => exact (avoid r _ (in_pub.mpr b) hit).elim
    next a b => exact (avoid r _ (in_pub.mpr a) hit.symm).elim
    next a b => exact ok.1.2 _ (in_pub.mpr a) _ (in_pub.mpr b) (.inl rfl) hit
  refine ⟨f,all,?_⟩
  rintro ⟨r,i⟩ ⟨s,j⟩ (row|col) hit
  · change r = s at row
    subst s
    exact in_row r _ _ hit
  · change i = j at col
    subst j
    by_cases a : i = p r
    · exact same (r,i) (s,i) a rfl hit
    by_cases b : i = p s
    · exact (same (s,i) (r,i) b rfl hit.symm).symm
    have eq : w (r,i) = w (s,i) := by simpa [f,a,b] using hit
    exact ok.1.2 _ (in_pub.mpr a) _ (in_pub.mpr b) (.inr rfl) eq

theorem clear_of_extends (h : Extends L x) : Clear L x := by
  obtain ⟨f,m,good⟩ := h
  intro b W sz same
  let r := fun i => f (b,i)
  have inj : Function.Injective r := fun i j eq =>
    congrArg Prod.snd (good (b,i) (b,j) (.inl rfl) eq)
  have sub : univ.image r ⊆ W := by
    intro c mc
    obtain ⟨i,_,rfl⟩ := mem_image.mp mc
    rw [← same i]
    exact m (b,i)
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,sz] at le
  omega

theorem Private.iff_clear (h : Private p L) (x : Word n) :
    Extends L x ↔ Clear L x :=
  ⟨clear_of_extends,h.complete⟩

#print axioms Private.last
#print axioms Private.complete
#print axioms clear_of_extends
#print axioms Private.iff_clear

end U3DiffPrivate
end
