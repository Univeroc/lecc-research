import LECC_U3_DIFF_EXCEPTION

/-!
# A test for extending any earlier rows by one more row
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Rectangle U3DiffOverlap.Shrink
open scoped Classical

namespace Frequency
variable {n m : ℕ} {R : Finset (Row n)} {L : Lists n} {x : Word n}
    {b : Row n} {w : Cell n → ℕ} {E : Col n → Finset ℕ}

structure Colored (L : Lists n) (x : Word n) (R : Finset (Row n))
    (w : Cell n → ℕ) : Prop where
  listed : ∀ r ∈ R, ∀ i, w (r,i) ∈ Residue L x (r,i)
  row : ∀ r ∈ R, Function.Injective (fun i => w (r,i))
  col : ∀ i, Set.InjOn (fun r => w (r,i)) ↑R

/-- Earlier color choices have to be compatible in the original graph. -/
def Accept (L : Lists n) (x : Word n) (R : Finset (Row n)) :=
  ∃ w, Colored L x R w

def meet (L : Lists n) (R : Finset (Row n)) (b : Row n) (i : Col n) :=
  L (b,i) ∩ R.biUnion (fun r => L (r,i))

def support (L : Lists n) (b : Row n) (J : Finset (Col n)) (a : ℕ) :=
  J.filter (fun i => a ∈ L (b,i))

def prior (L : Lists n) (R : Finset (Row n)) (b : Row n) (J : Finset (Col n)) (a : ℕ) :=
  R.filter (fun r => ∃ i ∈ J, a ∈ L (b,i) ∧ a ∈ L (r,i))

def cost (L : Lists n) (R : Finset (Row n)) (b : Row n)
    (E : Col n → Finset ℕ) (J : Finset (Col n)) (a : ℕ) :=
  (support L b J a).card - ((prior L R b J a).card +
    if ∃ i ∈ support L b J a, a ∉ E i then 1 else 0)

def available (L : Lists n) (x : Word n) (R : Finset (Row n)) (b : Row n)
    (w : Cell n → ℕ) (i : Col n) :=
  (Residue L x (b,i)) \ R.image (fun r => w (r,i))

/-- A finite sufficient condition on the original lists. The witness colors A
can be restricted to the union of the lists at the positions in J. -/
def Room (L : Lists n) (R : Finset (Row n)) (b : Row n)
    (E : Col n → Finset ℕ) (m : ℕ) : Prop :=
  ∀ J : Finset (Col n), J.Nonempty → ∀ W : Finset ℕ, W.card < J.card →
    (∃ i ∈ J, W.card + min (meet L R b i).card R.card + 1 < (L (b,i)).card) ∨
    ∃ A : Finset ℕ, Disjoint A W ∧ m < ∑ a ∈ A, cost L R b E J a

theorem representatives (big : n+1 ≤ (names E x).card + m) :
    ∃ U : Finset (Col n), Set.InjOn x ↑U ∧ (∀ i ∈ U, x i ∉ E i) ∧ Uᶜ.card ≤ m := by
  have each (a : ↥(names E x)) : ∃ i, x i ∉ E i ∧ x i = a.val := by
    obtain ⟨i,mem,eq⟩ := mem_image.mp a.property
    exact ⟨i,(mem_filter.mp mem).2,eq⟩
  choose g clear same using each
  have inj : Function.Injective g := fun i j h =>
    Subtype.ext ((same i).symm.trans ((congrArg x h).trans (same j)))
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro i mi j mj eq
    obtain ⟨r,_,rfl⟩ := mem_image.mp mi
    obtain ⟨s,_,rfl⟩ := mem_image.mp mj
    exact congrArg g (Subtype.ext ((same r).symm.trans (eq.trans (same s))))
  · intro i mi
    obtain ⟨r,_,rfl⟩ := mem_image.mp mi
    exact clear _
  rw [card_compl,card_image_of_injective _ inj,card_univ,Fintype.card_coe,Fintype.card_fin]
  omega

variable {J U : Finset (Col n)}

theorem blocked_by_earlier (h : Colored L x R w) {a : ℕ} (b : Row n) (J : Finset (Col n)) :
    (((support L b J a).filter (fun i => ∃ r ∈ R, w (r,i) = a))).card ≤
      (prior L R b J a).card := by
  let X := (support L b J a).filter (fun i => ∃ r ∈ R, w (r,i) = a)
  have each (i : X) : ∃ r ∈ R, w (r,i) = a := (mem_filter.mp i.property).2
  choose g inside eq using each
  have sub : univ.image g ⊆ prior L R b J a := by
    intro r mr
    obtain ⟨i,_,rfl⟩ := mem_image.mp mr
    obtain ⟨ji,hit⟩ := mem_filter.mp (mem_filter.mp i.property).1
    have m := (mem_erase.mp (h.listed _ (inside i) i.val)).2
    rw [eq] at m
    exact mem_filter.mpr ⟨inside _,i,ji,hit,m⟩
  have inj : Function.Injective g := by
    intro i j same
    apply Subtype.ext
    apply h.row _ (inside i)
    change w (g i,i) = w (g i,j)
    rw [eq i,same,eq j]
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le
  exact le


theorem blocked_by_port {a : ℕ} (good : Set.InjOn x ↑U)
    (clean : ∀ i ∈ U, x i ∉ E i) (L : Lists n) (b : Row n) (J : Finset (Col n)) :
    ((support L b J a).filter (fun i => x i = a)).card ≤
      (Uᶜ.filter (fun i => x i = a)).card +
        if ∃ i ∈ support L b J a, a ∉ E i then 1 else 0 := by
  let V := (support L b J a).filter (fun i => x i = a)
  have sub : V \ U ⊆ Uᶜ.filter (fun i => x i = a) := by
    intro i mi
    obtain ⟨mv,m⟩ := mem_sdiff.mp mi
    exact mem_filter.mpr ⟨mem_compl.mpr m,(mem_filter.mp mv).2⟩
  have cap := card_le_card sub
  have eq := card_sdiff_add_card_inter V U
  change V.card ≤ _
  split
  next _ =>
    have small : (V ∩ U).card ≤ 1 := by
      apply card_le_one.mpr
      intro i mi j mj
      obtain ⟨vi,ui⟩ := mem_inter.mp mi
      obtain ⟨vj,uj⟩ := mem_inter.mp mj
      exact good ui uj ((mem_filter.mp vi).2.trans (mem_filter.mp vj).2.symm)
    omega
  next no =>
    have empty : V ∩ U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i mi
      obtain ⟨mv,mu⟩ := mem_inter.mp mi
      obtain ⟨inside,same⟩ := mem_filter.mp mv
      exact no ⟨i,inside,by rw [← same]; exact clean i mu⟩
    rw [empty,card_empty] at eq
    omega

theorem cost_bound (h : Colored L x R w) (good : Set.InjOn x ↑U)
    (clean : ∀ i ∈ U, x i ∉ E i) {a : ℕ}
    (lost : a ∉ J.biUnion (available L x R b w)) :
    cost L R b E J a ≤ (Uᶜ.filter (fun i => x i = a)).card := by
  let Y := support L b J a
  have sub : Y ⊆ (Y.filter (fun i => x i = a)) ∪
      (Y.filter (fun i => ∃ r ∈ R, w (r,i) = a)) := by
    intro i mi
    by_cases hit : x i = a
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mi,hit⟩))
    obtain ⟨ji,fit⟩ := mem_filter.mp mi
    have mem : a ∈ R.image (fun r => w (r,i)) := by
      by_contra out
      exact lost (mem_biUnion.mpr ⟨i,ji,mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hit,fit⟩,out⟩⟩)
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mi,mem_image.mp mem⟩))
  have le := (card_le_card sub).trans (card_union_le _ _)
  have a1 := blocked_by_earlier (a := a) h b J
  have a2 := blocked_by_port (a := a) good clean L b J
  unfold cost
  unfold Y at le
  omega

theorem sum_bound (h : Colored L x R w) (big : n+1 ≤ (names E x).card + m)
    (A : Finset ℕ) (outside : Disjoint A (J.biUnion (available L x R b w))) :
    ∑ a ∈ A, cost L R b E J a ≤ m := by
  obtain ⟨U,inj,good,small⟩ := representatives big
  calc
    _ ≤ ∑ a ∈ A, (Uᶜ.filter (fun i => x i = a)).card :=
      sum_le_sum (fun _ ma => cost_bound h inj good (disjoint_left.mp outside ma))
    _ = ∑ i ∈ Uᶜ, (A.filter (fun a => x i = a)).card := by
      simp_rw [card_eq_sum_ones,sum_filter]
      exact sum_comm
    _ ≤ ∑ _i ∈ Uᶜ, 1 := by
      apply sum_le_sum
      intro i _
      exact card_le_one.mpr (fun a ma b mb =>
        (mem_filter.mp ma).2.symm.trans (mem_filter.mp mb).2)
    _ ≤ m := by simpa using small

theorem column_bound (h : Colored L x R w) (b : Row n) (i : Col n) :
    (L (b,i)).card ≤ (available L x R b w i).card + min (meet L R b i).card R.card + 1 := by
  have sub : L (b,i) ⊆ insert (x i) (available L x R b w i ∪ meet L R b i) := by
    intro a ma
    by_cases eq : a = x i
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases inR : a ∈ R.image (fun r => w (r,i))
    · obtain ⟨r,mr,rfl⟩ := mem_image.mp inR
      exact mem_union.mpr (.inr (mem_inter.mpr ⟨ma,
        mem_biUnion.mpr ⟨r,mr,(mem_erase.mp (h.listed _ mr i)).2⟩⟩))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,ma⟩,inR⟩))
  have le := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  let T := R.image (fun r => w (r,i))
  have sub2 : L (b,i) ⊆ insert (x i) (available L x R b w i ∪ T) := by
    intro a ma
    by_cases eq : a = x i
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases inR : a ∈ T
    · exact mem_union.mpr (.inr inR)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,ma⟩,inR⟩))
  have le2 := (card_le_card sub2).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have ct : T.card ≤ R.card := card_image_le
  omega

theorem extend (h : Colored L x R w) (big : n+1 ≤ (names E x).card + m)
    (ok : Room L R b E m) :
    ∃ f : Word n, Function.Injective f ∧ ∀ i, f i ∈ available L x R b w i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (available L x R b w)).mp
  intro S
  by_contra! lt
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp at lt
  rcases ok S ne _ lt with ⟨i,mi,less⟩|⟨A,out,more⟩
  · have sub : available L x R b w i ⊆ S.biUnion (available L x R b w) :=
      fun _ fit => mem_biUnion.mpr ⟨i,mi,fit⟩
    have cap := card_le_card sub
    have bound := column_bound h b i
    omega
  exact not_lt_of_ge (sum_bound h big A out) more

#print axioms blocked_by_earlier
#print axioms cost_bound
#print axioms sum_bound
#print axioms extend

theorem append (h : Colored L x R w) (fresh : b ∉ R)
    (big : n+1 ≤ (names E x).card + m) (ok : Room L R b E m) :
    Accept L x (insert b R) := by
  obtain ⟨f,inj,fit⟩ := extend h big ok
  let z : Cell n → ℕ := fun e => if e.1 = b then f e.2 else w e
  have atb (i) : z (b,i) = f i := ite_eq_left rfl
  have priorw (r) (mr : r ∈ R) (i) : z (r,i) = w (r,i) := by
    have ne : r ≠ b := fun eq => fresh (eq ▸ mr)
    exact ite_eq_right ne
  have diff (i) (r) (mr : r ∈ R) : z (b,i) ≠ z (r,i) := by
    rw [atb,priorw r mr]
    intro eq
    exact (mem_sdiff.mp (fit i)).2 (mem_image.mpr ⟨r,mr,eq.symm⟩)
  refine ⟨z,?_,?_,?_⟩
  · intro r mr i
    rcases mem_insert.mp mr with rfl|mr
    · rw [atb]
      exact (mem_sdiff.mp (fit i)).1
    rw [priorw r mr]
    exact h.listed r mr i
  · intro r mr i j eq
    change z (r,i) = z (r,j) at eq
    rcases mem_insert.mp mr with rfl|mr
    · exact inj (by rwa [atb,atb] at eq)
    apply h.row _ mr
    rwa [priorw r mr,priorw r mr] at eq
  intro i r mr t mt eq
  change z (r,i) = z (t,i) at eq
  rcases mem_insert.mp mr with rfl|hr <;> rcases mem_insert.mp mt with rfl|ht
  · rfl
  · exact (diff _ _ ht eq).elim
  · exact (diff _ _ hr eq.symm).elim
  rw [priorw r hr,priorw t ht] at eq
  exact h.col i hr ht eq

/-- Seed rows may be discharged separately. All subsequent steps can be
certified by the incidence inequalities on the original lists. -/
def Seed (L : Lists n) (R : Finset (Row n)) (F : Col n → Finset ℕ) (m : ℕ) :=
  ∀ x : Word n, n+1 ≤ (names F x).card + m → Accept L x R

theorem Seed.empty : Seed L ∅ E m := by
  intro y _
  refine ⟨fun _ => 0,?_,?_,?_⟩
  · simp
  · simp
  intro _ r mr
  simp at mr

theorem Seed.insert (h : Seed L R E m) (fresh : b ∉ R) (ok : Room L R b E m) :
    Seed L (insert b R) E m := by
  intro y big
  obtain ⟨w,hw⟩ := h y big
  exact append hw fresh big ok

theorem Seed.full (h : Seed L univ E m) (big : n+1 ≤ (names E x).card + m) :
    Extends L x := by
  obtain ⟨w,good⟩ := h x big
  refine ⟨w,fun e => good.listed e.1 (mem_univ _) e.2,?_⟩
  rintro ⟨r,i⟩ ⟨t,j⟩ (same|same) eq
  · change r = t at same
    subst t
    exact Prod.ext rfl (good.row r (mem_univ _) eq)
  change i = j at same
  subst j
  exact Prod.ext (good.col i (mem_univ _) (mem_univ _) eq) rfl

theorem Seed.uniform (h : Seed L univ E m) (hm : m ≤ n) (cap : ∀ i, (E i).card ≤ m) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (names F y).card → Extends L y := by
  refine ⟨n+1-m,E,by omega,Nat.sub_le _ _,fun i => ?_,fun y big => h.full ?_⟩
  · have := cap i
    omega
  omega

#print axioms Seed.insert
#print axioms Seed.full
#print axioms Seed.uniform


variable {F : Col n → Finset ℕ}
variable {I D G V : Type} [Fintype I] [Fintype D] [Fintype G]

/-- Shrink the entire rectangle, preserving the true port lists. -/
theorem Seed.strict (h : Seed L univ F m) (hm : m ≤ n) (cap : ∀ i, (F i).card ≤ m) (hn : 1 ≤ n)
    (g : D → Sym2 V) (nl : ∀ e, ¬(g e).IsDiag)
    (o : I → V) (σ : I → Col n) (inj : Function.Injective σ)
    (smaller : LECC.Ports.Smaller (n+1) (Fintype.card ((D ⊕ I) ⊕ Cell n)))
    (s : (D ⊕ I) ⊕ Cell n → ℕ)
    (hr : LECC.General.Proper (LECC.Ports.join g o edge (attach σ)) s)
    (bd : ∀ e, s e < n+1)
    (A : D → Finset ℕ) (P : I → Finset ℕ) (J : Lists n)
    (large : ∀ e, n+1 ≤ (A e).card) (ports : ∀ i, n+1 ≤ (P i).card)
    (inc : ∀ e, L e ⊆ J e) :
    ∃ c, LECC.General.Proper (LECC.Ports.join g o edge (attach σ)) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim A P) J e := by
  have : Nonempty (U3DiffOverlap.Rectangle.Cell (n+1)) := ⟨(⟨0,hn⟩,0)⟩
  obtain ⟨r,F,_,rb,room,solve⟩ := h.uniform hm cap
  have inside : LECC.Ports.Extends edge (attach σ) P J (cut σ F P r)
      (r - (n+1 - Fintype.card I)) := by
    intro x _ score
    obtain ⟨y,on,many⟩ := extend_score σ inj F P x score
    obtain ⟨w,good,proper⟩ := solve y many
    refine ⟨w,fit_inner σ inj x w proper ?_,fun e => inc e (mem_erase.mp (good e)).2⟩
    intro i e eq
    rw [← on i,eq]
    exact (mem_erase.mp (good e)).1
  have ord := ordinary_distinct g o σ inj s hr bd
  refine LECC.Ports.strict smaller nl hr bd ord large ports inside ?_ ?_ ?_
  · intro i
    unfold cut
    split
    · exact Subset.rfl
    · exact sdiff_subset
  · omega
  · intro i
    have d := Fintype.card_le_of_injective σ inj
    rw [Fintype.card_fin] at d
    have cap := ports i
    unfold cut
    split
    · omega
    · have le := card_le_card_sdiff_add_card (s := P i) (t := F (σ i))
      have eq := room (σ i)
      omega

variable {g : G → Sym2 V} {s : G → ℕ}

/-- Apply the reduction in an arbitrary edge-indexed graph. -/
theorem Seed.embedded (h : Seed L univ F m) (hm : m ≤ n) (cap : ∀ i, (F i).card ≤ m) (hn : 1 ≤ n)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e := by
  have sm : LECC.Ports.Smaller (n+1) (Fintype.card H.Split) := by
    rw [H.cardinal]
    exact smaller
  apply H.back ord bd nl A
  exact h.strict hm cap hn H.outer (fun d => nl d.val) H.other H.slot
    (H.slots_injective ord bd) sm (s ∘ H.relabel) (H.ordinary ord bd nl)
    (fun j => bd (H.relabel j)) (fun d => A d.val) (fun a => A a.val)
    (A ∘ H.pick) (fun d => sz d.val) (fun a => sz a.val) inc



#print axioms Seed.strict
#print axioms Seed.embedded

end Frequency
end U3DiffPrivate
end
