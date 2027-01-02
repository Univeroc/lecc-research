import LECC_U3_DIFF_NUMBERED

/-!
# The unrestricted row when no designated private list loses a color
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {p : Row n → Col n} {q b : Row n} {c z : Col n}
    {L : Lists n} {x : Word n}

def switch (p : Row n → Col n) (q : Row n) (c : Col n) (r : Row n) :=
  if r = q then c else p r

def exposed (p : Row n → Col n) (q : Row n) (r : Row n) :=
  if r = q then univ else pub p r

@[simp] theorem in_exposed {r : Row n} {i : Col n} :
    i ∈ exposed p q r ↔ r = q ∨ i ≠ p r := by
  unfold exposed
  by_cases h : r = q <;> simp [h]

@[simp] theorem switch_self : switch p q c q = c := ite_eq_left rfl

theorem switch_other {r : Row n} (ne : r ≠ q) : switch p q c r = p r := ite_eq_right ne

theorem recover (p : Row n → Col n) (q : Row n) (c : Col n) :
    extra (pub (switch p q c)) q c = exposed p q := by
  funext r
  ext i
  by_cases ne : r = q
  · subst r
    simp [extra,exposed,pub]
  simp [extra,exposed,pub,ne,switch_other ne]

theorem choose_hole (p : Row n → Col n) (q : Row n) :
    ∃ c : Col n, (∃ r, r ≠ q) → ∀ i, (∀ r, r ≠ q → p r = i) → i = c := by
  by_cases hit : ∃ c, ∀ r, r ≠ q → p r = c
  · obtain ⟨c,all⟩ := hit
    refine ⟨c,?_⟩
    rintro ⟨r,ne⟩ i same
    exact (same r ne).symm.trans (all r ne)
  exact ⟨0,fun _ i same => (hit ⟨i,same⟩).elim⟩

theorem ring_match (hole : (∃ r, r ≠ q) → ∀ i, (∀ r, r ≠ q → p r = i) → i = c)
    (ne : z ≠ c) :
    ∃ m : Row n → Col n, Function.Injective m ∧
      (∀ r, m r ∈ pub (switch p q c) r) ∧ m q = z ∧
      ∀ i, i ≠ c → ∃ r, m r = i := by
  let U := (univ : Finset (Row n)).erase q
  let Z := ((univ : Finset (Col n)).erase c).erase z
  let X := fun r : U => Z.erase (p r.val)
  have size : Fintype.card U = Z.card := by
    unfold U Z
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),
      card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  have hall (V : Finset U) : V.card ≤ (V.biUnion X).card := by
    rcases V.eq_empty_or_nonempty with rfl|⟨r,mr⟩
    · simp
    by_cases full : V = univ
    · subst V
      have sub : Z ⊆ univ.biUnion X := by
        intro i mi
        have some : ∃ a, a ≠ q ∧ p a ≠ i := by
          by_contra! no
          have eq := hole ⟨r.val,(mem_erase.mp r.property).1⟩ i no
          exact (mem_erase.mp (mem_erase.mp mi).2).1 eq
        obtain ⟨a,na,diff⟩ := some
        exact mem_biUnion.mpr ⟨⟨a,mem_erase.mpr ⟨na,mem_univ _⟩⟩,mem_univ _,
          mem_erase.mpr ⟨diff.symm,mi⟩⟩
      rw [card_univ,size]
      exact card_le_card sub
    have lt : V.card < Z.card := by
      rw [← size,← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,full⟩)
    have sub : X r ⊆ V.biUnion X := fun _ h => mem_biUnion.mpr ⟨r,mr,h⟩
    refine le_trans ?_ (card_le_card sub)
    unfold X
    by_cases hit : p r.val ∈ Z
    · rw [card_erase_of_mem hit]
      omega
    rw [erase_eq_of_notMem hit]
    omega
  obtain ⟨f,inj,fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' X).mp hall
  let m (a : Row n) := if h : a ∈ U then f ⟨a,h⟩ else z
  have mq : m q = z := by simp [m,U]
  have link (r : U) : m r.val = f r := by simp [m,r.property]
  have outside (a : Row n) (na : a ≠ q) : m a ≠ z ∧ m a ≠ c ∧ m a ≠ p a := by
    let r : U := ⟨a,mem_erase.mpr ⟨na,mem_univ _⟩⟩
    obtain ⟨miss,inZ⟩ := mem_erase.mp (fit r)
    obtain ⟨nz,stay⟩ := mem_erase.mp inZ
    rw [show m a = f r from link r]
    exact ⟨nz,(mem_erase.mp stay).1,miss⟩
  have minj : Function.Injective m := by
    intro a b eq
    by_cases aq : a = q
    · rw [aq,mq] at eq
      by_contra diff
      exact (outside b (fun e => diff (aq.trans e.symm))).1 eq.symm
    by_cases bq : b = q
    · rw [bq,mq] at eq
      exact ((outside a aq).1 eq).elim
    have ma : a ∈ U := mem_erase.mpr ⟨aq,mem_univ _⟩
    have mb : b ∈ U := mem_erase.mpr ⟨bq,mem_univ _⟩
    exact congrArg Subtype.val (inj ((link ⟨a,ma⟩).symm.trans (eq.trans (link ⟨b,mb⟩))))
  have img : univ.image f = Z := by
    apply eq_of_subset_of_card_le
    · intro i mi
      obtain ⟨r,_,rfl⟩ := mem_image.mp mi
      exact (mem_erase.mp (fit _)).2
    rw [card_image_of_injective _ inj,card_univ,size]
  refine ⟨m,minj,?_,mq,?_⟩
  · intro r
    by_cases rq : r = q
    · rw [rq,mq,in_pub,switch_self]
      exact ne
    rw [in_pub,switch_other rq]
    exact (outside _ rq).2.2
  intro i ic
  by_cases iz : i = z
  · exact ⟨q,mq.trans iz.symm⟩
  have mZ : i ∈ univ.image f := by
    rw [img]
    exact mem_erase.mpr ⟨iz,mem_erase.mpr ⟨ic,mem_univ _⟩⟩
  obtain ⟨r,_,eq⟩ := mem_image.mp mZ
  exact ⟨r.val,(link r).trans eq⟩


theorem ring_plan (hole : (∃ r, r ≠ q) → ∀ i, (∀ r, r ≠ q → p r = i) → i = c)
    (ne : z ≠ c) :
    ∃ u, Plan (pub (switch p q c)) q c u (fun _ => 1) ∧
      u (q,z) = n ∧
      (∀ e : Cell n, e.2 ∈ pub (switch p q c) e.1 → e.2 = c → u e < n) := by
  obtain ⟨m,inj,fit,qz,full⟩ := ring_match hole ne
  let a := switch p q c
  have cover (i) (mi : i ∈ U3DiffPrivate.full a) : ∃ r, m r = i :=
    full i (by simpa [a] using in_full.mp mi q)
  obtain ⟨u,num,top,rest⟩ := make_top (size_pub a) inj fit (no_full a m cover)
  have gap : c ∉ pub a q := by simp [a]
  refine ⟨u,⟨gap,num,num.lo,fun _ => le_rfl⟩,by rw [← qz,top],?_⟩
  intro e he eq
  apply rest _ he
  intro hit
  have eqU : univ.image m = univ := by
    apply eq_univ_of_forall
    intro i
    by_cases ic : i = c
    · exact mem_image.mpr ⟨e.1,mem_univ _,(hit.symm.trans eq).trans ic.symm⟩
    obtain ⟨r,ok⟩ := full _ ic
    exact mem_image.mpr ⟨r,mem_univ _,ok⟩
  have k := congrArg Finset.card eqU
  rw [card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at k
  omega

theorem clear_alternative (q : Row n) (size : ∀ e, n ≤ (L e).card)
    (clear : ∀ W : Finset ℕ, W.card = n → ¬ ∀ i, L (q,i) = W) (c : Col n) :
    ∃ z, z ≠ c ∧
      (n < (L (q,c)).card ∨ ∃ φ, φ ∈ L (q,z) ∧ φ ∉ L (q,c)) := by
  have lo (i) : n ≤ (L (q,i)).card := size _
  by_cases big : n < (L (q,c)).card
  · have many : 1 < (univ : Finset (Col n)).card := by
      rw [card_univ,Fintype.card_fin]
      have hn := Nat.zero_lt_of_lt q.isLt
      omega
    obtain ⟨z,_,ne⟩ := exists_mem_ne many c
    exact ⟨z,ne,.inl big⟩
  have eq := le_antisymm (le_of_not_gt big) (lo c)
  by_contra! no
  apply clear _ eq
  intro i
  by_cases ic : i = c
  · rw [ic]
  apply eq_of_subset_of_card_le _ (eq.le.trans (lo i))
  exact fun φ m => (no i ic).2 φ m

theorem shortened (p : Row n → Col n) (q : Row n)
    (size : ∀ e, n ≤ (L e).card)
    (clear : ∀ W : Finset ℕ, W.card = n → ¬ ∀ i, L (q,i) = W) :
    ∃ w, Painted (exposed p q) L w := by
  obtain ⟨c,hole⟩ := choose_hole p q
  obtain ⟨z,ne,alt⟩ := clear_alternative q size clear c
  obtain ⟨u,plan,top,gap⟩ := ring_plan hole ne
  have fit : plan.Fine L :=
    plan.blocked (fun e _ => Nat.lt_succ_of_le (size e)) (.inr gap)
  rw [← recover p q c]
  rcases alt with long|⟨φ,mz,no⟩
  · exact plan.ordinary fit long
  have m : z ∈ pub (switch p q c) q := by simpa using ne
  exact plan.defend fit (size _) m top mz no

theorem unmarked (p : Row n → Col n) (q : Row n)
    (size : ∀ e, (L e).card = n+1) (clear : Clear L x) :
    ∃ w, Painted (exposed p q) (Residue L x) w :=
  shortened p q (fun e => erase_lower (size e) _) (clear q)

#print axioms shortened
#print axioms ring_match
#print axioms ring_plan
#print axioms unmarked
end U3DiffPrivate
end
