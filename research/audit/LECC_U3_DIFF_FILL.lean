import LECC_U3_DIFF_DEMAND

/-!
# Every held row can be filled after excluding all the other rows
-/
noncomputable section
namespace U3DiffPrivate
open Finset
open scoped Classical
namespace Profile
namespace Demand

variable {n d : ℕ} {V F : Table n} {J : Finset (Col n)} {w : Paint n}
    {a : ℕ} {i : Col n}

def Hold (V : Table n) (d : ℕ) (w : Paint n) :=
  Valid (low V d) w ∧ w.dom.card = target V d

structure Light (d : ℕ) (F : Table n) : Prop where
  cells : ∀ i, (F i).card ≤ d
  names : ∀ a, (places F a).card ≤ d

def usable (V F : Table n) (w : Paint n) :=
  fun i => (V i \ F i) \ ink w

theorem Hold.valid (h : Hold V d w) : Valid V w :=
  ⟨h.1.1,fun i mi => (mem_sdiff.mp (h.1.2 i mi)).1⟩

theorem Hold.colors (h : Hold V d w) : (ink w).card = w.dom.card :=
  card_image_of_injOn h.1.1

theorem Hold.bound (h : Hold V d w) : w.dom.card ≤ 3*d := by
  rw [h.2]
  unfold target
  split <;> omega

theorem Hold.low (h : Hold V d w) (ma : a ∈ high V d) : a ∉ ink w := by
  intro hit
  obtain ⟨i,mi,rfl⟩ := mem_image.mp hit
  exact (mem_sdiff.mp (h.1.2 i mi)).2 ma

theorem usable_size (size : large V) (light : Light d F) (h : Hold V d w) (i : Col n) :
    n ≤ (usable V F w i).card + d + w.dom.card := by
  have le := size i
  have old := light.cells i
  have a := card_le_card_sdiff_add_card (s := V i) (t := F i)
  have b := card_le_card_sdiff_add_card (s := V i \ F i) (t := ink w)
  rw [h.colors] at b
  unfold usable
  omega

theorem stays (light : Light d F) (h : Hold V d w) (near : n+1 ≤ J.card + 4*d) :
    high V d ⊆ J.biUnion (usable V F w) := by
  intro a ma
  by_contra out
  have sub : places V a ⊆ Jᶜ ∪ places F a := by
    intro i mi
    have fit := (mem_filter.mp mi).2
    by_cases inside : i ∈ J
    · have hit : a ∈ F i := by
        by_contra absent
        exact out (mem_biUnion.mpr ⟨i,inside,mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨fit,absent⟩,h.low ma⟩⟩)
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hit⟩))
    exact mem_union.mpr (.inl (mem_compl.mpr inside))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_compl,Fintype.card_fin] at le
  have plenty := (mem_filter.mp ma).2
  have cap := light.names a
  omega

theorem many_low (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d) (size : large V)
    (light : Light d F) (big : 3*d < gap V d)
    (near : n+1 ≤ J.card + d) :
    gap V d - (n+1-J.card) ≤ (J.biUnion (unused (low V d) F)).card := by
  let e := n+1-J.card
  have bound : J.card ≤ n+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have le : e ≤ d := by unfold e; omega
  have eq : n+1-e = J.card := by unfold e; omega
  have limit := complete_math wide positive big le
  rw [eq] at limit
  have lb (i) (_ : i ∈ J) : gap V d - d - 1 ≤ (unused (low V d) F i).card := by
    have cap := light.cells i
    have h := low_size size d i
    have loss := card_le_card_sdiff_add_card (s := low V d i) (t := F i)
    unfold unused
    omega
  have more := limit.trans_le ((uniform_sum J lb).trans (low_count V F d J))
  by_contra! small
  change (J.biUnion (unused (low V d) F)).card < gap V d - e at small
  exact not_lt_of_ge (Nat.mul_le_mul_left (5*d) (Nat.le_sub_one_of_lt small)) more

theorem hall_fill (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d) (size : large V)
    (light : Light d F) (h : Hold V d w)
    (J : Finset (Col n)) (inside : J ⊆ w.domᶜ) :
    J.card ≤ (J.biUnion (usable V F w)).card := by
  by_contra! small
  obtain ⟨i,mi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt small)
  have sub : usable V F w i ⊆ J.biUnion (usable V F w) :=
    fun _ hit => mem_biUnion.mpr ⟨i,mi,hit⟩
  have cap := card_le_card sub
  have avail := usable_size size light h i
  have limit := h.bound
  have near : n+1 ≤ J.card + 4*d := by omega
  have live := stays light h near
  have upper := card_le_card inside
  rw [card_compl,Fintype.card_fin] at upper
  have usedCount := h.2
  unfold target at usedCount
  split at usedCount
  · have much := card_le_card live
    unfold gap at usedCount
    omega
  next tooMany =>
    have full : n+1 ≤ J.card + d := by omega
    have lowCap := many_low wide positive size light (lt_of_not_ge tooMany) full
    have none : ink w = ∅ := card_eq_zero.mp (h.colors.trans usedCount)
    let Q := J.biUnion (unused (low V d) F)
    have apart : Disjoint (high V d) Q := by
      apply disjoint_left.mpr
      intro a ma mq
      obtain ⟨j,_,hit⟩ := mem_biUnion.mp mq
      exact (mem_sdiff.mp (mem_sdiff.mp hit).1).2 ma
    have lowSub : Q ⊆ J.biUnion (usable V F w) := by
      intro a ma
      obtain ⟨j,mj,hit⟩ := mem_biUnion.mp ma
      obtain ⟨fit,out⟩ := mem_sdiff.mp hit
      exact mem_biUnion.mpr ⟨j,mj,mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp fit).1,out⟩,by rw [none]; simp⟩⟩
    have bound := card_le_card (union_subset live lowSub)
    rw [card_union_of_disjoint apart] at bound
    unfold gap at lowCap
    change _ ≤ Q.card at lowCap
    omega

#print axioms stays
#print axioms many_low
#print axioms hall_fill


theorem fill (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d) (size : large V)
    (light : Light d F) (h : Hold V d w) (safe : ∀ i ∈ w.dom, w.val i ∉ F i) :
    ∃ z : Paint n, Valid V z ∧ z.dom = univ ∧ ∀ i ∈ z.dom, z.val i ∉ F i := by
  obtain ⟨f,inj,fit⟩ := sdr _ _ (hall_fill wide positive size light h)
  let g : Word n := fun i => if i ∈ w.dom then w.val i else f i
  have keep (i) (mi : i ∈ w.dom) : g i = w.val i := ite_eq_left mi
  have fresh (i) (mi : i ∉ w.dom) : g i ∈ usable V F w i := by
    have eq : g i = f i := ite_eq_right mi
    rw [eq]
    exact fit i (mem_compl.mpr mi)
  have diff (i j) (mi : i ∈ w.dom) (mj : j ∉ w.dom) : g i ≠ g j := by
    rw [keep i mi]
    intro eq
    exact (mem_sdiff.mp (fresh j mj)).2 (mem_image.mpr ⟨i,mi,eq⟩)
  refine ⟨⟨univ,g⟩,⟨?_,?_⟩,rfl,?_⟩
  · intro i _ j _ eq
    change g i = g j at eq
    by_cases mi : i ∈ w.dom
    · by_cases mj : j ∈ w.dom
      · rw [keep i mi,keep j mj] at eq
        exact h.1.1 mi mj eq
      exact (diff i j mi mj eq).elim
    by_cases mj : j ∈ w.dom
    · exact (diff j i mj mi eq.symm).elim
    apply inj (mem_compl.mpr mi) (mem_compl.mpr mj)
    simpa [g,mi,mj] using eq
  · intro i _
    change g i ∈ V i
    by_cases mi : i ∈ w.dom
    · rw [keep i mi]
      exact h.valid.2 i mi
    exact (mem_sdiff.mp (mem_sdiff.mp (fresh i mi)).1).1
  intro i _
  change g i ∉ F i
  by_cases mi : i ∈ w.dom
  · rw [keep i mi]
    exact safe i mi
  exact (mem_sdiff.mp (mem_sdiff.mp (fresh i mi)).1).2

#print axioms fill


variable {D : Lists n} {B N : Finset (Row n)} {p : Row n → Paint n}
    {b r : Row n}

def row (D : Lists n) (b : Row n) : Table n := fun i => D (b,i)

structure Family (D : Lists n) (B : Finset (Row n)) (p : Row n → Paint n) : Prop where
  valid : ∀ b ∈ B, Valid (row D b) (p b)
  apart : ∀ b ∈ B, ∀ r ∈ B, b ≠ r → ∀ i ∈ (p b).dom, i ∈ (p r).dom → (p b).val i ≠ (p r).val i

def ban (B : Finset (Row n)) (p : Row n → Paint n) : Table n :=
  fun i => B.biUnion (fun b => used (p b) i)

@[simp] theorem mem_used : a ∈ used w i ↔ i ∈ w.dom ∧ w.val i = a := by
  unfold used
  split <;> simp_all [eq_comm]

theorem used_one (w : Paint n) (i : Col n) : (used w i).card ≤ 1 := by
  unfold used
  split <;> simp

theorem one_name (ok : Valid V w) (a : ℕ) : (places (used w) a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i mi j mj
  obtain ⟨wi,eq⟩ := mem_used.mp (mem_filter.mp mi).2
  obtain ⟨wj,same⟩ := mem_used.mp (mem_filter.mp mj).2
  exact ok.1 wi wj (eq.trans same.symm)

theorem light (h : Family D B p) (small : B.card ≤ d) : Light d (ban B p) := by
  constructor
  · intro i
    have each := sum_le_sum (s := B) (fun b _ => used_one (p b) i)
    exact card_biUnion_le.trans (each.trans (by simpa using small))
  intro a
  have sub : places (ban B p) a ⊆ B.biUnion (fun b => places (used (p b)) a) := by
    intro i mi
    obtain ⟨b,mb,fit⟩ := mem_biUnion.mp (mem_filter.mp mi).2
    exact mem_biUnion.mpr ⟨b,mb,mem_filter.mpr ⟨mem_univ _,fit⟩⟩
  have each := sum_le_sum (s := B) (fun b mb => one_name (h.valid b mb) a)
  exact (card_le_card sub).trans (card_biUnion_le.trans (each.trans (by simpa using small)))

theorem sum_used (w : Paint n) : ∑ i, (used w i).card = w.dom.card := by
  have eq (i : Col n) : (used w i).card = if i ∈ w.dom then 1 else 0 := by
    unfold used
    split <;> simp
  simp_rw [eq]
  rw [← sum_filter]
  simp

theorem total_ban (small : B.card ≤ d) {t : ℕ}
    (size : ∀ b ∈ B, (p b).dom.card ≤ t) :
    ∑ i, (ban B p i).card ≤ t*d := by
  calc
    _ ≤ ∑ i, ∑ b ∈ B, (used (p b) i).card := sum_le_sum (fun _ _ => card_biUnion_le)
    _ = ∑ b ∈ B, (p b).dom.card := by rw [sum_comm]; simp_rw [sum_used]
    _ ≤ ∑ _b ∈ B, t := sum_le_sum size
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left t small

theorem Family.restrict (h : Family D N p) (inc : B ⊆ N) : Family D B p :=
  ⟨fun b mb => h.valid b (inc mb),fun b mb r mr => h.apart b (inc mb) r (inc mr)⟩

theorem Family.safe (h : Family D N p) (mb : b ∈ N) :
    ∀ i ∈ (p b).dom, (p b).val i ∉ ban (N.erase b) p i := by
  intro i mi hit
  obtain ⟨r,mr,fit⟩ := mem_biUnion.mp hit
  obtain ⟨diff,inside⟩ := mem_erase.mp mr
  obtain ⟨mj,eq⟩ := mem_used.mp fit
  exact h.apart r inside b mb diff i mj mi eq

def update (p : Row n → Paint n) (b : Row n) (w : Paint n) :=
  fun r => if r = b then w else p r

theorem Family.add (h : Family D B p) (fresh : b ∉ B) (ok : Valid (row D b) w)
    (clear : ∀ i ∈ w.dom, w.val i ∉ ban B p i) :
    Family D (insert b B) (update p b w) := by
  have same (r) (mr : r ∈ B) : update p b w r = p r := ite_eq_right
    (fun eq : r = b => fresh (eq ▸ mr))
  have self : update p b w b = w := ite_eq_left rfl
  have diff (r) (mr : r ∈ B) (i) (mi : i ∈ w.dom) (mj : i ∈ (p r).dom) :
      w.val i ≠ (p r).val i := by
    intro eq
    exact clear i mi (mem_biUnion.mpr ⟨r,mr,mem_used.mpr ⟨mj,eq.symm⟩⟩)
  constructor
  · intro r mr
    rcases mem_insert.mp mr with rfl|inside
    · rwa [self]
    rw [same r inside]
    exact h.valid r inside
  intro r mr s ms ne i
  rcases mem_insert.mp mr with rfl|inside <;> rcases mem_insert.mp ms with rfl|there
  · exact (ne rfl).elim
  · rw [self,same _ there]
    exact diff _ there i
  · rw [self,same _ inside]
    exact fun mi mj => Ne.symm (diff _ inside i mj mi)
  rw [same _ inside,same _ there]
  exact h.apart _ inside _ there ne i

#print axioms light
#print axioms total_ban
#print axioms Family.add


theorem complete (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : N.card ≤ d+1) (size : ∀ b ∈ N, large (row D b))
    (S : Finset (Row n)) (inside : S ⊆ N) (fam : Family D N p)
    (hold : ∀ b ∈ S, Hold (row D b) d (p b))
    (full : ∀ b ∈ N, b ∉ S → (p b).dom = univ) :
    ∃ q, Family D N q ∧ ∀ b ∈ N, (q b).dom = univ := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨b,mb⟩
    · exact ⟨p,fam,fun r mr => full r mr (notMem_empty _)⟩
    have m := inside mb
    have rest := fam.restrict (erase_subset b N)
    have cap : (N.erase b).card ≤ d := by rw [card_erase_of_mem m]; omega
    obtain ⟨w,ok,done,safe⟩ := fill wide positive (size b m) (light rest cap)
      (hold b mb) (fam.safe m)
    have next := rest.add (notMem_erase _ _) ok safe
    rw [insert_erase m] at next
    refine ih (S.erase b) (erase_ssubset mb) (Subset.trans (erase_subset b S) inside) next ?_ ?_
    · intro r mr
      obtain ⟨ne,there⟩ := mem_erase.mp mr
      simp only [update,ite_eq_right ne]
      exact hold r there
    intro r mr outside
    by_cases eq : r = b
    · subst r
      simpa [update] using done
    simp only [update,ite_eq_right eq]
    exact full r mr (fun ms => outside (mem_erase.mpr ⟨eq,ms⟩))

#print axioms complete

end Demand
end Profile
end U3DiffPrivate
end
