import LECC_U3_DIFF_FREQUENCY

/-!
# From normalized witnesses and a row-set estimate to one fixed family of marks
This proves the counting and recursive union in §§4–6 of the hand proof.
The existence of normalized witnesses and the determinant estimate are separate.
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Rectangle Frequency
open scoped Classical

namespace Profile
variable {n p m : ℕ} {L : Lists n} {P : Row n → Finset ℕ}
    {N B J U : Finset (Row n)} {E : Col n → Finset ℕ} {x : Word n} {a : ℕ}

def extra (L : Lists n) (P : Row n → Finset ℕ) (B : Finset (Row n)) (i : Col n) :=
  B.biUnion (fun b => L (b,i) \ P b)

def total (L : Lists n) (P : Row n → Finset ℕ) (B : Finset (Row n)) :=
  ∑ i, (extra L P B i).card

def absent (L : Lists n) (B : Finset (Row n)) (a : ℕ) (i : Col n) : Prop :=
  ∀ b ∈ B, a ∉ L (b,i)

def lost (L : Lists n) (B : Finset (Row n)) (a : ℕ) :=
  (univ.filter (absent L B a)).card

def common (P : Row n → Finset ℕ) (B : Finset (Row n)) (a : ℕ) : Prop :=
  ∀ b ∈ B, a ∈ P b

def choices (L : Lists n) (P : Row n → Finset ℕ) (B : Finset (Row n)) (a : ℕ) (i : Col n) :=
  B.biUnion (fun b => L (b,i) \ (P b).erase a)

def cost (L : Lists n) (P : Row n → Finset ℕ) (B : Finset (Row n)) (a : ℕ) (x : Word n) :=
  ∑ i, ((choices L P B a i).erase (x i)).card

def missed (L : Lists n) (P : Row n → Finset ℕ) (B : Finset (Row n)) (a : ℕ) (x : Word n) :=
  univ.filter (fun i => x i ∉ choices L P B a i)

/-- The hand proof derives this implication from the near-full row theorem
and the fixed sets P chosen before the query is known. -/
def Witnesses (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) :=
  ∀ x, ¬ Accept L x N →
    ∃ B ⊆ N, B.Nonempty ∧ ∃ a, common P B a ∧ cost L P B a x < B.card

theorem choices_eq (i : Col n) :
    choices L P B a i =
      if absent L B a i then extra L P B i else insert a (extra L P B i) := by
  ext z
  by_cases eq : z = a
  · subst z
    by_cases bad : absent L B a i
    · rw [ite_eq_left bad]
      simp [choices,extra]
      constructor
      · rintro ⟨b,mb,hit⟩
        exact (bad b mb hit).elim
      rintro ⟨b,mb,hit,_⟩
      exact ⟨b,mb,hit⟩
    rw [ite_eq_right bad]
    unfold absent at bad
    push Not at bad
    obtain ⟨b,mb,hit⟩ := bad
    exact iff_of_true (mem_biUnion.mpr ⟨b,mb,mem_sdiff.mpr ⟨hit,notMem_erase _ _⟩⟩)
      (mem_insert_self _ _)
  split <;> simp [choices,extra,eq]

theorem excluded (h : common P B a) (i : Col n) : a ∉ extra L P B i := by
  intro hit
  obtain ⟨b,mb,diff⟩ := mem_biUnion.mp hit
  exact (mem_sdiff.mp diff).2 (h b mb)

theorem charge (h : common P B a) (x : Word n) (i : Col n) :
    ((choices L P B a i).erase (x i)).card + (if absent L B a i then 1 else 0) =
      (extra L P B i).card + (if x i ∉ choices L P B a i then 1 else 0) := by
  have eq : (choices L P B a i).card + (if absent L B a i then 1 else 0) =
      (extra L P B i).card + 1 := by
    rw [choices_eq]
    split
    · rfl
    rw [card_insert_of_notMem (excluded h i)]
  by_cases hit : x i ∈ choices L P B a i
  · have pos := card_pos.mpr ⟨_,hit⟩
    rw [card_erase_of_mem hit,ite_eq_right (not_not.mpr hit)]
    omega
  rw [erase_eq_of_notMem hit,ite_eq_left hit]
  exact eq

theorem identity (h : common P B a) (x : Word n) :
    cost L P B a x + lost L B a = total L P B + (missed L P B a x).card := by
  unfold cost lost total missed
  simp_rw [card_eq_sum_ones (s := univ.filter _),sum_filter,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => charge h x i)

theorem cost_mono (sub : J ⊆ B) (L : Lists n) (P : Row n → Finset ℕ) (a : ℕ) (x : Word n) :
    cost L P J a x ≤ cost L P B a x := by
  apply sum_le_sum
  intro i _
  apply card_le_card
  apply erase_subset_erase
  intro z mz
  obtain ⟨b,mb,fit⟩ := mem_biUnion.mp mz
  exact mem_biUnion.mpr ⟨b,sub mb,fit⟩

#print axioms identity
#print axioms cost_mono


/-- No subset can witness failure, even when its query hits every list. -/
def Inactive (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) :=
  ∀ B ⊆ N, B.Nonempty → ∀ a, common P B a → B.card + lost L B a ≤ total L P B

/-- All tests concern only the tables and finite sets of rows. In particular
there is no quantification over pre-existing partial or complete colorings. -/
structure Bound (L : Lists n) (P : Row n → Finset ℕ) (N U : Finset (Row n))
    (p : ℕ) (E : Col n → Finset ℕ) : Prop where
  sub : U ⊆ N
  width : ∀ i, (E i).card + p ≤ U.card
  extra : ∀ b ∈ U, ∀ i, L (b,i) \ P b ⊆ E i
  upper : ∀ B ⊆ N, B.Nonempty → ∀ a, common P B a →
    B.card + lost L B a ≤ total L P B + p + 1
  tight : ∀ B ⊆ N, B.Nonempty → ∀ a, common P B a →
    B.card + lost L B a = total L P B + p + 1 →
    ∀ i, ¬ absent L B a i → a ∈ E i

/-- Finite condition from the determinant estimate on every remaining row set. -/
def Plan (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) :=
  ∀ B ⊆ N, Inactive L P B ∨
    ∃ U p E, U.Nonempty ∧ Bound L P B U p E

theorem Inactive.empty (blank : Inactive L P N) :
    Bound L P N ∅ 0 (fun _ => ∅) ∧ Inactive L P (N \ ∅) := by
  refine ⟨⟨empty_subset _,by simp,by simp,?_,?_⟩,by simpa using blank⟩
  · intro B sub ne a com
    have := blank B sub ne a com
    omega
  intro B sub ne a com eq
  have := blank B sub ne a com
  omega

theorem Bound.merge {V : Finset (Row n)} {F : Col n → Finset ℕ}
    (h : Bound L P N U p E) (g : Bound L P (N \ U) V m F) :
    Bound L P N (U ∪ V) p (fun i => E i ∪ F i) := by
  have disj : Disjoint U V := disjoint_left.mpr (fun _ mu mv =>
    (mem_sdiff.mp (g.sub mv)).2 mu)
  refine ⟨union_subset h.sub (Subset.trans g.sub sdiff_subset),?_,?_,h.upper,?_⟩
  · intro i
    rw [card_union_of_disjoint disj]
    have l := h.width i
    have r := g.width i
    have le := card_union_le (E i) (F i)
    omega
  · intro b mb i z mz
    rcases mem_union.mp mb with left|right
    · exact mem_union.mpr (.inl (h.extra b left i mz))
    exact mem_union.mpr (.inr (g.extra b right i mz))
  intro B sub ne a com eq i hit
  exact mem_union.mpr (.inl (h.tight B sub ne a com eq i hit))

theorem Plan.pack (plan : Plan L P N) :
    ∃ U p E, Bound L P N U p E ∧ Inactive L P (N \ U) := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    rcases plan N Subset.rfl with none|⟨U,p,E,ne,h⟩
    · exact ⟨_,_,_,none.empty⟩
    have lt : N \ U ⊂ N := by
      obtain ⟨b,mb⟩ := ne
      exact ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (h.sub mb))).2 mb⟩
    obtain ⟨V,m,F,g,done⟩ := ih _ lt (fun B sub => plan B (Subset.trans sub sdiff_subset))
    refine ⟨_,_,_,h.merge g,?_⟩
    have eq : N \ (U ∪ V) = (N \ U) \ V := by ext; simp; tauto
    rwa [eq]

#print axioms Bound.merge
#print axioms Plan.pack


theorem Inactive.safe (blank : Inactive L P N) (sub : B ⊆ N) (ne : B.Nonempty)
    (com : common P B a) (x : Word n) : B.card ≤ cost L P B a x := by
  have eq := identity com (L := L) x
  have le := blank B sub ne a com
  omega

theorem Bound.only (h : Bound L P N U p E) (sub : J ⊆ U)
    {i : Col n} (live : x i ∉ E i) (fit : x i ∈ choices L P J a i) :
    x i = a ∧ ¬ absent L J a i := by
  have out : x i ∉ Profile.extra L P J i := by
    intro hit
    obtain ⟨b,mb,diff⟩ := mem_biUnion.mp hit
    exact live (h.extra b (sub mb) i diff)
  rw [choices_eq] at fit
  split at fit
  · exact (out fit).elim
  next seen => exact ⟨(mem_insert.mp fit).resolve_right out,seen⟩

theorem Bound.partial (h : Bound L P N U p E) (sub : J ⊆ U) (ne : J.Nonempty)
    (com : common P J a) (x : Word n) :
    (names E x).card + J.card ≤ cost L P J a x + p + 1 := by
  let D := missed L P J a x
  have eq : cost L P J a x + lost L J a = total L P J + D.card := identity com x
  have subN := Subset.trans sub h.sub
  have le := h.upper J subN ne a com
  have cap : (D.image x).card ≤ D.card := card_image_le
  by_cases full : J.card + lost L J a = total L P J + p + 1
  · have covered : names E x ⊆ D.image x := by
      intro z mz
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
      have live := (mem_filter.mp mi).2
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro fit
      obtain ⟨same,seen⟩ := h.only sub live fit
      exact live (same.symm ▸ h.tight J subN ne a com full i seen)
    have := card_le_card covered
    omega
  have covered : names E x ⊆ insert a (D.image x) := by
    intro z mz
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
    by_cases fit : x i ∈ choices L P J a i
    · exact mem_insert.mpr (.inl (h.only sub (mem_filter.mp mi).2 fit).1)
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fit⟩,rfl⟩)
  have := (card_le_card covered).trans (card_insert_le a _)
  omega

theorem Bound.bad (h : Bound L P N U p E) (blank : Inactive L P (N \ U))
    (sub : B ⊆ N) (ne : B.Nonempty) (com : common P B a)
    (small : cost L P B a x < B.card) :
    (names E x).card + (U.card - p) ≤ N.card := by
  have hit : (B ∩ U).Nonempty := by
    by_contra missing
    have out : B ⊆ N \ U := fun b mb => mem_sdiff.mpr ⟨sub mb,fun inside =>
      missing ⟨b,mem_inter.mpr ⟨mb,inside⟩⟩⟩
    exact not_lt_of_ge (blank.safe out ne com x) small
  have le := h.partial (J := B ∩ U) inter_subset_right hit
    (fun b mb => com b (mem_inter.mp mb).1) x
  have lower := cost_mono (J := B ∩ U) inter_subset_left L P a x
  have card := card_union_add_card_inter B U
  have union := card_le_card (union_subset sub h.sub)
  have width := h.width 0
  omega

/-- A local estimate with an additive row budget. -/
structure Local (L : Lists n) (N : Finset (Row n)) (E : Col n → Finset ℕ) (m : ℕ) : Prop where
  width : ∀ i, (E i).card ≤ m
  size : m ≤ N.card
  works : ∀ x, N.card < (names E x).card + m → Accept L x N

theorem combine (plan : Plan L P N) (cert : Witnesses L P N) :
    ∃ E m, Local L N E m := by
  obtain ⟨U,p,E,h,blank⟩ := plan.pack
  refine ⟨E,U.card - p,?_,(Nat.sub_le _ _).trans (card_le_card h.sub),?_⟩
  · intro i
    have := h.width i
    omega
  intro x big
  by_contra bad
  obtain ⟨B,sub,ne,a,com,small⟩ := cert x bad
  exact not_lt_of_ge (h.bad blank sub ne com small) big

#print axioms Bound.partial
#print axioms Bound.bad
#print axioms combine


/-- Encode the maximum of the integer row deficits without truncated
subtraction. Equivalently all of them are at most p. -/
def Upper (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) (p : ℕ) :=
  ∀ B ⊆ N, B.Nonempty →
    B.card ≤ total L P B + p ∧
    ∀ a, common P B a → B.card + lost L B a ≤ total L P B + p + 1

def Tight (L : Lists n) (P : Row n → Finset ℕ) (p : ℕ) (B : Finset (Row n)) :=
  B.Nonempty ∧ (B.card = total L P B + p ∨
    ∃ a, common P B a ∧ B.card + lost L B a = total L P B + p + 1)

def active (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) (p : ℕ) :=
  (N.powerset.filter (Tight L P p)).biUnion id

def roots (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) (p : ℕ) (i : Col n) :=
  (N.biUnion P).filter (fun a => ∃ B ⊆ N, B.Nonempty ∧ common P B a ∧
    B.card + lost L B a = total L P B + p + 1 ∧ ¬ absent L B a i)

/-- The numerical inequality furnished by the determinant argument.
The form counts possible roots even when some are already extra tags. -/
def Estimate (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) :=
  ∀ B ⊆ N, ∀ p, Upper L P B p → (active L P B p).Nonempty → ∀ i,
    (extra L P (active L P B p) i).card + (roots L P B p i).card + p ≤
       (active L P B p).card

theorem active_sub : active L P N p ⊆ N := by
  intro b mb
  obtain ⟨B,mem,hit⟩ := mem_biUnion.mp mb
  exact mem_powerset.mp (mem_filter.mp mem).1 hit

theorem in_active (sub : B ⊆ N) (tight : Tight L P p B) : B ⊆ active L P N p := by
  intro b mb
  exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨mem_powerset.mpr sub,tight⟩,mb⟩

theorem upper_exists (L : Lists n) (P : Row n → Finset ℕ) (N : Finset (Row n)) :
    ∃ p, Upper L P N p := by
  refine ⟨N.card + (n+1),?_⟩
  intro B sub _
  have le := card_le_card sub
  refine ⟨by omega,?_⟩
  intro a _
  have cap : lost L B a ≤ n+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

theorem tight_or_inactive (upper : Upper L P N p)
    (minimal : ∀ q < p, ¬ Upper L P N q) :
    Inactive L P N ∨ (active L P N p).Nonempty := by
  by_cases existsHit : (active L P N p).Nonempty
  · exact .inr existsHit
  have strict (B : Finset (Row n)) (sub : B ⊆ N) (ne : B.Nonempty) :
      B.card < total L P B + p ∧
      ∀ a, common P B a → B.card + lost L B a < total L P B + p + 1 := by
    have fail : ¬ Tight L P p B := fun h =>
      existsHit (ne.mono (in_active sub h))
    obtain ⟨cap,more⟩ := upper B sub ne
    refine ⟨lt_of_le_of_ne cap (fun eq => fail ⟨ne,.inl eq⟩),?_⟩
    intro a com
    exact lt_of_le_of_ne (more a com) (fun eq => fail ⟨ne,.inr ⟨a,com,eq⟩⟩)
  rcases p with _|q
  · left
    intro B sub ne a com
    have le := (strict B sub ne).2 a com
    omega
  exfalso
  apply minimal q (Nat.lt_succ_self q)
  intro B sub ne
  obtain ⟨cap,more⟩ := strict B sub ne
  refine ⟨by omega,?_⟩
  intro a com
  have := more a com
  omega

theorem Estimate.plan (est : Estimate L P N) : Plan L P N := by
  intro B sub
  let well := upper_exists L P B
  let q := Nat.find well
  have upper : Upper L P B q := Nat.find_spec well
  rcases tight_or_inactive upper (fun _ lt => Nat.find_min well lt) with done|ne
  · exact .inl done
  let S := active L P B q
  let F := fun i => extra L P S i ∪ roots L P B q i
  refine .inr ⟨S,q,F,ne,active_sub,?_,?_,?_,?_⟩
  · intro i
    exact (Nat.add_le_add_right (card_union_le _ _) _).trans (est B sub q upper ne i)
  · intro b mb i z mz
    exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨b,mb,mz⟩))
  · intro J inc live
    exact (upper J inc live).2
  intro J inc live a com eq i present
  obtain ⟨b,mb⟩ := live
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,inc mb,com b mb⟩,
    J,inc,⟨b,mb⟩,com,eq,present⟩))

theorem Estimate.localRule (est : Estimate L P N) (cert : Witnesses L P N) :
    ∃ E m, Local L N E m := combine est.plan cert

#print axioms tight_or_inactive
#print axioms Estimate.plan
#print axioms Estimate.localRule


variable {F : Col n → Finset ℕ}

/-- The only interaction of the row sets is in their common columns. -/
def Apart (L : Lists n) (B J : Finset (Row n)) :=
  ∀ b ∈ B, ∀ r ∈ J, ∀ i, Disjoint (L (b,i)) (L (r,i))

theorem union_rows (disj : Disjoint B J) (apart : Apart L B J)
    (l : Accept L x B) (r : Accept L x J) :
    Accept L x (B ∪ J) := by
  obtain ⟨f,hf⟩ := l
  obtain ⟨g,hg⟩ := r
  let w : Cell n → ℕ := fun e => if e.1 ∈ B then f e else g e
  have onl (b) (mb : b ∈ B) (i) : w (b,i) = f (b,i) := ite_eq_left mb
  have onr (b) (mb : b ∈ J) (i) : w (b,i) = g (b,i) :=
    ite_eq_right (fun mem => disjoint_left.mp disj mem mb)
  have diff (i) (b) (mb : b ∈ B) (r) (mr : r ∈ J) : w (b,i) ≠ w (r,i) := by
    rw [onl b mb,onr r mr]
    intro eq
    have inl := (mem_erase.mp (hf.listed b mb i)).2
    have inr := (mem_erase.mp (hg.listed r mr i)).2
    rw [eq] at inl
    exact disjoint_left.mp (apart b mb r mr i) inl inr
  refine ⟨w,?_,?_,?_⟩
  · intro b mb i
    rcases mem_union.mp mb with left|right
    · rw [onl b left]
      exact hf.listed b left i
    rw [onr b right]
    exact hg.listed b right i
  · intro b mb i j eq
    change w (b,i) = w (b,j) at eq
    rcases mem_union.mp mb with left|right
    · rw [onl b left,onl b left] at eq
      exact hf.row b left eq
    rw [onr b right,onr b right] at eq
    exact hg.row b right eq
  intro i b mb r mr eq
  change w (b,i) = w (r,i) at eq
  rcases mem_union.mp mb with h|h <;> rcases mem_union.mp mr with k|k
  · rw [onl b h,onl r k] at eq
    exact hf.col i h k eq
  · exact (diff i b h r k eq).elim
  · exact (diff i r k b h eq.symm).elim
  rw [onr b h,onr r k] at eq
  exact hg.col i h k eq

theorem fewer (sub : ∀ i, E i ⊆ F i) (x : Word n) :
    (names F x).card ≤ (names E x).card := by
  apply card_le_card
  intro z mz
  obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun hit =>
    (mem_filter.mp mi).2 (sub i hit)⟩,rfl⟩

theorem Local.join (l : Local L B E m) (r : Local L J F p)
    (disj : Disjoint B J) (apart : Apart L B J) :
    Local L (B ∪ J) (fun i => E i ∪ F i) (m+p) := by
  have size := card_union_of_disjoint disj
  have lc := l.size
  have rc := r.size
  refine ⟨fun i => (card_union_le _ _).trans (Nat.add_le_add (l.width i) (r.width i)),
    by omega,?_⟩
  intro x big
  have smallL := fewer (E := E) (F := fun i => E i ∪ F i) (fun _ => subset_union_left) x
  have smallR := fewer (E := F) (F := fun i => E i ∪ F i) (fun _ => subset_union_right) x
  exact union_rows disj apart (l.works x (by omega)) (r.works x (by omega))

theorem Local.seed (h : Local L univ E m) : Seed L univ E m := by
  intro x big
  apply h.works
  rw [card_univ,Fintype.card_fin]
  omega

theorem Local.uniform (h : Local L univ E m) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (names F y).card → Extends L y := by
  have le := h.size
  rw [card_univ,Fintype.card_fin] at le
  exact h.seed.uniform le h.width

#print axioms union_rows
#print axioms Local.join
#print axioms Local.seed
#print axioms Local.uniform


/-- Any binary assembly of disjoint column-separated sets of rows.
The two hypotheses on a leaf are precisely the remaining hand arguments. -/
inductive Blocks (L : Lists n) : Finset (Row n) → Prop
  | leaf {P : Row n → Finset ℕ} {B : Finset (Row n)}
      (est : Estimate L P B) (cert : Witnesses L P B) : Blocks L B
  | merge {B J : Finset (Row n)} (left : Blocks L B) (right : Blocks L J)
      (disj : Disjoint B J) (apart : Apart L B J) : Blocks L (B ∪ J)

theorem Blocks.localRule (h : Blocks L N) : ∃ E m, Local L N E m := by
  induction h with
  | leaf est cert => exact est.localRule cert
  | merge _ _ disj apart hl hr =>
    obtain ⟨E,m,l⟩ := hl
    obtain ⟨F,p,r⟩ := hr
    exact ⟨_,_,l.join r disj apart⟩

theorem Blocks.uniform (h : Blocks L univ) :
    ∃ (r : ℕ) (F : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (F i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (names F y).card → Extends L y := by
  obtain ⟨E,m,rule⟩ := h.localRule
  exact rule.uniform

variable {G V : Type} [Fintype G] {g : G → Sym2 V} {s : G → ℕ}

theorem Blocks.embedded (blocks : Blocks L univ) (hn : 1 ≤ n)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card G))
    (A : G → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e := by
  obtain ⟨E,m,rule⟩ := blocks.localRule
  have le := rule.size
  rw [card_univ,Fintype.card_fin] at le
  exact rule.seed.embedded le rule.width hn H ord bd nl smaller A sz inc

#print axioms Blocks.localRule
#print axioms Blocks.uniform
#print axioms Blocks.embedded

end Profile
end U3DiffPrivate
end
