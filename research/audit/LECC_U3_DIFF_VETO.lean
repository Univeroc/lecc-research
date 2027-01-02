import LECC_U3_DIFF_MULTIPLICITY
import LECC_U3_DIFF_MIXED

/-!
Scheduling the missing column labels. None on the left means the first rank;
none on the right is a dummy column collecting the repeated vetoes.
-/

noncomputable section
namespace U3DiffPrivate.RowCore
open Finset
open scoped Classical
variable {n : ℕ} {P : Finset ℕ} {x : Word n} {z : Col n}

def active (P : Finset ℕ) (x : Word n) : Finset (Col n) :=
  univ.filter (fun i => x i ∈ P)

def repeats (P : Finset ℕ) (x : Word n) : ℕ := (active P x).card - P.card

@[simp] theorem mem_active {i : Col n} : i ∈ active P x ↔ x i ∈ P := by simp [active]

abbrev Tag (P : Finset ℕ) := Option ↥P
abbrev Slot (n : ℕ) := Option (Col n)

structure Phase (P : Finset ℕ) (x : Word n) (z : Col n) : Prop where
  occurs : ∀ p ∈ P, ∃ i, x i = p
  small : P.card ≤ n
  nonempty : P.Nonempty
  last : x z ∈ P → ∀ i, x i ∈ P

def omitAt (x : Word n) (z : Col n) : Tag P → Finset (Col n)
  | none => {z}
  | some p => univ.filter (fun i => x i = p.val)

def freq (x : Word n) (z : Col n) (t : Tag P) : Slot n → ℕ
  | none => (omitAt x z t).card - 1
  | some i => if i ∈ omitAt x z t then 0 else 1

theorem dummy_sum (h : Phase P x z) :
    ∑ t : Tag P, freq x z t none = repeats P x := by
  have ge (p : ℕ) (m : p ∈ P) :
      1 ≤ (univ.filter (fun i => x i = p)).card := by
    obtain ⟨i,hi⟩ := h.occurs p m
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [Fintype.sum_option]
  change  ({z} : Finset (Col n)).card - 1 +
     (∑ p : P, ((univ.filter (fun i => x i = p.val)).card - 1)) = _
  rw [card_singleton,Nat.sub_self,zero_add]
  have s : (∑ p : P, ((univ.filter (fun i => x i = p.val)).card - 1)) =
      ∑ p ∈ P, ((univ.filter (fun i => x i = p)).card - 1) :=
    sum_attach P (fun p => (univ.filter (fun i => x i = p)).card - 1)
  rw [s,sum_tsub_distrib _ ge,sum_card_fiberwise_eq_card_filter]
  simp [repeats,active]

theorem real_sum (P : Finset ℕ) (x : Word n) (z i : Col n) :
    ∑ t : Tag P, freq x z t (some i) =
      (if i = z then 0 else 1) + (P.card - if x i ∈ P then 1 else 0) := by
  rw [Fintype.sum_option]
  have s : (∑ p : P, freq x z (some p : Tag P) (some i)) =
      ∑ p ∈ P, if x i = p then 0 else 1 := by
    simp only [freq,omitAt,mem_filter,mem_univ,true_and]
    exact
      sum_attach P (fun p => if x i = p then (0 : ℕ) else 1)
  rw [s]
  have repl : (∑ p ∈ P, if x i = p then 0 else (1 : ℕ)) =
      (P.erase (x i)).card := by
    have eq : P.erase (x i) = P.filter (fun p => x i ≠ p) := by
      ext p
      simp [ne_comm,and_comm]
    rw [eq,card_eq_sum_ones,sum_filter]
    simp only [ite_not]
  rw [repl,card_erase_eq_ite]
  simp [freq,omitAt]
  split <;> omega

theorem Phase.le (h : Phase P x z) : P.card ≤ (active P x).card := by
  have s : P ⊆ (active P x).image x := by
    intro p hp
    obtain ⟨i,rfl⟩ := h.occurs p hp
    exact mem_image.mpr ⟨i,mem_active.mpr hp,rfl⟩
  exact (card_le_card s).trans card_image_le

theorem Phase.reps (h : Phase P x z) : repeats P x ≤ n := by
  have pos := card_pos.mpr h.nonempty
  have le : (active P x).card ≤ n+1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold repeats
  omega

theorem Phase.realBound (h : Phase P x z) (i : Col n) :
    ∑ t : Tag P, freq x z t (some i) ≤ n := by
  rw [real_sum]
  have sn := h.small
  have pos := card_pos.mpr h.nonempty
  by_cases mi : x i ∈ P
  · rw [ite_eq_left mi]
    split <;> omega
  rw [ite_eq_right mi]
  by_cases iz : i = z
  · rw [ite_eq_left iz]; omega
  rw [ite_eq_right iz]
  have mz : x z ∉ P := fun m => mi (h.last m i)
  have sub : active P x ⊆ (univ.erase i).erase z := by
    intro t mt
    have v := mem_active.mp mt
    exact mem_erase.mpr ⟨fun eq => mz (eq ▸ v),
      mem_erase.mpr ⟨fun eq => mi (eq ▸ v),mem_univ _⟩⟩
  have a := h.le.trans (card_le_card sub)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm iz,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at a
  omega

theorem Phase.fit (h : Phase P x z) :
    Matrix.Fits (freq x z : Tag P → Slot n → ℕ) n := by
  constructor
  · intro t
    have non : (omitAt x z t).Nonempty := by
      cases t with
      | none => exact ⟨z,mem_singleton_self _⟩
      | some p =>
        obtain ⟨i,hi⟩ := h.occurs p p.property
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [Fintype.sum_option]
    change (omitAt x z t).card - 1 +
        (∑ i, if i ∈ omitAt x z t then 0 else 1) = _
    have count : (∑ i, if i ∈ omitAt x z t then 0 else (1 : ℕ)) =
        (omitAt x z t)ᶜ.card := by
      have eq : (omitAt x z t)ᶜ = univ.filter (fun i => i ∉ omitAt x z t) := by
        ext i
        simp
      rw [eq,card_eq_sum_ones,sum_filter]
      simp only [ite_not]
    rw [count,card_compl,Fintype.card_fin]
    have one := card_pos.mpr non
    have bound := card_le_univ (omitAt x z t)
    rw [Fintype.card_fin] at bound
    omega
  · intro s
    cases s with
    | none => rw [dummy_sum h]; exact h.reps
    | some i => exact h.realBound i


theorem omit_unique {i : Col n} (iz : i ≠ z) {t u : Tag P}
    (ht : i ∈ omitAt x z t) (hu : i ∈ omitAt x z u) : t = u := by
  cases t with
  | none => exact (iz (mem_singleton.mp ht)).elim
  | some t =>
    cases u with
    | none => exact (iz (mem_singleton.mp hu)).elim
    | some u =>
      exact congrArg some (Subtype.ext ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2))

theorem Phase.special (h : Phase P x z) (mz : x z ∈ P)
    (j v : Col n) (jz : j ≠ z) (vz : v ≠ z) (vj : v ≠ j)
    (t₀ : Tag P) (pt : 0 < freq x z t₀ none) (mv : v ∈ omitAt x z t₀) :
    ∃ f, Matrix.First (freq x z : Tag P → Slot n → ℕ) n f ∧
      (∃ t, f t = none) ∧ (∀ t, f t ≠ some z) ∧ f none = some j := by
  have nt : t₀ ≠ none := by rintro rfl; simp [freq,omitAt] at pt
  let D := univ.erase t₀
  let J (t : D) := if t.val = none then ({j} : Finset (Col n))
    else ((univ.erase z).erase j) \ omitAt x z t.val
  have subJ (t : D) (a : Col n) (m : a ∈ J t) : a ≠ z ∧ a ∉ omitAt x z t.val := by
    unfold J at m
    split at m
    next eq =>
      rw [mem_singleton.mp m,eq]
      exact ⟨jz,fun l => jz (mem_singleton.mp l)⟩
    exact ⟨(mem_erase.mp (mem_erase.mp (mem_sdiff.mp m).1).2).1,(mem_sdiff.mp m).2⟩
  let q : D := ⟨none,mem_erase.mpr ⟨nt.symm,mem_univ _⟩⟩
  have single (t : D) : (J t).Nonempty := by
    unfold J
    split
    · exact ⟨j,mem_singleton_self _⟩
    exact ⟨v,mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨vj,mem_erase.mpr ⟨vz,mem_univ _⟩⟩,fun m =>
        (mem_erase.mp t.property).1 (omit_unique vz m mv)⟩⟩
  have cardD : Fintype.card D = P.card := by
    rw [Fintype.card_coe,show D = univ.erase t₀ from rfl,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_option,Fintype.card_coe]
    omega
  have hall (S : Finset D) : S.card ≤ (S.biUnion J).card := by
    have one (T : Finset D) (small : T.card ≤ 1) : T.card ≤ (T.biUnion J).card := by
      rcases T.eq_empty_or_nonempty with rfl|⟨t,mt⟩
      · simp
      obtain ⟨w,mw⟩ := single t
      exact small.trans (card_pos.mpr ⟨w,mem_biUnion.mpr ⟨t,mt,mw⟩⟩)
    let T := S.erase q
    have sub : T ⊆ S := erase_subset _ _
    have nj (t : D) (mt : t ∈ T) : t.val ≠ none := by
      intro eq
      exact (mem_erase.mp mt).1 (Subtype.ext eq)
    have ub : j ∉ T.biUnion J := by
      intro m
      obtain ⟨t,mt,mm⟩ := mem_biUnion.mp m
      rw [show J t = ((univ.erase z).erase j) \ omitAt x z t.val from ite_eq_right (nj t mt)] at mm
      exact (notMem_erase _ _) (mem_sdiff.mp mm).1
    have plain : T.card ≤ (T.biUnion J).card := by
      rcases le_or_gt T.card 1 with sm|two
      · exact one _ sm
      obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp two
      have all : (univ.erase z).erase j ⊆ T.biUnion J := by
        intro i mi
        by_cases m : i ∈ omitAt x z a.val
        · refine mem_biUnion.mpr ⟨b,mb,?_⟩
          unfold J
          rw [ite_eq_right (nj b mb)]
          exact mem_sdiff.mpr ⟨mi,fun other => ab (Subtype.ext
            (omit_unique (mem_erase.mp (mem_erase.mp mi).2).1 m other))⟩
        refine mem_biUnion.mpr ⟨a,ma,?_⟩
        unfold J
        rw [ite_eq_right (nj a ma)]
        exact mem_sdiff.mpr ⟨mi,m⟩
      have tbound : T ⊆ univ.erase q := by
        intro t mt
        exact mem_erase.mpr ⟨(mem_erase.mp mt).1,mem_univ _⟩
      have bound := card_le_card tbound
      rw [card_erase_of_mem (mem_univ _),card_univ,cardD] at bound
      apply le_trans _ (card_le_card all)
      rw [card_erase_of_mem (mem_erase.mpr ⟨jz,mem_univ _⟩),card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin]
      have := h.small
      omega
    by_cases hit : q ∈ S
    · have part : insert j (T.biUnion J) ⊆ S.biUnion J := by
        intro i mi
        rcases mem_insert.mp mi with rfl|m
        · exact mem_biUnion.mpr ⟨q,hit,by simp [J,q]⟩
        obtain ⟨t,mt,mj⟩ := mem_biUnion.mp m
        exact mem_biUnion.mpr ⟨t,sub mt,mj⟩
      have bound := card_le_card part
      rw [card_insert_of_notMem ub] at bound
      have eq : T.card = S.card - 1 := card_erase_of_mem hit
      omega
    have eq : T = S := erase_eq_of_notMem hit
    exact eq ▸ plain
  obtain ⟨g,ig,mg⟩ := (all_card_le_biUnion_card_iff_existsInjective' J).mp hall
  let f : Tag P → Slot n := fun t => if mt : t ∈ D then some (g ⟨t,mt⟩) else none
  have ft : f t₀ = none := by simp [f,D]
  have gg (d : D) : f d.val = some (g d) := by simp [f,d.property]
  have miss (t : Tag P) : f t ≠ some z := by
    by_cases m : t ∈ D
    · rw [gg ⟨t,m⟩]
      exact fun eq => (subJ _ _ (mg ⟨t,m⟩)).1 (Option.some.inj eq)
    simp [f,m]
  have gj : g q = j := by
    have m := mg q
    simpa [J,q] using m
  refine ⟨f,⟨?_,?_,?_⟩,⟨t₀,ft⟩,miss,(gg q).trans (congrArg some gj)⟩
  · intro a b eq
    by_cases ma : a ∈ D <;> by_cases mb : b ∈ D
    · rw [gg ⟨a,ma⟩,gg ⟨b,mb⟩] at eq
      exact congrArg Subtype.val (ig (Option.some.inj eq))
    · simp [f,ma,mb] at eq
    · simp [f,ma,mb] at eq
    · simp [D] at ma mb
      exact ma.trans mb.symm
  · intro t
    by_cases mt : t ∈ D
    · rw [gg ⟨t,mt⟩,freq,ite_eq_right (subJ _ _ (mg ⟨t,mt⟩)).2]
      exact Nat.zero_lt_one
    simp [D] at mt
    subst t
    rw [ft]; exact pt
  · intro b hit
    cases b with
    | none => exact ⟨_,ft⟩
    | some i =>
      rw [real_sum,ite_eq_left (h.last mz i)] at hit
      have s := h.small
      have posP := card_pos.mpr h.nonempty
      have iz : i ≠ z := by intro eq; rw [ite_eq_left eq] at hit; omega
      rw [ite_eq_right iz] at hit
      have eq : univ.image g = univ.erase z := by
        apply eq_of_subset_of_card_le
        · intro a ma
          obtain ⟨d,_,rfl⟩ := mem_image.mp ma
          exact mem_erase.mpr ⟨(subJ _ _ (mg d)).1,mem_univ _⟩
        rw [card_image_of_injective _ ig,card_univ,cardD,card_erase_of_mem (mem_univ _),
          card_univ,Fintype.card_fin]
        omega
      have inside : i ∈ univ.image g := by rw [eq]; exact mem_erase.mpr ⟨iz,mem_univ _⟩
      obtain ⟨d,_,rfl⟩ := mem_image.mp inside
      exact ⟨d.val,gg d⟩

def SlotBoard (P : Finset ℕ) (x : Word n) (z : Col n)
    (F : Row n → Tag P → Slot n) := Matrix.Board (freq x z) F

def hasDummy (F : Row n → Tag P → Slot n) (b : Row n) := ∃ t, F b t = none

#print axioms Phase.fit
#print axioms Phase.special

end U3DiffPrivate.RowCore
end
