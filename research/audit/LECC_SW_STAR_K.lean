import LECC_SW_STAR_K_Hall

/-! # Redistributing an aggregated star, with one prescribed column
The number of positions per column is d. Colours may have load below d.
Indices in the output are the original neighbours of the root.
-/

open Finset LECC.General
open scoped Classical
namespace LECC.SWStarK
noncomputable section
variable {R C I : Type} [Fintype R] [Fintype C] [Fintype I]
  [DecidableEq R] [DecidableEq C] [DecidableEq I]

/-- Rectangular version, also prescribing the private positions in row r₀.
The two new blocks add fictitious matches only on the colour side. -/
theorem rectangular (M : R → C → ℕ) (r₀ : R) (z : I → C)
    (row : ∀ r, ∑ c, M r c = Fintype.card I)
    (col : ∀ c, ∑ r, M r c ≤ Fintype.card I)
    (spec : ∀ c, M r₀ c = ∑ i, if z i = c then 1 else 0) :
    ∃ f : I → R → C, (∀ i, Function.Injective (f i) ∧ f i r₀ = z i) ∧
      ∀ r c, M r c = ∑ i, if f i r = c then 1 else 0 := by
  let B : R ⊕ C → C ⊕ R → ℕ
    | .inl r, .inl c => M r c
    | .inl _, .inr _ => 0
    | .inr b, .inl c => if b = c then Fintype.card I - ∑ r, M r b else 0
    | .inr c, .inr r => M r c
  have sz : Fintype.card (R ⊕ C) = Fintype.card (C ⊕ R) := by
    rw [Fintype.card_sum,Fintype.card_sum,Nat.add_comm]
  have rs (a : R ⊕ C) : ∑ b, B a b = (univ : Finset I).card := by
    rw [Fintype.sum_sum_type,card_univ]
    cases a with
    | inl r => simp [B,row]
    | inr c =>
      simp only [B]
      rw [sum_ite_eq,ite_eq_left (mem_univ _),Nat.sub_add_cancel (col c)]
  have cs (b : C ⊕ R) : ∑ a, B a b = (univ : Finset I).card := by
    rw [Fintype.sum_sum_type,card_univ]
    cases b with
    | inr r => simp [B,row]
    | inl c =>
      simp only [B]
      rw [sum_ite_eq',ite_eq_left (mem_univ _),Nat.add_sub_of_le (col c)]
  have sp (b : C ⊕ R) :
      B (.inl r₀) b = ∑ i, if Sum.inl (z i) = b then 1 else 0 := by
    cases b <;> simp [B,spec]
  obtain ⟨g,hg,he⟩ := splitRows sz (Sum.inl r₀) (fun i => Sum.inl (z i)) univ B rs cs sp
  have real (i : I) (r : R) : ∃ c, g i (.inl r) = Sum.inl c := by
    cases eq : g i (.inl r) with
    | inl c => exact ⟨c,rfl⟩
    | inr a =>
      have h := he (.inl r) (.inr a)
      have pos := single_le_sum (s := univ)
        (f := fun j => if g j (.inl r) = .inr a then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [← h,ite_eq_left eq] at pos
      exact (Nat.not_succ_le_zero 0 pos).elim
  choose f hf using real
  refine ⟨f,fun i => ⟨?_,?_⟩,?_⟩
  · intro r s h
    apply Sum.inl.inj (β := C)
    apply (hg i (mem_univ _)).1.1
    rw [hf,hf,h]
  · exact Sum.inl.inj ((hf i r₀).symm.trans (hg i (mem_univ _)).2)
  · intro r c
    simpa only [B,hf,Sum.inl.injEq] using he (.inl r) (.inl c)

#print axioms rectangular


omit [Fintype C] in
/-- The star of d new root colours consumes one unit of each unused
colour at the small centre. No choice is made before seeing the solution. -/
theorem reserve (I : Type) [Fintype I] (A T : Finset C)
    (room : Fintype.card I + T.card ≤ A.card) :
    ∃ a : I → C, Function.Injective a ∧ ∀ i, a i ∈ A ∧ a i ∉ T := by
  let L : I → Finset C := fun _ => A \ T
  have hall (S : Finset I) : S.card ≤ (S.biUnion L).card := by
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have sub : A \ T ⊆ S.biUnion L := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      exact (card_le_univ S).trans ((show Fintype.card I ≤ A.card - T.card by omega).trans
        ((le_card_sdiff _ _).trans (card_le_card sub)))
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
      exact Nat.zero_le _
  obtain ⟨a,ha,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨a,ha,fun i => mem_sdiff.mp (hm i)⟩

omit [Fintype C] in
/-- One position outside A at the small centre pays for the last arm. -/
theorem spare {k : ℕ} (I : Type) [Fintype I] (A S : Finset C) {x : C}
    (ha : A.card = k - 1) (size : Fintype.card I + S.card ≤ k)
    (present : x ∈ S) (out : x ∉ A) :
    Fintype.card I + (A ∩ S).card ≤ A.card := by
  have sub : A ∩ S ⊆ S.erase x := by
    intro y hy
    obtain ⟨p,q⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun h => out (h ▸ p),q⟩
  have bd := card_le_card sub
  rw [card_erase_of_mem present] at bd
  have := card_pos.mpr (show S.Nonempty from ⟨x,present⟩)
  omega

/-- M counts ALL non-root incidences, including the one marked row r₀
of private incidences whose individual colours must be left unchanged.
Each remaining row represents d interchangeable positions at one vertex.
The root row is inserted, then all rows are split at once. -/
theorem rebuild (M : R → C → ℕ) (r₀ : R) (z : I → C)
    (row : ∀ r, ∑ c, M r c = Fintype.card I)
    (spec : ∀ c, M r₀ c = ∑ i, if z i = c then 1 else 0)
    (A S : Finset C) {k : ℕ} {x : C}
    (ha : A.card = k - 1) (size : Fintype.card I + S.card ≤ k)
    (present : x ∈ S) (out : x ∉ A)
    (capacity : ∀ c, ∑ r, M r c ≤ Fintype.card I)
    (away : ∀ c, c ∉ S → ∑ r, M r c < Fintype.card I) :
    ∃ f : I → R → C, ∃ b : I → C,
      (∀ i, Function.Injective (f i) ∧ f i r₀ = z i) ∧
      (∀ r c, M r c = ∑ i, if f i r = c then 1 else 0) ∧
      Function.Injective b ∧ (∀ i, b i ∈ A ∧ ∀ r, f i r ≠ b i) := by
  obtain ⟨a,inj,avo⟩ := reserve I A (A ∩ S) (spare I A S ha size present out)
  let B : Option R → C → ℕ
    | none,c => ∑ i, if a i = c then 1 else 0
    | some r,c => M r c
  have rs (r : Option R) : ∑ c, B r c = Fintype.card I := by
    cases r with
    | none =>
      simp only [B]
      rw [sum_comm]
      simp
    | some r => exact row r
  have cs (c : C) : ∑ r, B r c ≤ Fintype.card I := by
    rw [Fintype.sum_option]
    by_cases h : ∃ i, a i = c
    · obtain ⟨i,rfl⟩ := h
      have h1 : B none (a i) = 1 := by simp [B,inj.eq_iff]
      rw [h1,Nat.add_comm]
      exact away (a i) (fun h => (avo i).2 (mem_inter.mpr ⟨(avo i).1,h⟩))
    · have h0 : B none c = 0 := sum_eq_zero (fun i _ => ite_eq_right (fun hi => h ⟨i,hi⟩))
      rw [h0,Nat.zero_add]
      exact capacity c
  obtain ⟨f,ok,mul⟩ := rectangular B (some r₀) z rs cs spec
  let b (i : I) := f i none
  have eq (c : C) : (∑ i, if a i = c then (1:ℕ) else 0) =
      ∑ i, if b i = c then (1:ℕ) else 0 := mul none c
  have origin (i : I) : ∃ j, a j = b i := by
    by_contra h
    have bd := single_le_sum (s := univ)
      (f := fun j => if b j = b i then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [← eq,ite_eq_left rfl,sum_eq_zero (fun j _ => ite_eq_right (fun hj => h ⟨j,hj⟩))] at bd
    omega
  refine ⟨fun i r => f i (some r),b,fun i => ⟨(ok i).1.comp (Option.some_injective _),
    (ok i).2⟩,fun r => mul (some r),?_,?_⟩
  · intro i j h
    obtain ⟨l,hl⟩ := origin i
    have one : (univ.filter (fun t => b t = b i)).card = 1 := by
      rw [card_filter,← eq,← hl]
      simp [inj.eq_iff]
    exact card_le_one.mp one.le i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      j (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
  · intro i
    obtain ⟨j,hj⟩ := origin i
    exact ⟨hj ▸ (avo j).1,fun r h => (show (some r : Option R) ≠ none by simp) ((ok i).1 h)⟩

#print axioms reserve
#print axioms spare
#print axioms rebuild



/-- Incidence version. The map h records the centre used temporarily.
There is no injectivity requirement on the colours of a private column. -/
theorem lifted (w : R × I → C) (h : R × I → I) (r₀ : R) (u : I)
    (ok : ∀ e e', h e = h e' → w e = w e' → e = e')
    (A : Finset C) {k : ℕ} (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (escape : ∃ e, h e = u ∧ w e ∉ A) :
    ∃ f : I → R → C, ∃ b : I → C,
      (∀ i, Function.Injective (f i) ∧ f i r₀ = w (r₀,i)) ∧
      (∀ r c, (univ.filter (fun i => w (r,i) = c)).card =
        (univ.filter (fun i => f i r = c)).card) ∧
      Function.Injective b ∧ (∀ i, b i ∈ A ∧ ∀ r, f i r ≠ b i) := by
  let M (r : R) (c : C) := (univ.filter (fun i => w (r,i) = c)).card
  let S := (univ.filter (fun e => h e = u)).image w
  let D (c : C) := univ.filter (fun e => w e = c)
  have inj (c : C) : Set.InjOn h (D c) := by
    intro e he f hf heq
    exact ok e f heq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  have mass (c : C) : ∑ r, M r c = ((D c).image h).card := by
    rw [card_image_of_injOn (inj c)]
    simp only [M,D,card_filter,Fintype.sum_prod_type]
  have rs (r : R) : ∑ c, M r c = Fintype.card I := by
    simp only [M,card_filter]
    rw [sum_comm]
    simp
  have cs (c : C) : ∑ r, M r c ≤ Fintype.card I := (mass c).le.trans (card_le_univ _)
  have off (c : C) (hc : c ∉ S) : ∑ r, M r c < Fintype.card I := by
    rw [mass]
    apply card_lt_univ_of_notMem (x := u)
    intro hu
    obtain ⟨e,he,eq⟩ := mem_image.mp hu
    exact hc (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,(mem_filter.mp he).2⟩)
  obtain ⟨e,eq,out⟩ := escape
  have hS : w e ∈ S := mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩
  have small : Fintype.card I + S.card ≤ k := (Nat.add_le_add_left card_image_le _).trans sz
  obtain ⟨f,b,hf,mb,ib,fit⟩ := rebuild M r₀ (fun i => w (r₀,i)) rs
    (fun c => card_filter _ _) A S ha small hS out cs off
  exact ⟨f,b,hf,fun r c => (mb r c).trans (card_filter _ _).symm,ib,fit⟩

#print axioms lifted

omit [Fintype C] [DecidableEq I] in
/-- One column with no repeats outside is returned to the same vertex with
exactly the same set of true colours, still with no repeats. -/
theorem retain (v w : I → C) (iv : Function.Injective v)
    (same : ∀ c, (univ.filter (fun i => v i = c)).card =
        (univ.filter (fun i => w i = c)).card) :
    Function.Injective w ∧ univ.image w = univ.image v := by
  have eq : univ.image w = univ.image v := by
    ext c
    have hh (f : I → C) :
        c ∈ univ.image f ↔ 0 < (univ.filter (fun i => f i = c)).card := by
      simp [card_pos,Finset.Nonempty]
    rw [hh,hh,same]
  have inj : Set.InjOn w (↑(univ : Finset I) : Set I) := by
    apply card_image_iff.mp
    rw [eq,card_image_of_injective _ iv]
  exact ⟨fun a b h => inj (mem_univ a) (mem_univ b) h,eq⟩

#print axioms retain

end
end LECC.SWStarK


