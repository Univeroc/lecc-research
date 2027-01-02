import LECC_U3_DIFF_SIGNATURE
import LECC_U3_DIFF_SHRINK

/-!
# One simultaneous extension rule for the six independent lists

No condition on the six 3-lists other than their lengths. A single test is
chosen from the interior alone and covers all triples of actual port colors.
The last theorem uses the strictly smaller general graph exactly once.
-/
namespace U3DiffSDR

open Finset U3DiffOverlap.Rectangle U3DiffOverlap.Shrink

abbrev Pos := Fin 3
abbrev Grid := Cell 3
abbrev Lines := Fin (3 - 1)

def tri {α : Type} (a b c : α) (i : Pos) := if i = 0 then a else if i = 1 then b else c

abbrev Top (J : Grid → Box) (i : Pos) := J (0,i)
abbrev Low (J : Grid → Box) (i : Pos) := J (1,i)

def Good (J : Grid → Box) (y : Pos → ℕ) : Prop :=
  ∃ w : Grid → ℕ, Proper w ∧ ∀ e, w e ∈ J e ∧ w e ≠ y e.2

def Rule (J : Grid → Box) : Prop :=
  ∃ (r : ℕ) (E : Pos → Box), r ≤ 3 ∧ (∀ i, (E i).card + r ≤ 3) ∧
    ∀ y, r ≤ (names E y).card → Good J y

variable {J : Grid → Box} {a b c d e f : ℕ} {y : Pos → ℕ} {A B C : Box}

theorem pick_inj (m : Pick A B C a b c) : Function.Injective (tri a b c) := by
  intro i j eq
  have z := m.2.2.2
  fin_cases i <;> fin_cases j <;> simp [tri] at eq ⊢ <;> grind

theorem not_block_good
    (v : ¬ Block (Top J 0) (Top J 1) (Top J 2) (Low J 0) (Low J 1) (Low J 2)
      (y 0) (y 1) (y 2)) : Good J y := by
  unfold Block No at v
  push Not at v
  obtain ⟨a,b,c,d,e,f,t,l,ad,be,cf⟩ := v
  let w : Grid → ℕ := fun u => if u.1 = 0 then tri a b c u.2 else tri d e f u.2
  have apart (i : Pos) : tri a b c i ≠ tri d e f i := by
    fin_cases i
    · exact ad
    · exact be
    · exact cf
  refine ⟨w,?_,?_⟩
  · rintro ⟨m,i⟩ ⟨n,j⟩ (r|r) eq
    · change m = n at r
      subst n
      simp only [w] at eq
      split at eq
      · exact Prod.ext rfl (pick_inj t eq)
      · exact Prod.ext rfl (pick_inj l eq)
    · change i = j at r
      subst j
      fin_cases m <;> fin_cases n
      · rfl
      · exact (apart i eq).elim
      · exact (apart i eq.symm).elim
      · rfl
  · rintro ⟨m,i⟩
    have mt : tri a b c i ∈ (Top J i).erase (y i) := by
      fin_cases i
      · exact t.1
      · exact t.2.1
      · exact t.2.2.1
    have ml : tri d e f i ∈ (Low J i).erase (y i) := by
      fin_cases i
      · exact l.1
      · exact l.2.1
      · exact l.2.2.1
    fin_cases m
    · exact (mem_erase.mp mt).symm
    · exact (mem_erase.mp ml).symm

theorem all_hit (E : Pos → Box) (ok : ∀ i, y i ∈ E i) : (names E y).card = 0 := by
  apply card_eq_zero.mpr
  ext c
  simp [names,ok]

theorem three_inj (x : Pos → ℕ) (big : 3 ≤ (names (fun _ => ∅) x).card) :
    Function.Injective x := by
  have bound : (univ.image x).card = (univ : Finset Pos).card := by
    simp only [names,notMem_empty,not_false_eq_true,filter_true] at big
    exact le_antisymm card_image_le (by simpa using big)
  have image := card_image_iff.mp bound
  exact fun _ _ eq => image (mem_univ _) (mem_univ _) eq

theorem unequal_rule (v : Plan (Top J 0) (Top J 1) (Top J 2) (Low J 0) (Low J 1)
    (Low J 2)) : Rule J := by
  cases v with
  | distinct ok =>
    refine ⟨3,fun _ => ∅,le_rfl,fun _ => by simp,?_⟩
    intro x big
    apply not_block_good
    intro fail
    have inj := three_inj x big
    rcases ok _ _ _ fail with h|h|h
    · exact absurd (inj h) (by decide)
    · exact absurd (inj h) (by decide)
    · exact absurd (inj h) (by decide)
  | one U V W hu hv hw ok =>
    refine ⟨1,tri U V W,by decide,?_,?_⟩
    · intro i
      fin_cases i
      · exact Nat.succ_le_succ hu
      · exact Nat.succ_le_succ hv
      · exact Nat.succ_le_succ hw
    intro x big
    apply not_block_good
    intro fail
    obtain ⟨u,v,w⟩ := ok _ _ _ fail
    have all (i) : x i ∈ tri U V W i := by
      fin_cases i
      · exact u
      · exact v
      · exact w
    rw [all_hit _ all] at big
    contradiction
  | two a b c ok =>
    let E : Pos → Box := fun i => {tri a b c i}
    refine ⟨2,E,by decide,fun i => by simp [E],?_⟩
    intro x big
    apply not_block_good
    intro fail
    rcases ok _ _ _ fail with ⟨xy,xz⟩|⟨u,v,w⟩
    · have const (i : Pos) : x i = x 0 := by
        fin_cases i
        · rfl
        · exact xy.symm
        · exact xz.symm
      have le : (names E x).card ≤ 1 := by
        apply card_le_one.mpr
        intro r mr s ms
        obtain ⟨i,_,rfl⟩ := mem_image.mp mr
        obtain ⟨j,_,rfl⟩ := mem_image.mp ms
        exact (const i).trans (const j).symm
      omega
    · have all (i) : x i ∈ E i := by
        apply mem_singleton.mpr
        fin_cases i
        · exact u
        · exact v
        · exact w
      rw [all_hit _ all] at big
      contradiction


/-- The equal-difference branch is a two-row instance of the rectangle theorem. -/
theorem equal_rule (sz : ∀ e, (J e).card = 3)
    (eq : Equal (Top J 0) (Top J 1) (Top J 2) (Low J 0) (Low J 1) (Low J 2)) :
    Rule J := by
  let U : Lines → Box := fun b => if b = 0 then Top J 0 \ Low J 0 else Low J 0 \ Top J 0
  let C : Pos → Box := fun i => Top J i ∩ Low J i
  let h := (U 0).card
  have same (i : Pos) : sig (Top J 0) (Low J 0) = sig (Top J i) (Low J i) := by
    fin_cases i
    · rfl
    · exact eq.1
    · exact eq.2
  have upper (i) : U 0 = Top J i \ Low J i := congrArg Prod.fst (same i)
  have lower (i) : U 1 = Low J i \ Top J i := congrArg Prod.snd (same i)
  have apart (b i) : Disjoint (U b) (C i) := by
    rw [disjoint_left]
    intro c hc hi
    have m := mem_inter.mp hi
    fin_cases b
    · exact (mem_sdiff.mp ((upper i) ▸ hc : c ∈ Top J i \ Low J i)).2 m.2
    · exact (mem_sdiff.mp ((lower i) ▸ hc : c ∈ Low J i \ Top J i)).2 m.1
  have make (b i) : U b ∪ C i = J (b,i) := by
    fin_cases b
    · change U 0 ∪ C i = Top J i
      rw [upper i]
      ext c
      simp only [C,mem_union,mem_inter,mem_sdiff]
      grind
    · change U 1 ∪ C i = Low J i
      rw [lower i]
      ext c
      simp only [C,mem_union,mem_inter,mem_sdiff]
      grind
  have both (b i) : (U b).card + (C i).card = 3 := by
    rw [← card_union_of_disjoint (apart b i),make b i,sz]
  have sizeU (b) : (U b).card = h := Nat.add_right_cancel ((both b 0).trans (both 0 0).symm)
  have sizeC (i) : (C i).card + h = 3 := (Nat.add_comm _ _).trans (both 0 i)
  let r := h + (common C).card
  have fits (i) : (remainder C i).card + r = 3 := by
    have le := card_le_card (common_sub C i)
    have m := sizeC i
    unfold r remainder
    rw [card_sdiff_of_subset (common_sub C i)]
    omega
  refine ⟨r,remainder C,by have m := fits 0; omega,fun i => (fits i).le,?_⟩
  intro x big
  obtain ⟨w,p,m⟩ := rectangle x U C (by decide) sizeU sizeC apart big
  refine ⟨w,p,?_⟩
  intro e
  have s := m e
  rw [make e.1 e.2] at s
  exact s

theorem six_exact (sz : ∀ e, (J e).card = 3) : Rule J := by
  have h : Full (Top J 0) (Top J 1) (Top J 2) (Low J 0) (Low J 1) (Low J 2) :=
    ⟨sz _,sz _,sz _,sz _,sz _,sz _⟩
  by_cases eq : Equal (Top J 0) (Top J 1) (Top J 2) (Low J 0) (Low J 1) (Low J 2)
  · exact equal_rule sz eq
  exact unequal_rule (plan_of_unequal h eq)

theorem six (sz : ∀ e, 3 ≤ (J e).card) : Rule J := by
  have sub (e) : ∃ X : Box, X ⊆ J e ∧ X.card = 3 :=
    exists_subset_card_eq (sz e)
  choose K small exactSize using sub
  obtain ⟨r,E,r3,room,v⟩ := six_exact exactSize
  refine ⟨r,E,r3,room,?_⟩
  intro x big
  obtain ⟨w,p,m⟩ := v x big
  exact ⟨w,p,fun e => ⟨small e (m e).1,(m e).2⟩⟩


open LECC.Ports

variable {I V D : Type} [Fintype I] [Fintype D]

/-- In any exterior and with any subset of its columns incident to a port,
the six interior edges can be removed. There is no condition on their
individual lists, other than lengths at least three. -/
theorem strict_six
    (g : D → Sym2 V) (nl : ∀ e, ¬(g e).IsDiag)
    (o : I → V) (σ : I → Pos) (inj : Function.Injective σ)
    (smaller : Smaller 3 (Fintype.card ((D ⊕ I) ⊕ Grid)))
    (s : (D ⊕ I) ⊕ Grid → ℕ)
    (hr : LECC.General.Proper (join g o edge (attach σ)) s) (bd : ∀ e, s e < 3)
    (L : D → Box) (P : I → Box) (J : Grid → Box)
    (large : ∀ e, 3 ≤ (L e).card) (ports : ∀ i, 3 ≤ (P i).card)
    (sz : ∀ e, 3 ≤ (J e).card) :
    ∃ c, LECC.General.Proper (join g o edge (attach σ)) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  have : Nonempty Grid := ⟨(0,0)⟩
  obtain ⟨r,E,r3,room,solve⟩ := six sz
  have inside : Extends edge (attach σ) P J (cut σ E P r)
      (r - (3 - Fintype.card I)) := by
    intro x _ score
    obtain ⟨y,on,many⟩ := extend_score σ inj E P x score
    obtain ⟨w,proper,good⟩ := solve y many
    refine ⟨w,fit_inner σ inj x w proper ?_,fun e => (good e).1⟩
    intro i e eq
    rw [← on i,eq]
    exact (good e).2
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
    · have le := card_le_card_sdiff_add_card (s := P i) (t := E (σ i))
      have eq := room (σ i)
      omega

theorem six_fewer (D I : Type) [Fintype D] [Fintype I] :
    Fintype.card ((D ⊕ I) ⊕ Grid) = Fintype.card (D ⊕ I) + 6 :=
  removed 3 D I

#print axioms not_block_good
#print axioms unequal_rule
#print axioms equal_rule
#print axioms six_exact
#print axioms six
#print axioms strict_six
#print axioms six_fewer

end U3DiffSDR
