import LECC_U3_DIFF_ASSIGN

/-! Filling the unused ranks and isolating the second private position. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap.Columns
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {z : Col n}
    {F : Row n → Tag P → Slot n} {R : Finset (Row n)}
    {good : Row n → Col n → Prop} {y : Row n → Word n}

def front (F : Row n → Tag P → Slot n) (b : Row n) :=
  univ.filter (fun i => ∃ t, F b t = some i)

@[simp] theorem mem_front {b : Row n} {i : Col n} :
    i ∈ front F b ↔ ∃ t, F b t = some i := by simp [front]

theorem Placed.rowcount (w : Placed P x z R good y F) (b : Row n) :
    (front F b).card + (if b ∈ R then 1 else 0) = P.card + 1 := by
  have eq : (front F b).image some = (univ.image (F b)).erase none := by
    ext i
    cases i with
    | none => simp
    | some i => simp
  have cnt := congrArg Finset.card eq
  rw [card_image_of_injective _ (Option.some_injective _),card_erase_eq_ite,
    card_image_of_injective _ (w.board.inj b),card_univ,Fintype.card_option,Fintype.card_coe] at cnt
  have iff : none ∈ univ.image (F b) ↔ b ∈ R := by simp [← w.rows b]
  by_cases mb : b ∈ R
  · rw [ite_eq_left (iff.mpr mb)] at cnt
    rw [ite_eq_left mb]; omega
  rw [ite_eq_right (mt iff.mp mb)] at cnt
  rw [ite_eq_right mb]; omega

theorem SlotBoard.colcount (f : SlotBoard P x z F) (i : Col n) :
    (occ (front F) i).card =
      (if i = z then 0 else 1) + (P.card - if x i ∈ P then 1 else 0) := by
  let S (t : Tag P) := univ.filter (fun b => F b t = some i)
  have eq : occ (front F) i = univ.biUnion S := by ext b; simp [S]
  have pw : (↑(univ : Finset (Tag P)) : Set (Tag P)).PairwiseDisjoint S := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro j ma mb
    exact ne (f.inj j ((mem_filter.mp ma).2.trans (mem_filter.mp mb).2.symm))
  rw [eq,card_biUnion pw,← real_sum]
  refine sum_congr rfl (fun t _ => ?_)
  refine Eq.trans ?_ (Matrix.Board.freq f t (some i))
  congr 1
  ext j
  simp [S]

def Spread (P : Finset ℕ) (R : Finset (Row n)) (y : Row n → Word n) :=
  ∀ b ∈ R, ∀ a, (univ.filter (fun i => y b i = a)).card ≤ n+1-P.card

def openCols (F : Row n → Tag P → Slot n) (R : Finset (Row n))
    (j : Row n → Col n) (b : Row n) :=
  if b ∈ R then ((front F b)ᶜ).erase (j b) else (front F b)ᶜ

@[simp] theorem mem_openCols {j : Row n → Col n} {b : Row n} {i : Col n} :
    i ∈ openCols F R j b ↔ i ∉ front F b ∧ (b ∈ R → i ≠ j b) := by
  unfold openCols
  split <;> simp_all [and_comm]

structure Ready (P : Finset ℕ) (x : Word n) (z : Col n) (R : Finset (Row n))
    (good : Row n → Col n → Prop) (y : Row n → Word n)
    (F : Row n → Tag P → Slot n) (q j : Row n → Col n) : Prop
    extends Placed P x z R good y F where
  firstAt : ∀ b, F b none = some (q b)
  extra : ∀ b ∈ R, j b ∉ front F b ∧ y b (q b) ≠ y b (j b)
  atZ : x z ∈ P → ∃ b ∈ R, j b = z

theorem Placed.reserve (w : Placed P x z R good y F) (spread : Spread P R y) :
    ∃ q j, Ready P x z R good y F q j := by
  obtain ⟨q,mq,_⟩ := w.board.first
  have pick (b : Row n) : ∃ i : Col n, b ∈ R → i ∉ front F b ∧ y b (q b) ≠ y b i := by
    by_cases mb : b ∈ R
    · let S := insert (q b) (front F b)ᶜ
      have count : S.card = n+1-P.card+1 := by
        have row := w.rowcount b
        rw [ite_eq_left mb] at row
        have mq' : q b ∈ front F b := mem_front.mpr ⟨_,mq b⟩
        unfold S
        rw [card_insert_of_notMem (by simpa using mq'),card_compl,Fintype.card_fin]
        omega
      obtain ⟨i,mi,ne⟩ :
          ∃ i ∈ S, y b (q b) ≠ y b i := by
        by_contra! no
        have le := (card_le_card (show S ⊆ univ.filter (fun i => y b i = y b (q b))
          from fun i fi => mem_filter.mpr ⟨mem_univ _,(no i fi).symm⟩)).trans (spread b mb _)
        omega
      exact ⟨i,fun _ => ⟨mem_compl.mp ((mem_insert.mp mi).resolve_left
        (fun e => ne (e ▸ rfl))),ne⟩⟩
    exact ⟨z,fun m => (mb m).elim⟩
  choose j hj using pick
  by_cases hit : x z ∈ P
  · obtain ⟨b,mb,off,diff⟩ := w.last hit
    let j' (r : Row n) := if r = b then z else j r
    refine ⟨q,j',⟨w,mq,?_,fun _ => ⟨b,mb,by simp [j']⟩⟩⟩
    intro r mr
    unfold j'
    split
    next eq =>
      subst r
      exact ⟨fun m => (mem_front.mp m).elim (fun a h => off a h),diff _ (mq b)⟩
    exact hj r mr
  exact ⟨q,j,⟨w,mq,hj,fun m => (hit m).elim⟩⟩

variable {q j : Row n → Col n}

theorem Ready.ordinary (w : Ready P x z R good y F q j) :
    ∃ u, Numbering (openCols F R j) (n-P.card) u := by
  apply number
  · intro b
    have cnt := w.rowcount b
    unfold openCols
    split
    next mb =>
      rw [ite_eq_left mb] at cnt
      rw [card_erase_of_mem (mem_compl.mpr (w.extra b mb).1),card_compl,Fintype.card_fin]
      omega
    next mb =>
      rw [ite_eq_right mb] at cnt
      rw [card_compl,Fintype.card_fin]
      omega
  · intro i
    have cnt := w.board.colcount i
    have tt : occ (openCols F R j) i ⊆ (occ (front F) i)ᶜ := by
      intro b mb
      apply mem_compl.mpr
      intro found
      exact (mem_openCols.mp (mem_occ.mp mb)).1 (mem_occ.mp found)
    have le := card_le_card tt
    rw [card_compl,Fintype.card_fin] at le
    by_cases iz : i = z
    · subst i
      by_cases m : x z ∈ P
      · obtain ⟨b,mb,bz⟩ := w.atZ m
        have strict : occ (openCols F R j) z ⊂ (occ (front F) z)ᶜ := by
          refine ⟨tt,fun rev => ?_⟩
          have miss : b ∈ (occ (front F) z)ᶜ := by
            rw [mem_compl,mem_occ,← bz]
            exact (w.extra b mb).1
          exact (mem_openCols.mp (mem_occ.mp (rev miss))).2 mb bz.symm
        have lt := card_lt_card strict
        rw [card_compl,Fintype.card_fin] at lt
        rw [ite_eq_left rfl,ite_eq_left m] at cnt
        omega
      rw [ite_eq_left rfl,ite_eq_right m] at cnt
      omega
    rw [ite_eq_right iz] at cnt
    split at cnt <;> omega

#print axioms Placed.reserve
#print axioms Ready.ordinary
end U3DiffPrivate.RowCore
end
