import LECC_U3_DIFF_REQUEST
import Mathlib.Data.Fintype.EquivFin

/-!
# Label 1 avoids all prepainted rows

There are n rows, n+1 columns and one designated private cell per row.
The maximum label is prescribed at one remaining edge.
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Columns
open scoped Classical

abbrev Row (n : ℕ) := Fin n
abbrev Col (n : ℕ) := Fin (n+1)
abbrev Cell (n : ℕ) := Row n × Col n

variable {n : ℕ}

def pub (p : Row n → Col n) (b : Row n) := univ.erase (p b)

theorem size_pub (p : Row n → Col n) (b : Row n) : (pub p b).card = n := by
  simp [pub,Col]

theorem cap_pub (p : Row n → Col n) (i : Col n) : (occ (pub p) i).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

@[simp] theorem in_pub {p : Row n → Col n} {b : Row n} {i : Col n} :
    i ∈ pub p b ↔ i ≠ p b := by simp [pub]

def residual (p j : Row n → Col n) (R : Finset (Row n)) (b : Row n) :=
  if b ∈ R then (pub p b).erase (j b) else pub p b

@[simp] theorem in_residual {p j : Row n → Col n} {R : Finset (Row n)}
    {b : Row n} {i : Col n} :
    i ∈ residual p j R b ↔ i ≠ p b ∧ (b ∈ R → i ≠ j b) := by
  unfold residual
  split <;> simp_all [and_comm]

/-- The columns that do not contain any designated private cell. -/
def full (p : Row n → Col n) : Finset (Col n) := (univ.image p)ᶜ

@[simp] theorem in_full {p : Row n → Col n} {i : Col n} :
    i ∈ full p ↔ ∀ b, i ≠ p b := by simp [full,ne_comm]

theorem small_full {p : Row n → Col n} {R : Finset (Row n)} {b : Row n}
    (b0 : b ∉ R) (inj : Set.InjOn p ↑(insert b R)) :
    (full p).card ≤ Rᶜ.card := by
  have sub : (insert b R).image p ⊆ univ.image p := image_mono p (subset_univ _)
  have le := card_le_card sub
  rw [card_image_of_injOn inj,card_insert_of_notMem b0] at le
  unfold full
  rw [card_compl,card_compl,Fintype.card_fin,Fintype.card_fin]
  omega

/-- Match every row of U and every prescribed full column, avoiding at most
two positions per participating row. -/
theorem first_matching (U : Finset (Row n)) (small : U.card ≤ n-1)
    (p : Row n → Col n) (fitted : (full p).card ≤ U.card)
    (b : Row n) (z : Col n) (nonfull : z ∉ full p) :
    ∃ u : U → Col n, Function.Injective u ∧
      (∀ r, u r ≠ p r.val ∧ (r.val = b → u r ≠ z)) ∧
      ∀ i ∈ full p, ∃ r, u r = i := by
  let P := fun r : U => (pub p r.val).erase z
  have room (r : U) : U.card ≤ (P r).card := by
    unfold P
    by_cases m : z ∈ pub p r.val
    · rw [card_erase_of_mem m,size_pub]
      exact small
    rw [erase_eq_of_notMem m,size_pub]
    omega
  have left : ∀ V : Finset U, V.card ≤ (V.biUnion P).card := by
    intro V
    rcases V.eq_empty_or_nonempty with rfl|⟨r,m⟩
    · simp
    have sub : P r ⊆ V.biUnion P := fun _ h => mem_biUnion.mpr ⟨r,m,h⟩
    exact (card_le_univ V).trans ((Fintype.card_coe U).le.trans
      ((room r).trans (card_le_card sub)))
  obtain ⟨f,hf,mf⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp left
  have fit : Fintype.card (full p) ≤ Fintype.card U := by simpa only [Fintype.card_coe] using fitted
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le fit
  have ok (i : full p) : i.val ∈ P (g i) := by
    exact mem_erase.mpr ⟨fun eq => nonfull (eq ▸ i.property),
      in_pub.mpr (in_full.mp i.property _)⟩
  obtain ⟨u,hu,mu,cover⟩ := combine P (fun i : full p => i.val)
    Subtype.val_injective f hf mf g g.injective ok
  refine ⟨u,hu,?_,fun i mi => cover ⟨i,mi⟩⟩
  intro r
  have m := mem_erase.mp (mu r)
  exact ⟨in_pub.mp m.2,fun _ => m.1⟩

theorem split_number (p j : Row n → Col n) (R : Finset (Row n)) (b : Row n)
    (rp : R.Nonempty) (b0 : b ∉ R)
    (inj : Set.InjOn p ↑(insert b R))
    (outside : ∀ r ∈ R, j r ≠ p r) (hole : j b ∉ full p) :
    ∃ f : Row n → Col n, (∀ r, f r ≠ p r) ∧
      (∀ r ∈ R, f r = j r) ∧ f b ≠ j b ∧
      Set.InjOn f ↑(Rᶜ) ∧ ∀ i ∈ full p, ∃ r, f r = i := by
  have small : Rᶜ.card ≤ n-1 := by
    rw [card_compl,Fintype.card_fin]
    have h := card_pos.mpr rp
    omega
  obtain ⟨u,hu,valid,cover⟩ :=
    first_matching Rᶜ small p (small_full b0 inj) b (j b) hole
  let f := fun r => if h : r ∈ R then j r else u ⟨r,mem_compl.mpr h⟩
  have link (r : ↥(Rᶜ)) : f r.val = u r := by simp [f,mem_compl.mp r.property]
  refine ⟨f,?_,fun r h => by simp [f,h],?_,?_,?_⟩
  · intro r
    unfold f
    split
    · exact outside r (by assumption)
    · exact (valid _).1
  · let r : ↥(Rᶜ) := ⟨b,mem_compl.mpr b0⟩
    exact (link r).symm ▸ (valid r).2 rfl
  · intro r mr s ms eq
    have q : u ⟨r,mr⟩ = u ⟨s,ms⟩ :=
      (link ⟨r,mr⟩).symm.trans (eq.trans (link ⟨s,ms⟩))
    exact congrArg Subtype.val (hu q)
  · intro i mi
    obtain ⟨r,h⟩ := cover i mi
    exact ⟨r.val,(link r).trans h⟩


theorem no_full (p f : Row n → Col n) (cover : ∀ i ∈ full p, ∃ r, f r = i)
    (i : Col n) : (occ (fun r => (pub p r).erase (f r)) i).card ≤ n-1 := by
  let X := occ (fun r => (pub p r).erase (f r)) i
  have lt : X ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro all
    have both (r) : i ≠ f r ∧ i ≠ p r := by
      have m : r ∈ X := all (mem_univ _)
      simpa only [X,mem_occ,mem_erase,in_pub] using m
    obtain ⟨r,eq⟩ := cover i (in_full.mpr (fun r => (both r).2))
    exact (both r).1 eq.symm
  have h := card_lt_card lt
  rw [card_univ,Fintype.card_fin] at h
  change X.card ≤ n-1
  omega

theorem special_numbering (p j : Row n → Col n) (R : Finset (Row n)) (b : Row n)
    (rp : R.Nonempty) (b0 : b ∉ R)
    (inj : Set.InjOn p ↑(insert b R))
    (outside : ∀ r ∈ insert b R, j r ≠ p r) (hole : j b ∉ full p) :
    ∃ v, Numbering (residual p j R) n v ∧ v (b,j b) = n ∧
      ∀ e, e.2 ∈ residual p j R e.1 → e.1 ∈ R → 2 ≤ v e := by
  obtain ⟨f,fp,fx,fb,fi,cover⟩ := split_number p j R b rp b0 inj
    (fun r mr => outside r (mem_insert_of_mem mr)) hole
  let Q := fun r => (pub p r).erase (f r)
  have size (r) : (Q r).card = n-1 := by
    unfold Q
    rw [card_erase_of_mem (in_pub.mpr (fp r)),size_pub]
  have inside : j b ∈ Q b := mem_erase.mpr ⟨fb.symm,
    in_pub.mpr (outside b (mem_insert_self _ _))⟩
  obtain ⟨u,hu,top⟩ := number_top size (no_full p f cover) (b,j b) inside
  let P := residual p j R
  let v : Cell n → ℕ := fun e => if e.2 = f e.1 then 1 else u e + 1
  have good (e : Cell n) (m : e.2 ∈ P e.1) (eq : e.2 = f e.1) : e.1 ∉ R := by
    intro bad
    exact (in_residual.mp m).2 bad (eq.trans (fx e.1 bad))
  have sub (e : Cell n) (m : e.2 ∈ P e.1) (ne : e.2 ≠ f e.1) : e.2 ∈ Q e.1 :=
    mem_erase.mpr ⟨ne,in_pub.mpr (in_residual.mp m).1⟩
  have hn : 0 < n := Nat.zero_lt_of_lt b.isLt
  refine ⟨v,⟨?_,?_,?_⟩,?_,?_⟩
  · intro e _
    unfold v
    split <;> omega
  · intro e he
    unfold v
    split
    · omega
    next ne =>
      have le := hu.hi e (sub e he ne)
      omega
  · intro x mx y my meet eq
    unfold v at eq
    split at eq <;> split at eq
    next ax ay =>
      have same : x.1 = y.1 := by
        rcases meet with r|r
        · exact r
        exact fi (mem_compl.mpr (good x mx ax)) (mem_compl.mpr (good y my ay))
          (ax.symm.trans (r.trans ay))
      exact Prod.ext same (ax.trans ((congrArg f same).trans ay.symm))
    next ax ay =>
      have lo := hu.lo y (sub y my ay)
      omega
    next ax ay =>
      have lo := hu.lo x (sub x mx ax)
      omega
    next ax ay =>
      exact hu.apart x (sub x mx ax) y (sub y my ay) meet (Nat.succ.inj eq)
  · change (if j b = f b then 1 else u (b,j b) + 1) = n
    rw [ite_eq_right fb.symm,top]
    omega
  · intro e he r
    unfold v
    split
    next eq => exact (good e he eq r).elim
    next ne => exact Nat.succ_le_succ (hu.lo e (sub e he ne))

#print axioms first_matching
#print axioms split_number
#print axioms special_numbering


/-- The next row need not be chosen in one cycle. Any derangement works. -/
theorem next_row (T : Finset (Row n)) (many : 1 < T.card) :
    ∃ next : Row n → Row n, Set.InjOn next ↑T ∧
      ∀ b ∈ T, next b ∈ T ∧ next b ≠ b := by
  let Q : T → Finset T := fun t => univ.erase t
  have big : 1 < Fintype.card T := by simpa only [Fintype.card_coe] using many
  have hall (S : Finset T) : S.card ≤ (S.biUnion Q).card := by
    rcases S.eq_empty_or_nonempty with rfl|⟨r,m⟩
    · simp
    by_cases one : S.card ≤ 1
    · have sub : Q r ⊆ S.biUnion Q := fun _ h => mem_biUnion.mpr ⟨r,m,h⟩
      refine one.trans (le_trans ?_ (card_le_card sub))
      unfold Q
      rw [card_erase_of_mem (mem_univ _),card_univ]
      omega
    have eq : S.biUnion Q = univ := by
      apply eq_univ_of_forall
      intro t
      obtain ⟨w,mw,ne⟩ := exists_mem_ne (not_le.mp one) t
      exact mem_biUnion.mpr ⟨w,mw,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
    rw [eq]
    exact card_le_card (subset_univ _)
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  let next := fun b => if h : b ∈ T then (f ⟨b,h⟩).val else b
  have acts (r) (mr : r ∈ T) : next r = (f ⟨r,mr⟩).val := by simp [next,mr]
  refine ⟨next,?_,?_⟩
  · intro a ma b mb eq
    rw [acts _ ma,acts _ mb] at eq
    exact congrArg Subtype.val (inj (Subtype.ext eq))
  · intro r mr
    rw [acts r mr]
    exact ⟨(f ⟨r,mr⟩).property,fun eq =>
      (mem_erase.mp (ok ⟨r,mr⟩)).1 (Subtype.ext eq)⟩

#print axioms next_row

end U3DiffPrivate
end
