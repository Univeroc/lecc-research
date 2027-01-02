import LECC_U3_DIFF_BLOCKED

/-!
# Simultaneous boundary rule and strict reduction with one unrestricted row
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap.Rectangle U3DiffOverlap.Shrink
open scoped Classical

variable {n : ℕ} {p : Row n → Col n} {L : Lists n}
  {x y : Word n} {b q : Row n}

theorem Almost.restore (h : Almost q p L) {W : Finset ℕ} (size : W.card = n)
    (f : ∀ i, Residue L x (b,i) = W) (i : Col n) :
    x i ∈ L (b,i) ∧ x i ∉ W ∧ L (b,i) = insert (x i) W := by
  have er : (L (b,i)).erase (x i) = W := f i
  have m : x i ∈ L (b,i) := by
    by_contra out
    rw [erase_eq_of_notMem out] at er
    have s := h.size (b,i)
    rw [er,size] at s
    omega
  exact ⟨m,by rw [← er]; exact notMem_erase _ _,by rw [← er,insert_erase m]⟩

theorem Almost.constant_fault (h : Almost q p L) (k : Constant L b) (u : Fault L b x)
    (i j) : x i = x j := by
  obtain ⟨W,size,f⟩ := u
  obtain ⟨m,no,_⟩ := h.restore size f i
  rw [k i j,(h.restore size f j).2.2] at m
  exact (mem_insert.mp m).resolve_right no

theorem Almost.unique_fault (h : Almost q p L) (k : ¬ Constant L b)
    (u : Fault L b x) (v : Fault L b y) : x = y := by
  obtain ⟨W,sw,fx⟩ := u
  obtain ⟨Z,sz,fy⟩ := v
  have sub : Z ⊆ W := by
    by_contra out
    obtain ⟨a,ma⟩ := sdiff_nonempty.mpr out
    obtain ⟨az,aw⟩ := mem_sdiff.mp ma
    have each (i) : L (b,i) = insert a W := by
      have m : a ∈ L (b,i) := by
        rw [(h.restore sz fy i).2.2]
        exact mem_insert_of_mem az
      rw [(h.restore sw fx i).2.2] at m ⊢
      rw [(mem_insert.mp m).resolve_right aw]
    exact k (fun i j => (each i).trans (each j).symm)
  have eq := eq_of_subset_of_card_le sub (sw.le.trans sz.ge)
  subst Z
  funext i
  obtain ⟨m,no,_⟩ := h.restore sw fx i
  rw [(h.restore sz fy i).2.2] at m
  exact (mem_insert.mp m).resolve_right no

theorem Almost.marks (h : Almost q p L) :
    ∃ a : Row n → Word n, ∀ b ∈ marked L, ∀ x, Fault L b x → x = a b := by
  have ok (r) : ∃ z : Word n, r ∈ marked L → ∀ x, Fault L r x → x = z := by
    by_cases m : r ∈ marked L
    · obtain ⟨k,y,f⟩ := (mem_filter.mp m).2
      exact ⟨y,fun _ _ g => h.unique_fault k g f⟩
    exact ⟨0,fun yes => (m yes).elim⟩
  choose a good using ok
  exact ⟨a,good⟩


theorem Almost.fault_pair (h : Almost q p L) {z i : Col n}
    (core : Core L b (Residue L x (b,z))) (same : Residue L x (b,i) = Residue L x (b,z)) :
    ∃ y, Fault L b y ∧ y i = x i ∧ y z = x z := by
  let W := Residue L x (b,z)
  have choose_one (t : Col n) : ∃ u, (L (b,t)).erase u = W := by
    have more : W.card < (L (b,t)).card := by rw [h.size,show W.card = n from core.1]; omega
    obtain ⟨u,hit,out⟩ := exists_mem_notMem_of_card_lt_card more
    refine ⟨u,(eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro a ma
      exact mem_erase.mpr ⟨fun eq => out (eq ▸ ma),core.2 _ ma⟩
    rw [card_erase_of_mem hit,h.size,show W.card = n from core.1]
    exact le_rfl
  choose y good using choose_one
  have unique (t : Col n) (eq : Residue L x (b,t) = W) : y t = x t := by
    have f : ∀ t, Residue L y (b,t) = W := good
    have no := (h.restore core.1 f t).2.1
    by_contra diff
    exact no (show y t ∈ W by
      rw [← eq]
      exact mem_erase.mpr ⟨diff,(h.restore core.1 f t).1⟩)
  exact ⟨y,⟨W,core.1,good⟩,unique i same,unique z rfl⟩

/-- In a failed word, every coordinate and one fixed reference coordinate
agree with a single row's obstruction. The row may depend on the coordinate. -/
theorem Almost.pairs (h : Almost q p L) (bad : ¬ Extends L x) :
    ∃ z, ∀ i, ∃ b y, Fault L b y ∧ y i = x i ∧ y z = x z := by
  by_cases clear : Clear L x
  · obtain ⟨z,out⟩ := Almost.empty_column p q L x
    refine ⟨z,?_⟩
    intro i
    obtain ⟨b,core,same⟩ := h.pair bad (h.many clear bad) out i
    exact ⟨b,h.fault_pair core same⟩
  unfold Clear at clear
  push Not at clear
  obtain ⟨b,W,size,eq⟩ := clear
  exact ⟨0,fun _ => ⟨b,x,⟨W,size,eq⟩,rfl,rfl⟩⟩

/-- Only the interior determines the marks. One test works for every port word. -/
theorem Almost.uniform (h : Almost q p L) :
    ∃ (r : ℕ) (E : Col n → Finset ℕ), 1 ≤ r ∧ r ≤ n+1 ∧
      (∀ i, (E i).card + r ≤ n+1) ∧
      ∀ y : Word n, r ≤ (names E y).card → Extends L y := by
  obtain ⟨a,mark⟩ := h.marks
  let r := n+1-(marked L).card
  let E := fun i => (marked L).image (fun b => a b i)
  have le : (marked L).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have pos : 1 ≤ r := by unfold r; omega
  refine ⟨r,E,pos,Nat.sub_le _ _,?_,?_⟩
  · intro i
    have cap : (E i).card ≤ (marked L).card := card_image_le
    unfold r
    omega
  intro y big
  by_contra bad
  obtain ⟨z,pairs⟩ := h.pairs bad
  have unmarked (i : Col n) (mi : y i ∉ E i) :
      y i = y z ∧ (marked L).card < n := by
    obtain ⟨b,v,f,vi,vz⟩ := pairs i
    by_cases k : Constant L b
    · have diff : b ∉ marked L := fun m => (mem_filter.mp m).2.1 k
      have sub : marked L ⊂ univ := ⟨subset_univ _,fun rev => diff (rev (mem_univ _))⟩
      have lt := card_lt_card sub
      rw [card_univ,Fintype.card_fin] at lt
      exact ⟨vi.symm.trans ((h.constant_fault k f i z).trans vz),lt⟩
    have m : b ∈ marked L := mem_filter.mpr ⟨mem_univ _,k,v,f⟩
    have eq := mark b m v f
    exact (mi (mem_image.mpr ⟨b,m,(congrFun eq.symm i).trans vi⟩)).elim
  obtain ⟨v,mv⟩ := card_pos.mp (pos.trans big)
  obtain ⟨i,mi,_⟩ := mem_image.mp mv
  have lt := (unmarked i (mem_filter.mp mi).2).2
  have low : (names E y).card ≤ 1 := by
    apply card_le_one.mpr
    intro u mu w mw
    obtain ⟨s,ms,rfl⟩ := mem_image.mp mu
    obtain ⟨t,mt,rfl⟩ := mem_image.mp mw
    exact (unmarked s (mem_filter.mp ms).2).1.trans (unmarked t (mem_filter.mp mt).2).1.symm
  unfold r at big
  omega

#print axioms Almost.pairs
#print axioms Almost.uniform

variable {I D E V : Type} [Fintype I] [Fintype D] [Fintype E]

/-- Shrink the entire rectangle, preserving the true port lists. -/
theorem Almost.strict (h : Almost q p L) (hn : 1 ≤ n)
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
  obtain ⟨r,F,_,rb,room,solve⟩ := h.uniform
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

variable {g : E → Sym2 V} {s : E → ℕ}

/-- Apply the reduction in an arbitrary edge-indexed graph. -/
theorem Almost.embedded (h : Almost q p L) (hn : 1 ≤ n)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card E))
    (A : E → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e := by
  have sm : LECC.Ports.Smaller (n+1) (Fintype.card H.Split) := by
    rw [H.cardinal]
    exact smaller
  apply H.back ord bd nl A
  exact h.strict hn H.outer (fun d => nl d.val) H.other H.slot
    (H.slots_injective ord bd) sm (s ∘ H.relabel) (H.ordinary ord bd nl)
    (fun j => bd (H.relabel j)) (fun d => A d.val) (fun a => A a.val)
    (A ∘ H.pick) (fun d => sz d.val) (fun a => sz a.val) inc


def DenseRow (L : Lists n) (b : Row n) : Prop :=
  ∀ i, ∃ r, b ≠ r ∧ ¬ Disjoint (L (b,i)) (L (r,i))

/-- Every choice of sublists in every such copy has at least two distinct
rows with no cell disjoint from every other list in its column. -/
theorem two_rows_of_failure (hn : 1 ≤ n)
    (H : U3DiffSDR.Embed.Copy (n+1) g)
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < n+1)
    (nl : ∀ e, ¬(g e).IsDiag) (smaller : LECC.Ports.Smaller (n+1) (Fintype.card E))
    (A : E → Finset ℕ) (sz : ∀ e, n+1 ≤ (A e).card)
    (bad : ¬ ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ A e)
    (size : ∀ t, (L t).card = n+1) (inc : ∀ t, L t ⊆ A (H.pick t)) :
    ∃ b t, b ≠ t ∧ DenseRow L b ∧ DenseRow L t := by
  have find (q : Row n) : ∃ b, b ≠ q ∧ DenseRow L b := by
    by_contra! no
    have every (r : Row n) : ∃ i, r ≠ q → ∀ t, r ≠ t →
        Disjoint (L (r,i)) (L (t,i)) := by
      by_cases eq : r = q
      · exact ⟨0,fun diff => (diff eq).elim⟩
      have miss := no r eq
      unfold DenseRow at miss
      push Not at miss
      obtain ⟨i,yes⟩ := miss
      exact ⟨i,fun _ => yes⟩
    choose p good using every
    have h : Almost q p L := ⟨size,good⟩
    exact bad (h.embedded hn H ord bd nl smaller A sz inc)
  obtain ⟨b,_,db⟩ := find ⟨0,hn⟩
  obtain ⟨t,ne,dt⟩ := find b
  exact ⟨b,t,ne.symm,db,dt⟩

#print axioms Almost.strict
#print axioms Almost.embedded
#print axioms two_rows_of_failure
end U3DiffPrivate
end
