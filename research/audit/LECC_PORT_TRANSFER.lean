import Mathlib.Combinatorics.Hall.Finite
import LECC_STAR_PORTS

/-!
# Static port transfer for list edge colouring

A row in this file is a single vertex with one edge to each column.
The first lifting result assumes a separate extension theorem for the
remaining rows. It calls LECC.Ports.strict on one smaller graph.
The remaining sections prove the simultaneous bank switch and the
single-bundle request theorem directly from the smaller-graph hypothesis.
-/

open Finset LECC.Ports LECC.General
open scoped Classical

namespace LECC.PortTransfer

variable {I : Type} [Fintype I] {k : ℕ} {A P : I → Finset ℕ} {x a : I → ℕ}

def SDR (A : I → Finset ℕ) (x y : I → ℕ) : Prop :=
  Function.Injective y ∧ ∀ i, y i ∈ A i ∧ y i ≠ x i

/-- For some position h the other positions have distinct colours, and
the special row avoids the colour at h entirely. -/
def Ready (x y : I → ℕ) : Prop :=
  Function.Injective x ∨ ∃ h, (∀ i j, i ≠ h → j ≠ h → x i = x j → i = j) ∧
    ∀ i, y i ≠ x h

omit [Fintype I] in
private theorem eraseBound (T : Finset ℕ) (c : ℕ) :
    T.card - 1 ≤ (T.erase c).card := by
  by_cases hc : c ∈ T
  · rw [card_erase_of_mem hc]
  rw [erase_eq_of_notMem hc]
  omega

/-- Hall failure is exactly the common core obstruction in the forward
direction used here. -/
theorem commonCore (count : Fintype.card I = k) (size : ∀ i, (A i).card = k)
    (no : ¬ ∃ y, SDR A x y) :
    ∃ W : Finset ℕ, W.card = k - 1 ∧ ∀ i, x i ∉ W ∧ A i = insert (x i) W := by
  let T := fun i => (A i).erase (x i)
  have fail : ¬ ∀ D : Finset I, D.card ≤ (D.biUnion T).card := by
    intro hall
    obtain ⟨y,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
    exact no ⟨y,inj,fun i => (mem_erase.mp (mem i)).symm⟩
  obtain ⟨D,bad⟩ := not_forall.mp fail
  have lt := Nat.lt_of_not_ge bad
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt lt)
  have lb (i : I) : k - 1 ≤ (T i).card := by
    rw [← size i]
    exact eraseBound _ _
  have lo := (lb j).trans (card_le_card (subset_biUnion_of_mem T hj))
  have hi := card_le_univ D
  have eq : D = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  refine ⟨D.biUnion T,by omega,fun i => ?_⟩
  have sub := subset_biUnion_of_mem T (show i ∈ D by rw [eq]; exact mem_univ _)
  have same : T i = D.biUnion T := eq_of_subset_of_card_le sub (by have := lb i; omega)
  have hx : x i ∈ A i := by
    by_contra hx
    have full : T i = A i := erase_eq_of_notMem hx
    have big := card_le_card sub
    rw [full,size] at big
    omega
  rw [← same]
  exact ⟨notMem_erase _ _,(insert_erase hx).symm⟩

private theorem almostAll (count : Fintype.card I = k) (hk : 3 ≤ k)
    {S : I → Finset ℕ} (hit : k - 1 ≤ score S x) :
    ∃ h, (∀ i, i ≠ h → x i ∈ S i) ∧
      ∀ i j, i ≠ h → j ≠ h → x i = x j → i = j := by
  let D := univ.filter fun i => x i ∈ S i
  change k - 1 ≤ (D.image x).card at hit
  have select (h : I) (inD : univ.erase h ⊆ D)
      (high : k - 1 ≤ ((univ.erase h).image x).card) :
      (∀ i, i ≠ h → x i ∈ S i) ∧
      ∀ i j, i ≠ h → j ≠ h → x i = x j → i = j := by
    have inj : Set.InjOn x (↑(univ.erase h) : Set I) := by
      apply card_image_iff.mp
      exact Nat.le_antisymm card_image_le (by rw [card_erase_of_mem (mem_univ _),card_univ,count]; exact high)
    have mem (i) (hi : i ≠ h) : i ∈ univ.erase h := mem_erase.mpr ⟨hi,mem_univ _⟩
    exact ⟨fun i hi => (mem_filter.mp (inD (mem i hi))).2,
      fun i j hi hj eq => inj (mem i hi) (mem j hj) eq⟩
  by_cases all : D = univ
  · rw [all] at hit
    by_cases hx : Function.Injective x
    · obtain ⟨h,_⟩ := card_pos.mp (show 0 < (univ : Finset I).card by rw [card_univ,count]; omega)
      exact ⟨h,fun i _ => (mem_filter.mp (show i ∈ D by rw [all]; exact mem_univ _)).2,
        fun _ _ _ _ e => hx e⟩
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨h,j,eq,ne⟩ := hx
    have sub : univ.image x ⊆ (univ.erase h).image x := by
      intro t ht
      obtain ⟨i,mi,rfl⟩ := mem_image.mp ht
      by_cases e : i = h
      · subst i
        exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ _⟩,eq.symm⟩
      exact mem_image.mpr ⟨i,mem_erase.mpr ⟨e,mi⟩,rfl⟩
    exact ⟨h,select h (by rw [all]; exact subset_univ _) (hit.trans (card_le_card sub))⟩
  obtain ⟨h,_,miss⟩ := exists_mem_notMem_of_card_lt_card (show D.card < (univ : Finset I).card by
    rw [card_univ]; exact (card_lt_iff_ne_univ _).mpr all)
  have sub : D ⊆ univ.erase h := fun i hi =>
    mem_erase.mpr ⟨fun e => miss (e ▸ hi),mem_univ _⟩
  have eq : D = univ.erase h := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_univ _),card_univ,count]; exact hit.trans card_image_le)
  exact ⟨h,select h eq.ge (eq ▸ hit)⟩

/-- In the exceptional family the distinct private entries fill the row.
Only the one private entry, if any, equal to x h needs a repair. -/
theorem privateRepair (count : Fintype.card I = k) (hk : 3 ≤ k)
    {W : Finset ℕ} (sz : W.card = k - 1) (inj : Function.Injective a)
    (data : ∀ i, a i ∉ W ∧ A i = insert (a i) W)
    {S : I → Finset ℕ} (avoid : ∀ i, a i ∉ S i)
    (hit : k - 1 ≤ score S x) : ∃ y, SDR A x y ∧ Ready x y := by
  obtain ⟨h,ok,diff⟩ := almostAll count hk hit
  have good (i) (ne : a i ≠ x h) : a i ∈ A i ∧ a i ≠ x i := by
    refine ⟨by rw [(data i).2]; exact mem_insert_self ..,?_⟩
    by_cases eq : i = h
    · rw [eq] at ne ⊢; exact ne
    exact fun e => avoid i (e.symm ▸ ok i eq)
  by_cases coll : ∃ j, a j = x h
  · obtain ⟨j,eq⟩ := coll
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (W.erase (x j)).card by
      have := eraseBound W (x j); omega)
    obtain ⟨nt,tw⟩ := mem_erase.mp mt
    have other (i : I) (hi : i ≠ j) : a i ≠ x h := fun e => hi (inj (e.trans eq.symm))
    let y := Function.update a j t
    have yn (i) (hi : i ≠ j) : y i = a i := Function.update_of_ne hi ..
    have yj : y j = t := Function.update_self ..
    refine ⟨y,⟨?_,?_⟩,Or.inr ⟨h,diff,?_⟩⟩
    · intro i l e
      by_cases hi : i = j
      · subst i
        by_contra hl
        rw [yj,yn l (Ne.symm hl)] at e
        exact (data l).1 (e ▸ tw)
      by_cases hl : l = j
      · subst l
        rw [yj,yn i hi] at e
        exact False.elim ((data i).1 (e.symm ▸ tw))
      rw [yn i hi,yn l hl] at e
      exact inj e
    · intro i
      by_cases hi : i = j
      · subst i; rw [yj,(data j).2]; exact ⟨mem_insert_of_mem tw,nt⟩
      rw [yn i hi]; exact good i (other i hi)
    intro i
    by_cases hi : i = j
    · subst i; rw [yj,← eq]; exact fun e => (data j).1 (e ▸ tw)
    rw [yn i hi]; exact other i hi
  have all (i : I) : a i ≠ x h := fun e => coll ⟨i,e⟩
  exact ⟨a,⟨inj,fun i => good i (all i)⟩,Or.inr ⟨h,diff,all⟩⟩

/-- Choose a threshold and all sublists before seeing the outside solution. -/
theorem chooseThreshold (count : Fintype.card I = k) (hk : 3 ≤ k)
    (size : ∀ i, (A i).card = k) (ports : ∀ i, k ≤ (P i).card) :
    ∃ (r : ℕ) (S : I → Finset ℕ), (r = k ∨ r = k - 1) ∧
      (∀ i, S i ⊆ P i) ∧ (∀ i, r ≤ (S i).card) ∧
      ∀ x, r ≤ score S x → ∃ y, SDR A x y ∧ Ready x y := by
  by_cases bad : ∃ a : I → ℕ, Function.Injective a ∧ ¬ ∃ y, SDR A a y
  · obtain ⟨a,inj,no⟩ := bad
    obtain ⟨W,sz,data⟩ := commonCore count size no
    refine ⟨k-1,fun i => (P i).erase (a i),Or.inr rfl,fun _ => erase_subset ..,?_,
      fun _ hit => privateRepair (S := fun i => (P i).erase (a i)) count hk sz inj data
        (fun _ => notMem_erase _ _) hit⟩
    intro i
    exact (Nat.sub_le_sub_right (ports i) 1).trans (eraseBound _ _)
  refine ⟨k,P,Or.inl rfl,fun _ => Finset.Subset.refl _,ports,?_⟩
  intro x hit
  have inj : Function.Injective x := by
    have sub : (univ.filter fun i => x i ∈ P i).image x ⊆ univ.image x :=
      image_subset_image (filter_subset ..)
    have hi : k ≤ (univ.image x).card := hit.trans (card_le_card sub)
    have eq : (univ.image x).card = (univ : Finset I).card :=
      Nat.le_antisymm card_image_le (by rw [card_univ,count]; exact hi)
    exact fun i j e => (card_image_iff.mp eq) (mem_univ i) (mem_univ j) e
  obtain ⟨y,sd⟩ := Classical.byContradiction fun no => bad ⟨x,inj,no⟩
  exact ⟨y,sd,Or.inl inj⟩

/-- The graph-level step leaves the extension of the remaining rows explicit.
In particular, this is not a proof of the full conjecture. -/
theorem strictWithRow {V W E D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W}
    {L : E → Finset ℕ} {J : D → Finset ℕ}
    (count : Fintype.card I = k) (hk : 3 ≤ k)
    (size : ∀ i, (A i).card = k)
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : (E ⊕ I) ⊕ D → ℕ} (hr : Proper (join g o h w) s) (bd : ∀ e, s e < k)
    (inj : Function.Injective fun i => s (.inl (.inr i)))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (finish : ∀ x y, (∀ i, x i ∈ P i) → SDR A x y → Ready x y →
      ∃ z : D → ℕ, Fits h w x z ∧ ∀ d, z d ∈ J d) :
    ∃ c, Proper (join g o h w) c ∧
      ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨r,S,rr,sub,sz,ok⟩ := chooseThreshold count hk size ports
  have inside : Extends h w P J S r := by
    intro x xp hit
    obtain ⟨y,sd,avail⟩ := ok x hit
    exact finish x y xp sd avail
  apply LECC.Ports.strict smaller nl hr bd inj large ports inside sub
  · omega
  intro i
  have := sz i
  omega

#print axioms commonCore
#print axioms privateRepair
#print axioms chooseThreshold
#print axioms strictWithRow

section Simultaneous

variable {V W B E D : Type}
variable {g : E → Sym2 V} {o : I → V} {h : D → Sym2 W} {w : I → W} {group : I → B}

/-- Contract only the internal pieces. Each group of ports has its own centre. -/
def centres (g : E → Sym2 V) (o : I → V) (group : I → B) : E ⊕ I → Sym2 (V ⊕ B)
  | .inl e => (g e).map Sum.inl
  | .inr i => s(Sum.inl (o i),Sum.inr (group i))

omit [Fintype I] in
theorem properCentres {c : E ⊕ I → ℕ} :
    Proper (centres g o group) c ↔ Safe g o c ∧
      ∀ i j, i ≠ j → group i = group j → c (.inr i) ≠ c (.inr j) := by
  have mem (v : V) (e : E ⊕ I) :
      Sum.inl v ∈ centres g o group e ↔ atOuter g o v e := by
    cases e <;> simp [centres,atOuter,Sym2.mem_map]
  constructor
  · intro hc
    refine ⟨fun v e f he hf ne => hc e f ⟨ne,Sum.inl v,(mem ..).mpr he,(mem ..).mpr hf⟩,?_⟩
    intro i j ne eq
    exact hc _ _ ⟨fun e => ne (Sum.inr.inj e),Sum.inr (group i),
      by simp [centres],by simp [centres,eq]⟩
  rintro ⟨sf,inside⟩ e f ⟨ne,v,he,hf⟩
  cases v with
  | inl v => exact sf v e f ((mem ..).mp he) ((mem ..).mp hf) ne
  | inr b =>
    cases e <;> cases f <;> simp [centres,Sym2.mem_map] at he hf
    exact inside _ _ (fun eq => ne (congrArg Sum.inr eq)) (he.symm.trans hf)

omit [Fintype I] in
/-- The cut may contain undeleted edges, provided that the permutation fixes
their ordinary colours. All ends in the same group lie on opposite banks and
have the same old ordinary colour, which the permutation moves. -/
theorem switchBank {s : E ⊕ I → ℕ} (safe : Safe g o s) (bd : ∀ e, s e < k)
    (side : V → Prop) (σ : ℕ ≃ ℕ) (lim : ∀ a, a < k → σ a < k)
    (cross : ∀ e v v', v ∈ g e → v' ∈ g e → side v → ¬side v' →
      σ (s (.inl e)) = s (.inl e))
    (move : ∀ i j, i ≠ j → group i = group j →
      (side (o i) ↔ ¬side (o j)) ∧ s (.inr i) = s (.inr j) ∧
      σ (s (.inr i)) ≠ s (.inr i)) :
    ∃ b, Proper (centres g o group) b ∧ ∀ e, b e < k := by
  let b := fun e => if ∃ v, atOuter g o v e ∧ side v then σ (s e) else s e
  have atv (v : V) (e : E ⊕ I) (inc : atOuter g o v e) :
      b e = if side v then σ (s e) else s e := by
    by_cases hs : side v
    · exact (ite_eq_left (show ∃ u, atOuter g o u e ∧ side u from ⟨v,inc,hs⟩)).trans
        (ite_eq_left hs).symm
    rw [ite_eq_right hs]
    unfold b
    split
    next hsome =>
      obtain ⟨u,mu,su⟩ := hsome
      cases e with
      | inl e => exact cross e u v mu inc su hs
      | inr i =>
        change u = o i at mu
        change v = o i at inc
        exact False.elim (hs ((mu.trans inc.symm) ▸ su))
    next => rfl
  refine ⟨b,properCentres.mpr ⟨?_,?_⟩,?_⟩
  · intro v e f he hf ne
    rw [atv v e he,atv v f hf]
    split
    · exact fun eq => safe v e f he hf ne (σ.injective eq)
    exact safe v e f he hf ne
  · intro i j ne eq
    obtain ⟨opp,same,moved⟩ := move i j ne eq
    rw [atv (o i) (.inr i) rfl,atv (o j) (.inr j) rfl,← same]
    by_cases hj : side (o j)
    · rw [ite_eq_right (fun hi => (opp.mp hi) hj),ite_eq_left hj]; exact moved.symm
    rw [ite_eq_left (opp.mpr hj),ite_eq_right hj]; exact moved
  intro e
  unfold b
  split
  · exact lim _ (bd e)
  exact bd e

/-- Section 8.2. The inner hypothesis is joint and word-wise. It is met by
disjoint pieces which each allow every pair of distinct colours. -/
theorem strictCut [Fintype E] [Fintype D] [Nonempty D]
    {L : E → Finset ℕ} {J : D → Finset ℕ}
    (smaller : Smaller k (Fintype.card ((E ⊕ I) ⊕ D)))
    (nl : ∀ e, ¬(g e).IsDiag)
    {s : E ⊕ I → ℕ} (sf : Safe g o s) (bd : ∀ e, s e < k)
    (side : V → Prop) (σ : ℕ ≃ ℕ) (lim : ∀ a, a < k → σ a < k)
    (cross : ∀ e v v', v ∈ g e → v' ∈ g e → side v → ¬side v' →
      σ (s (.inl e)) = s (.inl e))
    (move : ∀ i j, i ≠ j → group i = group j →
      (side (o i) ↔ ¬side (o j)) ∧ s (.inr i) = s (.inr j) ∧
      σ (s (.inr i)) ≠ s (.inr i))
    (large : ∀ e, k ≤ (L e).card) (ports : ∀ i, k ≤ (P i).card)
    (extend : ∀ x : I → ℕ, (∀ i, x i ∈ P i) →
      (∀ i j, i ≠ j → group i = group j → x i ≠ x j) →
      ∃ y : D → ℕ, Fits h w x y ∧ ∀ d, y d ∈ J d) :
    ∃ c, Proper (join g o h w) c ∧ ∀ e, c e ∈ Sum.elim (Sum.elim L P) J e := by
  obtain ⟨b,good,small⟩ := switchBank sf bd side σ lim cross move
  have no : ∀ e, ¬(centres g o group e).IsDiag := by
    rintro (e|i)
    · exact fun eq => nl e ((Sym2.isDiag_map (Sum.inl_injective : Function.Injective
        (Sum.inl : V → V ⊕ B))).mp eq)
    simp [centres]
  have few : Fintype.card (E ⊕ I) < Fintype.card ((E ⊕ I) ⊕ D) := by
    rw [Fintype.card_sum (α := E ⊕ I)]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  have long : ∀ e, k ≤ (Sum.elim L P e).card := by
    rintro (e|i)
    · exact large e
    exact ports i
  obtain ⟨a,ha,listed⟩ := smaller _ _ few _ no _ good small _ long
  obtain ⟨out,sep⟩ := properCentres.mp ha
  obtain ⟨y,fit,mem⟩ := extend (fun i => a (.inr i)) (fun i => listed (.inr i)) sep
  refine ⟨Sum.elim a y,properJoin out fit,?_⟩
  rintro (e|d)
  · exact listed e
  exact mem d

#print axioms switchBank
#print axioms strictCut
end Simultaneous


section Bundle

variable {V E : Type} {g : E → Sym2 V} {u v : V} {L : E → Finset ℕ}
  {s : E → ℕ} {m j : ℕ}

def Free (g : E → Sym2 V) (c : E → ℕ) (u : V) (x : ℕ) : Prop :=
  ∀ e, u ∈ g e → c e ≠ x

/-- A real auxiliary graph: two new vertices, two port edges and k-1
parallel edges. Equal ordinary rows are required only at these two ports. -/
theorem oneBundle [Fintype E] (smaller : Smaller k m)
    (room : Fintype.card E + k + 1 < m)
    (nl : ∀ e, ¬(g e).IsDiag) (ordinary : Proper g s) (lim : ∀ e, s e < k)
    (ne : u ≠ v) (hj : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (len : ∀ e, k ≤ (L e).card)
    {P Q W : Finset ℕ} (p : P.card = k) (q : Q.card = k) (w : W.card = k) :
    ∃ (c : E → ℕ) (x y : ℕ), Proper g c ∧ (∀ e, c e ∈ L e) ∧
      x ∈ P ∧ y ∈ Q ∧ Free g c u x ∧ Free g c v y ∧ (x ∈ W → y ∈ W → x = y) := by
  let Z := (range k).erase j
  have cz : Z.card = k - 1 := by
    rw [show Z = (range k).erase j from rfl,card_erase_of_mem (mem_range.mpr hj),card_range]
  let o : Bool → V := fun i => if i then v else u
  let h : ↥Z → Sym2 Bool := fun _ => s(false,true)
  let T : Bool → Finset ℕ := fun i => if i then Q else P
  let a : E ⊕ Bool → ℕ := Sum.elim s (fun _ => j)
  have safe : Safe g o a := by
    rintro r (e|i) (f|l) he hf diff
    · exact ordinary e f ⟨fun eq => diff (congrArg Sum.inl eq),r,he,hf⟩
    · change r = o l at hf
      subst r
      cases l
      · exact mu e he
      exact mv e he
    · change r = o i at he
      subst r
      cases i
      · exact Ne.symm (mu f hf)
      exact Ne.symm (mv f hf)
    change r = o i at he
    change r = o l at hf
    have eq := he.symm.trans hf
    cases i <;> cases l <;> simp [o,ne,Ne.symm ne] at eq diff
  have fit : Fits h id (fun _ => j) (fun d => d.val) := by
    refine ⟨fun d f adj eq => adj.1 (Subtype.ext eq),
      fun _ _ diff eq => False.elim (diff eq),?_⟩
    exact fun _ d _ => Ne.symm (mem_erase.mp d.property).1
  have loop : ∀ e, ¬(join g o h id e).IsDiag := by
    rintro ((e|i)|d)
    · exact fun eq => nl e ((Sym2.isDiag_map (Sum.inl_injective : Function.Injective
        (Sum.inl : V → V ⊕ Bool))).mp eq)
    · simp [join]
    simp [join,h]
  have fewer : Fintype.card ((E ⊕ Bool) ⊕ ↥Z) < m := by
    simp only [Fintype.card_sum,Fintype.card_bool,Fintype.card_coe,cz]
    omega
  have bd : ∀ e, (Sum.elim a (fun d : ↥Z => d.val)) e < k := by
    rintro ((e|i)|d)
    · exact lim e
    · exact hj
    exact mem_range.mp (mem_erase.mp d.property).2
  have large : ∀ e, k ≤ (Sum.elim (Sum.elim L T) (fun _ : ↥Z => W) e).card := by
    rintro ((e|i)|d)
    · exact len e
    · cases i
      · exact p.ge
      exact q.ge
    exact w.ge
  have ord : Proper (join g o h id) (Sum.elim a fun d : ↥Z => d.val) :=
    properJoin safe fit
  obtain ⟨b,good,lis⟩ := smaller _ _ fewer _ loop _ ord bd _ large
  let x := b (.inl (.inr false))
  let y := b (.inl (.inr true))
  refine ⟨fun e => b (.inl (.inl e)),x,y,?_,fun e => lis (.inl (.inl e)),
    lis (.inl (.inr false)),lis (.inl (.inr true)),?_,?_,?_⟩
  · rintro e f ⟨ef,r,he,hf⟩
    exact good _ _ ⟨fun eq => ef (Sum.inl.inj (Sum.inl.inj eq)),Sum.inl r,
      (memJoin ..).mpr he,(memJoin ..).mpr hf⟩
  · intro e he
    exact good _ _ ⟨by simp,Sum.inl u,(memJoin ..).mpr he,(memJoin ..).mpr rfl⟩
  · intro e he
    exact good _ _ ⟨by simp,Sum.inl v,(memJoin ..).mpr he,(memJoin ..).mpr rfl⟩
  intro hx hy
  by_contra diff
  let f := fun d : ↥Z => b (.inr d)
  have inj : Function.Injective f := by
    intro d e eq
    by_contra dne
    exact good (.inr d) (.inr e)
      ⟨fun z => dne (Sum.inr.inj z),Sum.inr false,by simp [join,h],by simp [join,h]⟩ eq
  have sub : univ.image f ⊆ (W.erase x).erase y := by
    intro r hr
    obtain ⟨d,_,rfl⟩ := mem_image.mp hr
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,lis (.inr d)⟩⟩
    · exact good (.inr d) (.inl (.inr true))
        ⟨by simp,Sum.inr true,by simp [join,h],by simp [join]⟩
    exact good (.inr d) (.inl (.inr false))
      ⟨by simp,Sum.inr false,by simp [join,h],by simp [join]⟩
  have yx : y ∈ W.erase x := mem_erase.mpr ⟨Ne.symm diff,hy⟩
  have lower := card_pos.mpr (show (W.erase x).Nonempty from ⟨y,yx⟩)
  rw [card_erase_of_mem hx,w] at lower
  have cnt := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,cz,
    card_erase_of_mem (mem_erase.mpr ⟨Ne.symm diff,hy⟩),card_erase_of_mem hx,w] at cnt
  omega

#print axioms oneBundle


private theorem fresh (S : Finset ℕ) (r : ℕ) :
    ∃ T : Finset ℕ, T.card = r ∧ Disjoint S T := by
  obtain ⟨T,h,d⟩ := fillers (fun _ : Unit => S) r
  exact ⟨T,h,d ()⟩

/-- A disjunction of k requests. A and B are allowed to intersect. -/
theorem requests [Fintype E] (smaller : Smaller k m)
    (room : Fintype.card E + k + 1 < m)
    (nl : ∀ e, ¬(g e).IsDiag) (ordinary : Proper g s) (lim : ∀ e, s e < k)
    (ne : u ≠ v) (hj : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (len : ∀ e, k ≤ (L e).card)
    {A B D : Finset ℕ} (ad : Disjoint A D) (bd : Disjoint B D)
    (total : A.card + B.card + D.card = k) :
    ∃ c, Proper g c ∧ (∀ e, c e ∈ L e) ∧
     ((∃ x ∈ A, Free g c u x) ∨ (∃ y ∈ B, Free g c v y) ∨
      ∃ z ∈ D, Free g c u z ∧ Free g c v z) := by
  obtain ⟨X,hx,dx⟩ := fresh (B ∪ D) A.card
  obtain ⟨Y,hy,dy⟩ := fresh ((A ∪ D) ∪ (D ∪ X)) B.card
  have hdy := disjoint_union_left.mp dy
  have dX := (disjoint_union_left.mp dx).2
  have e : Disjoint X Y := (disjoint_union_left.mp hdy.2).2
  have p : ((A ∪ D) ∪ Y).card = k := by
    rw [card_union_of_disjoint hdy.1,card_union_of_disjoint ad,hy]; omega
  have q : ((B ∪ D) ∪ X).card = k := by
    rw [card_union_of_disjoint dx,card_union_of_disjoint bd,hx]; omega
  have w : ((D ∪ X) ∪ Y).card = k := by
    rw [card_union_of_disjoint hdy.2,card_union_of_disjoint dX,hy,hx]; omega
  obtain ⟨c,x,y,hc,lc,mx,my,fx,fy,eq⟩ :=
    oneBundle smaller room nl ordinary lim ne hj mu mv len p q w
  refine ⟨c,hc,lc,?_⟩
  by_cases ax : x ∈ A
  · exact Or.inl ⟨x,ax,fx⟩
  by_cases by' : y ∈ B
  · exact Or.inr (Or.inl ⟨y,by',fy⟩)
  have xp : x ∈ D ∨ x ∈ Y := by
    rcases mem_union.mp mx with t|t
    · exact Or.inl ((mem_union.mp t).resolve_left ax)
    exact Or.inr t
  have yp : y ∈ D ∨ y ∈ X := by
    rcases mem_union.mp my with t|t
    · exact Or.inl ((mem_union.mp t).resolve_left by')
    exact Or.inr t
  have same := eq (Or.elim xp (fun h => mem_union_left _ (mem_union_left _ h))
    (fun h => mem_union_right _ h)) (mem_union_left _ (mem_union.mpr yp))
  subst y
  exact Or.inr (Or.inr ⟨x,xp.resolve_right (fun t =>
    disjoint_left.mp e (yp.resolve_left (fun d => disjoint_left.mp hdy.2
      (mem_union_left _ d) t)) t),fx,fy⟩)

#print axioms requests

/-- F and G are sets of colours occupied at u and v respectively in all
solutions. Every colour in Z is occupied at u or v in every solution. -/
theorem occupiedBound [Fintype E] (smaller : Smaller k m)
    (room : Fintype.card E + k + 1 < m)
    (nl : ∀ e, ¬(g e).IsDiag) (ordinary : Proper g s) (lim : ∀ e, s e < k)
    (ne : u ≠ v) (hj : j < k) (mu : Free g s u j) (mv : Free g s v j)
    (len : ∀ e, k ≤ (L e).card)
    (F G Z : Finset ℕ) (sz : F ∪ G ⊆ Z)
    (occ : ∀ c, Proper g c → (∀ e, c e ∈ L e) →
      (∀ x ∈ F, ¬ Free g c u x) ∧ (∀ y ∈ G, ¬ Free g c v y) ∧
        (∀ z ∈ Z, ¬ (Free g c u z ∧ Free g c v z))) :
    Z.card + (F ∩ G).card < k := by
  by_contra! big
  have un := card_union_add_card_inter F G
  have diff := card_sdiff_add_card_eq_card sz
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq (show min F.card k ≤ F.card from min_le_left ..)
  obtain ⟨B,sb,cb⟩ := exists_subset_card_eq
    (show min G.card (k - A.card) ≤ G.card from min_le_left ..)
  obtain ⟨D,sd,cd⟩ := exists_subset_card_eq
    (show k - A.card - B.card ≤ (Z \ (F ∪ G)).card by omega)
  have ad : Disjoint A D := disjoint_left.mpr fun _ ma md =>
    (mem_sdiff.mp (sd md)).2 (mem_union_left _ (sa ma))
  have bd : Disjoint B D := disjoint_left.mpr fun _ mb md =>
    (mem_sdiff.mp (sd md)).2 (mem_union_right _ (sb mb))
  obtain ⟨c,pr,ls,one⟩ := requests smaller room nl ordinary lim ne hj mu mv len ad bd (by omega)
  obtain ⟨ou,ov,oz⟩ := occ c pr ls
  rcases one with ⟨x,ax,fx⟩|⟨y,by',fy⟩|⟨z,dz,both⟩
  · exact ou _ (sa ax) fx
  · exact ov _ (sb by') fy
  exact oz _ (mem_sdiff.mp (sd dz)).1 both

#print axioms occupiedBound
end Bundle
end LECC.PortTransfer
