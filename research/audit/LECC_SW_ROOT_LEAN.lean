import LECC_HOLE_RIMS
import LECC_SHORT_REDUCTION

/-!
# From a defective connected full-list obstruction to a least short star

Work in the original finite real-edge model, ignoring unused vertex labels.
The minimum ranges over all edge types, endpoint maps, roots and lists at
fixed k. It gives permissions on proper edge subsets even when they split.
-/

open LECC.General LECC.Hole Finset
open scoped Classical

namespace LECC.SWRoot
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {k n : ℕ} {p q : V} {T : Finset E} {e : E}

/-- Connectedness on the support. Every nontrivial cut of the real edges
has an incident pair across it. No finiteness of the unused labels is needed. -/
def Linked (g : E → Sym2 V) : Prop :=
  ∀ P : E → Prop, (∃ i, P i) → (∃ j, ¬ P j) →
    ∃ i j, P i ∧ ¬ P j ∧ Adj g i j

def subgraph (g : E → Sym2 V) (T : Finset E) (i : ↥T) := g i.val

/-- Extract a nonempty connected obstruction inside any failed restriction.
The two sides of a separating cut can use unrelated solutions. -/
theorem badPiece (no : ¬ Feasible g T L) :
    ∃ U ⊆ T, U.Nonempty ∧ Linked (subgraph g U) ∧ ¬ Feasible g U L := by
  let B := T.powerset.filter fun U => ¬ Feasible g U L
  obtain ⟨U,hu,low⟩ := exists_min_image B card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩⟩
  obtain ⟨sub,fail⟩ := mem_filter.mp hu
  have ut := mem_powerset.mp sub
  have pos : U.Nonempty := by
    by_contra h
    exact fail ⟨fun _ => 0,fun i hi => (h ⟨i,hi⟩).elim,
      fun i hi => (h ⟨i,hi⟩).elim⟩
  have solve (A : Finset E) (ha : A ⊆ U) (i) (hi : i ∈ U) (out : i ∉ A) :
      Feasible g A L := by
    by_contra h
    have lt := card_lt_card (show A ⊂ U from ⟨ha,fun h' => out (h' hi)⟩)
    exact (not_le.mpr lt) (low A (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans ut),h⟩))
  refine ⟨U,ut,pos,?_,fail⟩
  rintro P ⟨a,pa⟩ ⟨b,pb⟩
  by_contra sep
  let R (i : E) := ∃ h : i ∈ U, P ⟨i,h⟩
  obtain ⟨c,hc⟩ := solve (U.filter R) (filter_subset _ _) b b.property
    (fun h => pb (mem_filter.mp h).2.choose_spec)
  obtain ⟨d,hd⟩ := solve (U.filter (fun i => ¬ R i)) (filter_subset _ _) a a.property
    (fun h => (mem_filter.mp h).2 ⟨a.property,pa⟩)
  have cross (i j : E) (hi : R i) (hj : j ∈ U) (nj : ¬ R j) (adj : Adj g i j) : False := by
    obtain ⟨ui,pi⟩ := hi
    exact sep ⟨⟨i,ui⟩,⟨j,hj⟩,pi,fun pj => nj ⟨hj,pj⟩,
      fun eq => adj.1 (congrArg Subtype.val eq),adj.2⟩
  apply fail
  refine ⟨fun i => if R i then c i else d i,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact hc.1 i (mem_filter.mpr ⟨hi,by assumption⟩)
    · exact hd.1 i (mem_filter.mpr ⟨hi,by assumption⟩)
  intro i hi j hj adj
  dsimp only
  by_cases ri : R i <;> by_cases rj : R j
  · rw [ite_eq_left ri,ite_eq_left rj]
    exact hc.2 i (mem_filter.mpr ⟨hi,ri⟩) j (mem_filter.mpr ⟨hj,rj⟩) adj
  · exact (cross i j ri hj rj adj).elim
  · exact (cross j i rj hi ri (LECC.Hole.flip adj)).elim
  rw [ite_eq_right ri,ite_eq_right rj]
  exact hd.2 i (mem_filter.mpr ⟨hi,ri⟩) j (mem_filter.mpr ⟨hj,rj⟩) adj

variable [Fintype E]

/-- The degree test agrees with the missing-row witness on real edges. -/
theorem degree_iff (ok : Proper g s) (bd : ∀ i, s i < k) (p : V) :
    (starAt g p).card < k ↔ ∃ j < k, ∀ i, p ∈ g i → s i ≠ j := by
  let A := (starAt g p).image s
  have size : A.card = (starAt g p).card := by
    apply card_image_of_injOn
    intro i hi f hf eq
    by_contra ne
    exact ok i f ⟨ne,p,(mem_filter.mp hi).2,(mem_filter.mp hf).2⟩ eq
  rw [← size]
  constructor
  · intro lt
    obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (range k).card by rwa [card_range])
    exact ⟨j,mem_range.mp hj,fun i pi eq =>
      out (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,pi⟩,eq⟩)⟩
  rintro ⟨j,hj,free⟩
  have sub : A ⊂ range k := by
    constructor
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (bd i)
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp (h (mem_range.mpr hj))
    exact free i (mem_filter.mp hi).2 eq
  exact (card_lt_card sub).trans_eq (card_range _)

/-- Exact connected positive-root version of the short-list problem. -/
structure Short (k : ℕ) (g : E → Sym2 V) (p : V) (L : E → Finset ℕ) : Prop where
  loopless : ∀ i, ¬(g i).IsDiag
  rows : ∃ t, Proper g t ∧ ∀ i, t i < k
  linked : Linked g
  positive : 0 < (starAt g p).card
  defect : (starAt g p).card < k
  sizes : ∀ i, (L i).card = if p ∈ g i then k-1 else k

def Below (k n : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E], Fintype.card E < n →
    ∀ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Short k g p L → Sol g L

structure Least (k : ℕ) (g : E → Sym2 V) (p : V) (L : E → Finset ℕ) : Prop
    extends Short k g p L where
  bad : ¬ Sol g L
  smaller : Below k (Fintype.card E)

/-- Reuse the existing k-copy argument in the direction that permits growth. -/
theorem below_of_target (h : TargetWithWitness) (k n : ℕ) : Below k n := by
  intro V E inst lt g p L H
  obtain ⟨t,ok,bd⟩ := H.rows
  exact (LECC.Ports.target_iff_short.mp h k n) V E lt g H.loopless t ok bd p
    ((degree_iff ok bd p).mp H.defect) L
    (fun i hi => by rw [H.sizes,ite_eq_left hi]) (fun i hi => by rw [H.sizes,ite_eq_right hi])

/-- Lower bounds can be trimmed independently, keeping the same root. -/
theorem Below.solve (sm : Below k n) (lt : Fintype.card E < n)
    (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (touch : ∃ i, p ∈ g i)
    (free : ∃ j < k, ∀ i, p ∈ g i → s i ≠ j)
    (sh : ∀ i, p ∈ g i → k-1 ≤ (L i).card)
    (lo : ∀ i, p ∉ g i → k ≤ (L i).card) : Sol g L := by
  have bound (i) : (if p ∈ g i then k-1 else k) ≤ (L i).card := by
    split
    · exact sh i (by assumption)
    · exact lo i (by assumption)
  choose A sub sz using fun i => exists_subset_card_eq (bound i)
  obtain ⟨i,hi⟩ := touch
  have H : Short k g p A :=
    ⟨nl,⟨s,ok,bd⟩,link,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,
      (degree_iff ok bd p).mpr free,sz⟩
  obtain ⟨c,pr,fit⟩ := sm V E lt g p A H
  exact ⟨c,pr,fun j => sub j (fit j)⟩

/-- The quantifiers inside the minimisation are over all graphs. -/
def Failure (k n : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype E), Fintype.card E = n ∧
    ∃ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Short k g p L ∧ ¬ Sol g L

def HasLeast (k cap : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype E), Fintype.card E ≤ cap ∧
    ∃ (g : E → Sym2 V) (p : V) (L : E → Finset ℕ), Least k g p L

theorem least_of_failure (h : Failure k n) : HasLeast k n := by
  have ex : ∃ m, Failure k m := ⟨n,h⟩
  obtain ⟨V,E,inst,sz,g,p,L,H,no⟩ := Nat.find_spec ex
  refine ⟨V,E,inst,sz.le.trans (Nat.find_min' ex h),g,p,L,H,no,?_⟩
  intro W D ft lt a v B X
  by_contra bad
  exact Nat.find_min ex (lt.trans_eq sz) ⟨W,D,ft,rfl,a,v,B,X,bad⟩

theorem least_of_not_below (h : ¬ Below k (n + 1)) : HasLeast k n := by
  by_contra impossible
  apply h
  intro V E ft le g p L H
  by_contra bad
  obtain ⟨W,D,inst,cap,a,q,B,Z⟩ := least_of_failure
    (show Failure k (Fintype.card E) from ⟨V,E,ft,rfl,g,p,L,H,bad⟩)
  exact impossible ⟨W,D,inst,cap.trans (Nat.le_of_lt_succ le),a,q,B,Z⟩

/-- Entry from a connected full-list counterexample with a genuine defect.
No minimality, fixed colour, or edge-criticality of the input is used. -/
theorem of_full_bad (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (pos : 0 < (starAt g p).card) (lt : (starAt g p).card < k)
    (sz : ∀ i, k ≤ (L i).card) (bad : ¬ Sol g L) : HasLeast k (Fintype.card E) := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  apply least_of_not_below
  intro sm
  exact bad (sm.solve (Nat.lt_succ_self _) nl ok bd link ⟨i,(mem_filter.mp hi).2⟩
    ((degree_iff ok bd p).mp lt) (fun j _ => (Nat.sub_le k 1).trans (sz j))
    (fun j _ => sz j))

#print axioms badPiece
#print axioms degree_iff
#print axioms below_of_target
#print axioms Below.solve
#print axioms least_of_failure
#print axioms least_of_not_below
#print axioms of_full_bad

/-- Transfer the bounded connected hypothesis to a proper edge subset.
Only retained edges may have short lists, all at p. The marked vertex may
be isolated. A bad piece avoiding p would have a cut endpoint with a free
row and full lists there. -/
theorem Below.restrict (sm : Below k (Fintype.card E))
    (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (link : Linked g) (lt : T.card < Fintype.card E)
    (free : ∃ j < k, ∀ i ∈ T, p ∈ g i → s i ≠ j)
    (sh : ∀ i ∈ T, p ∈ g i → k-1 ≤ (M i).card)
    (lo : ∀ i ∈ T, p ∉ g i → k ≤ (M i).card) : Feasible g T M := by
  by_contra no
  obtain ⟨U,ut,ne,conn,fail⟩ := badPiece no
  have small := (card_le_card ut).trans_lt lt
  have size : Fintype.card ↥U < Fintype.card E := by rwa [Fintype.card_coe]
  have pr : Proper (subgraph g U) (fun i => s i.val) := by
    intro i j a
    exact ok _ _ ⟨fun eq => a.1 (Subtype.ext eq),a.2⟩
  have solve (v : V) (touch : ∃ i ∈ U, v ∈ g i)
      (miss : ∃ j < k, ∀ i ∈ U, v ∈ g i → s i ≠ j)
      (short : ∀ i ∈ U, v ∈ g i → k-1 ≤ (M i).card)
      (full : ∀ i ∈ U, v ∉ g i → k ≤ (M i).card) : False := by
    obtain ⟨e',he',ve⟩ := touch
    obtain ⟨r,hr,away⟩ := miss
    obtain ⟨c,hc,mem⟩ := sm.solve (L := fun i : ↥U => M i.val) (p := v)
      size (fun i => nl i.val) pr (fun i => bd i.val) conn ⟨⟨e',he'⟩,ve⟩
      ⟨r,hr,fun i => away i.val i.property⟩
      (fun i => short i.val i.property) (fun i => full i.val i.property)
    apply fail
    let d (i : E) := if hi : i ∈ U then c ⟨i,hi⟩ else 0
    have eq (i : E) (hi : i ∈ U) : d i = c ⟨i,hi⟩ := dite_eq_left hi
    refine ⟨d,fun i hi => ?_,?_⟩
    · rw [eq i hi]
      exact mem _
    intro i hi j hj a
    rw [eq i hi,eq j hj]
    exact hc _ _ ⟨fun h => a.1 (congrArg Subtype.val h),a.2⟩
  by_cases touch : ∃ i ∈ U, p ∈ g i
  · obtain ⟨j,hj,away⟩ := free
    exact solve p touch ⟨j,hj,fun i hi => away i (ut hi)⟩
      (fun i hi => sh i (ut hi)) (fun i hi => lo i (ut hi))
  have full (i) (hi : i ∈ U) : k ≤ (M i).card :=
    lo i (ut hi) (fun pi => touch ⟨i,hi,pi⟩)
  have out : ∃ j, j ∉ U := by
    by_contra h
    exact ((card_lt_iff_ne_univ U).mp small) (eq_univ_of_forall fun i =>
      by_contra fun m => h ⟨i,m⟩)
  obtain ⟨a,b,ha,hb,_,v,va,vb⟩ := link (fun i => i ∈ U) ne out
  exact solve v ⟨a,ha,va⟩
    ⟨s b,bd b,fun i hi vi => ok i b ⟨fun h => hb (h ▸ hi),v,vi,vb⟩⟩
    (fun i hi _ => (Nat.sub_le k 1).trans (full i hi)) (fun i hi _ => full i hi)

/-- Any proper subset keeps its actual short lists, regardless of splitting. -/
theorem Least.restrict (H : Least k g p L) (lt : T.card < Fintype.card E) :
    Feasible g T L := by
  obtain ⟨t,ok,bd⟩ := H.rows
  obtain ⟨j,hj,away⟩ := (degree_iff ok bd p).mp H.defect
  exact H.smaller.restrict H.loopless ok bd H.linked lt (p := p)
    ⟨j,hj,fun i _ => away i⟩ (fun i _ pi => by rw [H.sizes,ite_eq_left pi])
    (fun i _ pi => by rw [H.sizes,ite_eq_right pi])

theorem Least.near (H : Least k g p L) (e : E) : ∃ c, Near g L e c :=
  H.restrict (T := univ.erase e) ((card_erase_lt_of_mem (mem_univ e)).trans_eq card_univ)

/-- The exterior is the original real edge set with the whole p-star removed. -/
def exterior (g : E → Sym2 V) (p : V) := univ \ starAt g p

theorem exterior_mem : e ∈ exterior g p ↔ p ∉ g e := by
  simp [exterior,starAt]

/-- A chosen neighbour can have a different forbidden colour on every
incident exterior edge. The witness is one colouring of the entire exterior. -/
theorem Least.avoid (H : Least k g p L) (pe : p ∈ g e) (qe : q ∈ g e)
    (ban : E → ℕ) :
    ∃ c, Valid g (exterior g p) L c ∧
      ∀ i ∈ exterior g p, q ∈ g i → c i ≠ ban i := by
  obtain ⟨t,ok,bd⟩ := H.rows
  let A := exterior g p
  let B (i) := if q ∈ g i then (L i).erase (ban i) else L i
  have out : e ∉ A := fun h => exterior_mem.mp h pe
  have lt : A.card < Fintype.card E := (card_lt_iff_ne_univ A).mpr
    fun eq => out (eq.symm ▸ mem_univ e)
  have free : ∃ j < k, ∀ i ∈ A, q ∈ g i → t i ≠ j :=
    ⟨t e,bd e,fun i hi qi => ok i e ⟨fun h => out (h ▸ hi),q,qi,qe⟩⟩
  have full (i) (hi : i ∈ A) : (L i).card = k := by
    rw [H.sizes,ite_eq_right (exterior_mem.mp hi)]
  have sh (i) (hi : i ∈ A) (qi : q ∈ g i) : k-1 ≤ (B i).card := by
    dsimp only [B]
    rw [ite_eq_left qi]
    by_cases h : ban i ∈ L i
    · rw [card_erase_of_mem h,full i hi]
    rw [erase_eq_of_notMem h,full i hi]
    exact Nat.sub_le _ _
  have lo (i) (hi : i ∈ A) (qi : q ∉ g i) : k ≤ (B i).card := by
    dsimp only [B]
    rw [ite_eq_right qi,full i hi]
  obtain ⟨c,fit,pr⟩ := H.smaller.restrict H.loopless ok bd H.linked lt free sh lo
  refine ⟨c,⟨?_,pr⟩,?_⟩
  · intro i hi
    have m := fit i hi
    by_cases qi : q ∈ g i
    · dsimp only [B] at m
      rw [ite_eq_left qi] at m
      exact (mem_erase.mp m).2
    simpa only [B,ite_eq_right qi] using m
  intro i hi qi
  have m := fit i hi
  dsimp only [B] at m
  rw [ite_eq_left qi] at m
  exact (mem_erase.mp m).1

#print axioms Below.restrict
#print axioms Least.restrict
#print axioms Least.near
#print axioms exterior_mem
#print axioms Least.avoid

/-- Any one prescribed arm colour is feasible together with the exterior.
No assertion is made about the other arms in that colouring. -/
theorem Least.arm (H : Least k g p L) (pe : p ∈ g e) {x : ℕ} (hx : x ∈ L e) :
    ∃ c, Valid g (insert e (exterior g p)) L c ∧ c e = x := by
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp pe
  have ve : v ∈ g e := by simp [ends]
  obtain ⟨c,valid,away⟩ := H.avoid pe ve (fun _ => x)
  have out : e ∉ exterior g p := fun h => exterior_mem.mp h pe
  have prev : Valid g ((insert e (exterior g p)).erase e) L c := by
    rwa [erase_insert out]
  refine ⟨_,prev.add hx ?_,Function.update_self ..⟩
  intro i hi
  obtain ⟨mem,ne,w,we,wi⟩ := nbrMem.mp hi
  have ext := (mem_insert.mp mem).resolve_left ne.symm
  rw [ends,Sym2.mem_iff] at we
  rcases we with rfl | rfl
  · exact (exterior_mem.mp ext wi).elim
  exact (away i ext wi).symm

theorem Least.two (H : Least k g p L) : 2 ≤ (starAt g p).card := by
  by_contra h
  have one := card_le_one.mp (show (starAt g p).card ≤ 1 by omega)
  obtain ⟨i,hi⟩ := card_pos.mp H.positive
  have pi := (mem_filter.mp hi).2
  have enough : 0 < (L i).card := by
    rw [H.sizes,ite_eq_left pi]
    have := H.positive
    have := H.defect
    omega
  obtain ⟨x,hx⟩ := card_pos.mp enough
  obtain ⟨c,valid,_⟩ := H.arm pi hx
  have all : insert i (exterior g p) = univ := by
    apply eq_univ_of_forall
    intro j
    by_cases pj : p ∈ g j
    · exact mem_insert.mpr (Or.inl (one j (mem_filter.mpr ⟨mem_univ _,pj⟩) i hi))
    exact mem_insert.mpr (Or.inr (exterior_mem.mpr pj))
  rw [all] at valid
  exact H.bad (sol_iff.mpr ⟨c,valid⟩)

/-- In every deletion solution at a root arm, at least k-d distinct
colours of that arm are blocked on exterior edges at its other endpoint. -/
theorem Least.exterior_load (H : Least k g p L) (ends : g e = s(p,q))
    {c : E → ℕ} (near : Near g L e c) :
    k - (starAt g p).card ≤
      ((L e) ∩ (((exterior g p).filter (fun i => q ∈ g i)).image c)).card := by
  have pe : p ∈ g e := by simp [ends]
  have he : e ∈ starAt g p := mem_filter.mpr ⟨mem_univ _,pe⟩
  let R := rim g e c p
  have bound : R.card ≤ (starAt g p).card - 1 :=
    card_image_le.trans_eq (card_erase_of_mem he)
  have sub : L e \ R ⊆
      (L e) ∩ (((exterior g p).filter (fun i => q ∈ g i)).image c) := by
    intro x hx
    obtain ⟨xe,nx⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi⟩ := occupied H.bad near xe
    obtain ⟨a,ci⟩ := blockerMem.mp hi
    have ext : i ∈ exterior g p := exterior_mem.mpr
      (fun pi => nx (rimMem.mpr ⟨i,a.1.symm,pi,ci⟩))
    exact mem_inter.mpr ⟨xe,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨ext,otherEnd ends nx hi⟩,ci⟩⟩
  apply le_trans _ (card_le_card sub)
  have size : (L e).card = k - 1 := by rw [H.sizes,ite_eq_left pe]
  have count := card_le_card_sdiff_add_card (s := L e) (t := R)
  have := H.positive
  omega

theorem Least.exterior_nonempty (H : Least k g p L) : (exterior g p).Nonempty := by
  obtain ⟨i,hi⟩ := card_pos.mp H.positive
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp hi).2
  obtain ⟨c,near⟩ := H.near i
  have pos := lt_of_lt_of_le (Nat.sub_pos_of_lt H.defect) (H.exterior_load ends near)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨j,hj,_⟩ := mem_image.mp (mem_inter.mp hx).2
  exact ⟨j,(mem_filter.mp hj).1⟩

#print axioms Least.arm
#print axioms Least.two
#print axioms Least.exterior_load
#print axioms Least.exterior_nonempty

/-- A sufficient input for the reverse direction. Each nonempty set of
edges must contain a positive-degree vertex missing a row on that set.
This formulation includes sets which are whole components. -/
def EveryPiece (g : E → Sym2 V) (s : E → ℕ) (k : ℕ) : Prop :=
  ∀ U : Finset E, U.Nonempty →
    ∃ v, (∃ i ∈ U, v ∈ g i) ∧ ∃ j < k, ∀ i ∈ U, v ∈ g i → s i ≠ j

theorem of_every_piece (nl : ∀ i, ¬(g i).IsDiag) (ok : Proper g s) (bd : ∀ i, s i < k)
    (cut : EveryPiece g s k) (sz : ∀ i, k ≤ (L i).card) (bad : ¬ Sol g L) :
    HasLeast k (Fintype.card E) := by
  obtain ⟨U,_,ne,conn,fail⟩ := badPiece (fun h => bad (sol_iff.mpr h))
  obtain ⟨v,⟨a,ha,va⟩,j,hj,miss⟩ := cut U ne
  have pr : Proper (subgraph g U) (fun i => s i.val) :=
    fun i f h => ok _ _ ⟨fun eq => h.1 (Subtype.ext eq),h.2⟩
  apply least_of_not_below
  intro sm
  have lt : Fintype.card ↥U < Fintype.card E + 1 := by
    rw [Fintype.card_coe]
    exact Nat.lt_succ_of_le (card_le_univ _)
  obtain ⟨c,pc,fit⟩ := sm.solve (p := v) (L := fun i : ↥U => L i.val)
    lt (fun i => nl i.val) pr (fun i => bd i.val) conn ⟨⟨a,ha⟩,va⟩
    ⟨j,hj,fun i => miss _ i.property⟩ (fun i _ => (Nat.sub_le k 1).trans (sz i.val))
    (fun i _ => sz i.val)
  apply fail
  let d (i : E) := if hi : i ∈ U then c ⟨i,hi⟩ else 0
  have eq (i : E) (hi : i ∈ U) : d i = c ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨d,fun i hi => ?_,?_⟩
  · rw [eq i hi]
    exact fit _
  intro i hi f hf adj
  rw [eq i hi,eq f hf]
  exact pc _ _ ⟨fun h => adj.1 (congrArg Subtype.val h),adj.2⟩

#print axioms of_every_piece

end
end LECC.SWRoot
