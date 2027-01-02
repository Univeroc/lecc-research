import LocalStar
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod

/-!
A block contains at most two ordinary rows. Its real colours may be
different on every edge. The graph and adjacency are the original LECC ones.
-/
open LECC.General Finset
open scoped Classical
namespace LECC.PaletteBlocks
noncomputable section
variable {V E : Type} {g : E → Sym2 V} {c : E → ℕ} {W : Finset ℕ}
  {L : E → Finset ℕ} {S : Finset E}

def nb (g : E → Sym2 V) (S : Finset E) (e : E) : Finset E :=
  S.filter (Adj g e)

theorem mem_nb {i j : E} : j ∈ nb g S i ↔ j ∈ S ∧ Adj g i j :=
  mem_filter

theorem rev {i j : E} (h : Adj g i j) : Adj g j i := by
  obtain ⟨ne,u,hi,hj⟩ := h
  exact ⟨ne.symm,u,hj,hi⟩

theorem atEnd (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W) (bw : W.card ≤ 2)
    {i : E} (hi : i ∈ S) (v : V) :
    ((nb g S i).filter fun j => v ∈ g j).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨hna,va⟩ := mem_filter.mp ha
  obtain ⟨hnb,vb⟩ := mem_filter.mp hb
  obtain ⟨sa,ia⟩ := mem_nb.mp hna
  obtain ⟨sb,ib⟩ := mem_nb.mp hnb
  have small : (W.erase (c i)).card ≤ 1 := by
    have := card_erase_lt_of_mem (cw i hi)
    omega
  have eq := card_le_one.mp small (c a) (mem_erase.mpr ⟨(hc i a ia).symm,cw a sa⟩)
    (c b) (mem_erase.mpr ⟨(hc i b ib).symm,cw b sb⟩)
  by_contra ne
  exact hc a b ⟨ne,v,va,vb⟩ eq

theorem twoNbr (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W) (bw : W.card ≤ 2)
    {i : E} (hi : i ∈ S) : (nb g S i).card ≤ 2 := by
  obtain ⟨⟨v,w⟩,h⟩ := Sym2.mk_surjective (g i)
  change s(v,w) = g i at h
  let A (x : V) := (nb g S i).filter fun j => x ∈ g j
  have sub : nb g S i ⊆ A v ∪ A w := by
    intro j hj
    obtain ⟨_,_,u,hu,uj⟩ := mem_nb.mp hj
    rw [← h,Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,uj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,uj⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (atEnd hc cw bw hi v) (atEnd hc cw bw hi w)))

theorem leaf (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W) (bw : W.card ≤ 2)
    {i : E} (hi : i ∈ S) {v : V} (vi : v ∈ g i)
    (solo : ∀ j ∈ S, v ∈ g j → j = i) : (nb g S i).card ≤ 1 := by
  let w := Sym2.Mem.other vi
  have sub : nb g S i ⊆ (nb g S i).filter fun j => w ∈ g j := by
    intro j hj
    obtain ⟨sj,ne,u,hu,uj⟩ := mem_nb.mp hj
    rw [← Sym2.other_spec vi,Sym2.mem_iff] at hu
    rcases hu with rfl | eq
    · exact (ne (solo j sj uj).symm).elim
    · exact mem_filter.mpr ⟨hj,by change u = w at eq; subst u; exact uj⟩
  exact (card_le_card sub).trans (atEnd hc cw bw hi w)

def Good (g : E → Sym2 V) (L : E → Finset ℕ) (S : Finset E) (f : E → ℕ) : Prop :=
  (∀ i ∈ S, f i ∈ L i) ∧ ∀ i ∈ S, ∀ j ∈ S, Adj g i j → f i ≠ f j

/-- Adjacent identical lists can use the ordinary row number in one fixed ordering. -/
theorem flat (hc : Proper g c) (cw : ∀ i ∈ S, c i ∈ W)
    (size : ∀ i ∈ S, (L i).card = W.card)
    (same : ∀ i ∈ S, ∀ j ∈ S, Adj g i j → L i = L j) :
    ∃ f, Good g L S f := by
  let ord (T : Finset ℕ) (h : T.card = W.card) : ↥W ≃ ↥T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,h])
  let f (i : E) := if h : i ∈ S then
    (ord (L i) (size i h) ⟨c i,cw i h⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro i hi
    simp only [f,dite_eq_left hi]
    exact Subtype.property _
  · intro i hi j hj ij eq
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    have aux : ∀ (T U : Finset ℕ) (ht : T.card = W.card) (hu : U.card = W.card),
        T = U → (ord T ht ⟨c i,cw i hi⟩).val = (ord U hu ⟨c j,cw j hj⟩).val → False := by
      rintro T U ht hu rfl he
      exact hc i j ij (congrArg Subtype.val ((ord T ht).injective (Subtype.ext he)))
    exact aux _ _ (size i hi) (size j hj) (same _ hi _ hj ij) eq

/-- A two-row graph is colourable even with a request on one edge
having at most one neighbour in this block. -/
theorem block (hc : Proper g c) (bw : W.card ≤ 2)
    (S : Finset E) (cw : ∀ i ∈ S, c i ∈ W) (size : ∀ i ∈ S, (L i).card = W.card)
    (R : Finset E) (small : R.card ≤ 1) (p : ℕ)
    (req : ∀ i ∈ R, i ∈ S ∧ (nb g S i).card ≤ 1 ∧ p ∈ L i) :
    ∃ f, Good g L S f ∧ ∀ i ∈ R, f i = p := by
  induction S using Finset.strongInductionOn generalizing R p with
  | _ S ih =>
    let blockers (i : E) (x : ℕ) := (nb g S i).filter fun j => x ∈ L j
    by_cases pivot : ∃ i ∈ S, ∃ x ∈ L i, (blockers i x).card ≤ 1 ∧
        ∀ j ∈ R, j = i ∧ x = p
    · obtain ⟨i,hi,x,hx,few,rq⟩ := pivot
      let B := blockers i x
      have bn (j : E) (hj : j ∈ B) : j ∈ S ∧ Adj g i j :=
        mem_nb.mp (mem_filter.mp hj).1
      have on (j : E) (hj : j ∈ B) : j ∈ S.erase i ∧ (nb g (S.erase i) j).card ≤ 1 := by
        obtain ⟨sj,ij⟩ := bn j hj
        have less : nb g (S.erase i) j ⊆ (nb g S j).erase i := by
          intro a ha
          obtain ⟨es,ja⟩ := mem_nb.mp ha
          exact mem_erase.mpr ⟨(mem_erase.mp es).1,mem_nb.mpr ⟨(mem_erase.mp es).2,ja⟩⟩
        have hi' : i ∈ nb g S j := mem_nb.mpr ⟨hi,rev ij⟩
        have h1 := (card_le_card less).trans_lt (card_erase_lt_of_mem hi')
        have h2 := twoNbr hc cw bw sj
        exact ⟨mem_erase.mpr ⟨ij.1.symm,sj⟩,by omega⟩
      have pick : ∃ y, ∀ j ∈ B, y ∈ L j ∧ y ≠ x := by
        by_cases b : B.Nonempty
        · obtain ⟨j,hj⟩ := b
          obtain ⟨sj,ij⟩ := bn j hj
          have large : ({x} : Finset ℕ).card < (L j).card := by
            rw [card_singleton,size j sj]
            exact one_lt_card.mpr ⟨_,cw i hi,_,cw j sj,hc i j ij⟩
          obtain ⟨y,hy,yx⟩ := exists_mem_notMem_of_card_lt_card large
          refine ⟨y,fun a ha => ?_⟩
          have eq : a = j := card_le_one.mp few a ha j hj
          subst a
          exact ⟨hy,fun h => yx (mem_singleton.mpr h)⟩
        · exact ⟨0,fun j hj => (b ⟨j,hj⟩).elim⟩
      obtain ⟨y,hy⟩ := pick
      obtain ⟨f,⟨ins,prop⟩,fr⟩ := ih (S.erase i) (erase_ssubset hi)
        (fun j hj => cw j (mem_erase.mp hj).2) (fun j hj => size j (mem_erase.mp hj).2)
        B few y (fun j hj => ⟨(on j hj).1,(on j hj).2,(hy j hj).1⟩)
      have safe (j : E) (sj : j ∈ S) (ij : Adj g i j) : f j ≠ x := by
        intro eq
        have xj : x ∈ L j := eq ▸ ins j (mem_erase.mpr ⟨ij.1.symm,sj⟩)
        have bj : j ∈ B := mem_filter.mpr ⟨mem_nb.mpr ⟨sj,ij⟩,xj⟩
        exact (hy j bj).2 ((fr j bj).symm.trans eq)
      refine ⟨fun j => if j = i then x else f j,⟨?_,?_⟩,?_⟩
      · intro a sa
        change (if a = i then x else f a) ∈ L a
        split
        · subst a; exact hx
        · rename_i ne; exact ins a (mem_erase.mpr ⟨ne,sa⟩)
      · intro a sa b sb ab
        by_cases ai : a = i
        · subst a
          simpa [ab.1.symm] using (safe b sb ab).symm
        by_cases bi : b = i
        · subst b
          simpa [ai] using safe a sa (rev ab)
        simpa [ai,bi] using prop a (mem_erase.mpr ⟨ai,sa⟩) b (mem_erase.mpr ⟨bi,sb⟩) ab
      · intro j hj
        simp [(rq j hj).1,(rq j hj).2]
    · have empty (i : E) (ri : i ∈ R) : False := by
        obtain ⟨hi,low,pi⟩ := req i ri
        exact pivot ⟨i,hi,p,pi,(card_filter_le _ _).trans low,
          fun j rj => ⟨card_le_one.mp small j rj i ri,rfl⟩⟩
      have same : ∀ i ∈ S, ∀ j ∈ S, Adj g i j → L i = L j := by
        intro i hi j hj ij
        apply eq_of_subset_of_card_le _ (by rw [size i hi,size j hj])
        intro x xi
        by_contra xj
        have sub : blockers i x ⊆ (nb g S i).erase j := by
          intro a ha
          obtain ⟨na,xa⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨fun eq => xj (eq ▸ xa),na⟩
        have less := (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_nb.mpr ⟨hj,ij⟩))
        have up := twoNbr hc cw bw hi
        exact pivot ⟨i,hi,x,xi,by omega,fun a ra => (empty a ra).elim⟩
      obtain ⟨f,hf⟩ := flat hc cw size same
      exact ⟨f,hf,fun i ri => (empty i ri).elim⟩

/-- Group the ordinary row labels by r and the actual colour names by q.
Only labels in W occur. Every edge has the right number of entries per group.
The requested edge i is alone in its group at v. -/
theorem glue [Fintype E] {I : Type} (r q : ℕ → I)
    (hc : Proper g c) (cw : ∀ j, c j ∈ W)
    (width : ∀ t, (W.filter (fun z => r z = t)).card ≤ 2)
    (counts : ∀ t j, ((L j).filter (fun x => q x = t)).card =
      (W.filter (fun z => r z = t)).card)
    {i : E} {v : V} (vi : v ∈ g i) {x : ℕ} (xi : x ∈ L i)
    (agree : r (c i) = q x)
    (free : ∀ j, v ∈ g j → r (c j) = q x → j = i) :
    ∃ f, Proper g f ∧ (∀ j, f j ∈ L j) ∧ f i = x := by
  let D (t : I) := W.filter fun z => r z = t
  let A (t : I) := univ.filter fun j : E => r (c j) = t
  let M (t : I) (j : E) := (L j).filter fun z => q z = t
  let R (t : I) := ({i} : Finset E).filter fun _ => t = q x
  have rows (t : I) (j : E) (sj : j ∈ A t) : c j ∈ D t :=
    mem_filter.mpr ⟨cw j,(mem_filter.mp sj).2⟩
  have sz (t : I) (j : E) (_ : j ∈ A t) : (M t j).card = (D t).card := counts t j
  have on (j : E) : j ∈ A (r (c j)) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have requests (t : I) (j : E) (jr : j ∈ R t) :
      j ∈ A t ∧ (nb g (A t) j).card ≤ 1 ∧ x ∈ M t j := by
    obtain ⟨h,rfl⟩ := mem_filter.mp jr
    obtain rfl := mem_singleton.mp h
    have inside : j ∈ A (q x) := mem_filter.mpr ⟨mem_univ _,agree⟩
    exact ⟨inside,leaf hc (rows _) (width _) inside vi
      (fun a ha va => free a va (mem_filter.mp ha).2),mem_filter.mpr ⟨xi,rfl⟩⟩
  have each (t : I) : ∃ f, Good g (M t) (A t) f ∧ ∀ j ∈ R t, f j = x :=
    block hc (width t) (A t) (rows t) (sz t) (R t)
      ((card_filter_le _ _).trans (by simp)) x (requests t)
  choose F good hits using each
  let f (j : E) := F (r (c j)) j
  have color (j : E) : f j ∈ L j ∧ q (f j) = r (c j) :=
    mem_filter.mp ((good _).1 j (on j))
  refine ⟨f,?_,fun j => (color j).1,hits _ _ (mem_filter.mpr ⟨mem_singleton_self _,agree⟩)⟩
  intro j h jh eq
  have same : r (c j) = r (c h) :=
    (color j).2.symm.trans ((congrArg q eq).trans (color h).2)
  change F (r (c j)) j = F (r (c h)) h at eq
  rw [← same] at eq
  exact (good _).2 j (on j) h (mem_filter.mpr ⟨mem_univ _,same.symm⟩) jh eq

/-- If the true-colour partition is balanced, we can use the list at
the requested edge as the ordinary row alphabet, including its missing row. -/
theorem prescribe [Fintype E] {I : Type} {k : ℕ} (q : ℕ → I)
    (hc : Proper g c) (ck : ∀ j, c j < k)
    (size : ∀ j, (L j).card = k)
    (width : ∀ t j, ((L j).filter (fun z => q z = t)).card ≤ 2)
    (balanced : ∀ t a b, ((L a).filter (fun z => q z = t)).card =
      ((L b).filter (fun z => q z = t)).card)
    {i : E} {v : V} (vi : v ∈ g i) {x : ℕ} (xi : x ∈ L i)
    {m : ℕ} (mk : m < k) (miss : ∀ j, v ∈ g j → c j ≠ m) :
    ∃ f, Proper g f ∧ (∀ j, f j ∈ L j) ∧ f i = x := by
  let p : E → Fin k := fun j => ⟨c j,ck j⟩
  let d : Fin k := ⟨m,mk⟩
  let a : ↥(L i) := ⟨x,xi⟩
  let U := (L i).filter (fun z => q z = q x)
  have alt : ∃ b : ↥(L i), b ≠ a ∧
      ∀ y : ↥(L i), q y.val = q x → y = a ∨ y = b := by
    have big : 1 < (L i).card := by
      rw [size i,← card_range k]
      exact one_lt_card.mpr ⟨_,mem_range.mpr (ck i),_,mem_range.mpr mk,miss i vi⟩
    by_cases extra : ∃ y ∈ U, y ≠ x
    · obtain ⟨y,yu,ne⟩ := extra
      have xu : x ∈ U := mem_filter.mpr ⟨xi,rfl⟩
      have pair : ({y,x} : Finset ℕ) = U :=
        eq_of_subset_of_card_le (by
          intro z hz
          rcases mem_insert.mp hz with rfl | h
          · exact yu
          · rw [mem_singleton] at h
            exact h.symm ▸ xu)
          (by rw [card_pair ne]; exact width (q x) i)
      refine ⟨⟨y,(mem_filter.mp yu).1⟩,fun eq => ne (congrArg Subtype.val eq),?_⟩
      intro z hz
      have zu : z.val ∈ U := mem_filter.mpr ⟨z.property,hz⟩
      rw [← pair,mem_insert,mem_singleton] at zu
      exact zu.elim (fun h => Or.inr (Subtype.ext h)) (fun h => Or.inl (Subtype.ext h))
    · obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset ℕ).card < (L i).card by simpa using big)
      refine ⟨⟨y,hy⟩,fun eq => ne (mem_singleton.mpr (congrArg Subtype.val eq)),?_⟩
      intro z hz
      exact Or.inl (Subtype.ext (by_contra fun bad =>
        extra ⟨z.val,mem_filter.mpr ⟨z.property,hz⟩,bad⟩))
  obtain ⟨b,ba,cover⟩ := alt
  let iso : Fin k ≃ ↥(L i) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe _).trans (size i))).symm
  let first := iso.trans (Equiv.swap (iso (p i)) a)
  have fi : first (p i) = a := Equiv.swap_apply_left _ _
  have pm : p i ≠ d := fun eq => miss i vi (congrArg Fin.val eq)
  have ad : a ≠ first d := fun eq => pm (first.injective (fi.trans eq))
  let both := first.trans (Equiv.swap (first d) b)
  have bi : both (p i) = a := by
    change Equiv.swap (first d) b (first (p i)) = a
    rw [fi,Equiv.swap_apply_of_ne_of_ne ad ba.symm]
  have bd : both d = b := Equiv.swap_apply_left _ _
  let h (j : E) := (both (p j)).val
  have hh : Proper g h := by
    intro j l jl eq
    exact hc j l jl (congrArg Fin.val (both.injective (Subtype.ext eq)))
  refine glue (W := L i) q q hh (fun j => (both (p j)).property) (fun t => width t i)
    (fun t j => balanced t j i) vi xi (by simp [h,bi,a]) ?_
  intro j vj agree
  rcases cover (both (p j)) agree with ha | hb
  · by_contra ne
    exact hc j i ⟨ne,v,vj,vi⟩ (congrArg Fin.val (both.injective (ha.trans bi.symm)))
  · exact (miss j vj (congrArg Fin.val (both.injective (hb.trans bd.symm)))).elim


/-- With no request, no missing ordinary row is needed. -/
theorem colorBlocks [Fintype E] {I : Type} {k : ℕ} (q : ℕ → I)
    (hc : Proper g c) (ck : ∀ j, c j < k)
    (size : ∀ j, (L j).card = k)
    (width : ∀ t j, ((L j).filter (fun z => q z = t)).card ≤ 2)
    (balanced : ∀ t a b, ((L a).filter (fun z => q z = t)).card =
      ((L b).filter (fun z => q z = t)).card) :
    ∃ f, Proper g f ∧ (∀ j, f j ∈ L j) := by
  by_cases ne : Nonempty E
  · obtain ⟨i⟩ := ne
    let iso : Fin k ≃ ↥(L i) := (Fintype.equivFinOfCardEq
      ((Fintype.card_coe _).trans (size i))).symm
    let h (j : E) := (iso ⟨c j,ck j⟩).val
    have hh : Proper g h := by
      intro j l jl eq
      exact hc j l jl (congrArg Fin.val
        (iso.injective (Subtype.ext (show h j = h l from eq))))
    let D (t : I) := (L i).filter fun z => q z = t
    let A (t : I) := univ.filter fun j : E => q (h j) = t
    let M (t : I) (j : E) := (L j).filter fun z => q z = t
    have on (j : E) : j ∈ A (q (h j)) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    have each (t : I) : ∃ f, Good g (M t) (A t) f := by
      have rows (j : E) (sj : j ∈ A t) : h j ∈ D t :=
        mem_filter.mpr ⟨(iso ⟨c j,ck j⟩).property,(mem_filter.mp sj).2⟩
      obtain ⟨f,hf,_⟩ := block (L := M t) hh (width t i) (A t) rows
        (fun j _ => balanced t j i) ∅ (by simp) 0 (by simp)
      exact ⟨f,hf⟩
    choose F good using each
    let f (j : E) := F (q (h j)) j
    have color (j : E) : f j ∈ L j ∧ q (f j) = q (h j) :=
      mem_filter.mp ((good _).1 j (on j))
    refine ⟨f,?_,fun j => (color j).1⟩
    intro j l jl eq
    have same : q (h j) = q (h l) :=
      (color j).2.symm.trans ((congrArg q eq).trans (color l).2)
    change F (q (h j)) j = F (q (h l)) l at eq
    rw [← same] at eq
    exact (good _).2 j (on j) l (mem_filter.mpr ⟨mem_univ _,same.symm⟩) jl eq
  · exact ⟨c,hc,fun j => (ne ⟨j⟩).elim⟩

open LECC.LocalStar

theorem smallDegree (k : ℕ) (hk : k ≤ 2) : AtDegree k := by
  intro V E inst g _ c hc ck L lk
  obtain ⟨f,⟨ins,pr⟩,_⟩ := block (L := L) (W := range k) hc
    (by simpa using hk) univ (fun j _ => mem_range.mpr (ck j))
    (fun j _ => by rw [lk,card_range]) ∅ (by simp) 0 (by simp)
  exact ⟨f,fun i j => pr i (mem_univ i) j (mem_univ j),fun j => ins j (mem_univ j)⟩

/-- A proper subset of true colours cutting every list in the same positive size. -/
def Split (k : ℕ) (L : E → Finset ℕ) : Prop :=
  ∃ (P : Finset ℕ) (a : ℕ), 0 < a ∧ a < k ∧ ∀ e, (L e ∩ P).card = a

theorem useSplitOrdered [Fintype E] {k : ℕ} (smaller : ∀ i < k, AtDegree i)
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < k)
    (lk : ∀ e, (L e).card = k) {P : Finset ℕ} {a : ℕ} (ha : 0 < a) (ak : a < k)
    (ea : ∀ e, (L e ∩ P).card = a) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ ∀ e, f e ∈ P ↔ c e < a := by
  let X := {e : E // c e < a}
  let Y := {e : E // ¬ c e < a}
  have adj {p : E → Prop} {u v : Subtype p}
      (h : Adj (fun i : Subtype p => g i.val) u v) : Adj g u.val v.val :=
    ⟨fun eq => h.1 (Subtype.ext eq), h.2⟩
  have first : Proper (fun e : X => g e.val) (fun e : X => c e.val) :=
    fun _ _ ij => hc _ _ (adj ij)
  have second : Proper (fun e : Y => g e.val) (fun e : Y => c e.val - a) := by
    intro i j ij eq
    have hi : ¬ c i.val < a := i.property
    have hj : ¬ c j.val < a := j.property
    apply hc i.val j.val (adj ij)
    change c i.val - a = c j.val - a at eq
    omega
  obtain ⟨u,pu,iu⟩ := smaller a ak V X (fun e => g e.val)
    (fun e => nl e.val) _ first (fun e => e.property)
    (fun e => L e.val ∩ P) (fun e => ea e.val)
  obtain ⟨v,pv,iv⟩ := smaller (k-a) (by omega) V Y (fun e => g e.val)
    (fun e => nl e.val) _ second (by
      intro e
      have := ck e.val
      omega) (fun e => L e.val \ P) (by
      intro e
      rw [card_sdiff,inter_comm,lk,ea])
  let f (e : E) := if h : c e < a then u ⟨e,h⟩ else v ⟨e,h⟩
  have cross (i : X) (j : Y) : u i ≠ v j := by
    intro eq
    have hp : u i ∈ P := (mem_inter.mp (iu i)).2
    exact (mem_sdiff.mp (iv j)).2 (eq ▸ hp)
  refine ⟨f,?_,?_,?_⟩
  · intro i j ij
    dsimp only [f]
    split <;> split
    · exact pu _ _ ⟨fun eq => ij.1 (congrArg Subtype.val eq),ij.2⟩
    · exact cross _ _
    · exact (cross _ _).symm
    · exact pv _ _ ⟨fun eq => ij.1 (congrArg Subtype.val eq),ij.2⟩
  · intro e
    dsimp only [f]
    split
    · rename_i he
      exact (mem_inter.mp (iu ⟨e,he⟩)).1
    · rename_i he
      exact (mem_sdiff.mp (iv ⟨e,he⟩)).1

  · intro e
    by_cases he : c e < a
    · exact iff_of_true (by simp only [f,dite_eq_left he]; exact (mem_inter.mp (iu ⟨e,he⟩)).2) he
    · exact iff_of_false (by simp only [f,dite_eq_right he]; exact (mem_sdiff.mp (iv ⟨e,he⟩)).2) he

theorem useSplit [Fintype E] {k : ℕ} (smaller : ∀ i < k, AtDegree i)
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < k)
    (lk : ∀ e, (L e).card = k) (splitL : Split k L) :
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e := by
  obtain ⟨_,_,ha,ak,ea⟩ := splitL
  obtain ⟨f,pf,ins,_⟩ := useSplitOrdered smaller nl hc ck lk ha ak ea
  exact ⟨f,pf,ins⟩

/-- Any one edge can avoid any one name. There is no requirement on its degrees. -/
theorem avoid [Fintype E] {k : ℕ} (smaller : ∀ i < k, AtDegree i)
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < k)
    (lk : ∀ e, (L e).card = k) (splitL : Split k L) (i : E) (x : ℕ) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ f i ≠ x := by
  obtain ⟨P,a,ha,ak,ea⟩ := splitL
  let t := if x ∈ P then a else 0
  have tk : t < k := by unfold t; split <;> omega
  let s := Equiv.swap (c i) t
  let d (e : E) := s (c e)
  have hd : Proper g d := fun e j h eq => hc e j h (s.injective eq)
  have dk (e : E) : d e < k := by
    by_cases h : c e = c i
    · simpa [d,s,h] using tk
    by_cases ht : c e = t
    · simpa [d,s,ht] using ck i
    · simpa only [d,s,Equiv.swap_apply_of_ne_of_ne h ht] using ck e
  obtain ⟨f,pf,ins,side⟩ := useSplitOrdered smaller nl hd dk lk ha ak ea
  refine ⟨f,pf,ins,?_⟩
  intro eq
  have test := side i
  rw [eq,show d i = t from Equiv.swap_apply_left _ _] at test
  by_cases h : x ∈ P
  · exact (Nat.lt_irrefl a) (by simpa only [t,ite_eq_left h] using test.mp h)
  · exact h (test.mpr (by simpa only [t,ite_eq_right h] using ha))

/-- Remaining conjecture. Both restrictions are imposed on the same input. -/
def Remaining : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    (∀ v, (pal g L v).card ≤ cap k) → ¬ Split k L →
    ∃ f, Proper g f ∧ ∀ e, f e ∈ L e

theorem target_iff_remaining : Target ↔ Remaining := by
  rw [target_iff_local]
  constructor
  · intro h k _ V E inst g hg c hc ck L lk loc _
    exact h k V E g hg c hc ck L lk loc
  · intro h k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V E inst g hg c hc ck L lk loc
      by_cases cut : Split k L
      · exact useSplit (fun i ik => (degree_iff i).mpr (ih i ik)) hg hc ck lk cut
      · by_cases big : 3 ≤ k
        · exact h k big V E g hg c hc ck L lk loc cut
        · exact smallDegree k (by omega) V E g hg c hc ck L lk

theorem avoidThree [Fintype E]
    (nl : ∀ e, ¬ (g e).IsDiag) (hc : Proper g c) (ck : ∀ e, c e < 3)
    (lk : ∀ e, (L e).card = 3) (splitL : Split 3 L) (i : E) (x : ℕ) :
    ∃ f, Proper g f ∧ (∀ e, f e ∈ L e) ∧ f i ≠ x :=
  avoid (fun j hj => smallDegree j (by omega)) nl hc ck lk splitL i x

#print axioms avoidThree
#print axioms colorBlocks
#print axioms smallDegree
#print axioms avoid
#print axioms useSplit
#print axioms target_iff_remaining

#print axioms block
#print axioms glue
#print axioms prescribe
end
end LECC.PaletteBlocks
