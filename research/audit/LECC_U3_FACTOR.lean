import LECC_U3_SERIES
/-!
# Projection of a port relation and exact factorization through one edge

The induction hypothesis is the strictly smaller connected short-root
statement. An arbitrary colour is avoidable at just one port. A full
list on the other side leaves at least one joint option.
-/
open LECC.General LECC.Twin Finset
open scoped Classical
namespace LECC.Series

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {L : E → Finset ℕ} {M : D → Finset ℕ}
  {x y r t e z i j w l n k : ℕ} {P Q : Finset ℕ}

theorem reroot (c : ConnectedAt g a) (b : V) : ConnectedAt g b := by
  intro A hb pass
  have ha : A a := by
    by_contra no
    apply c (fun t => ¬A t) no _ b hb
    exact fun d s t hs ht ns yes => ns (pass d t s ht hs yes)
  exact c A ha pass

theorem flipFits {f : E → ℕ} (p : Fits g a b f x y) : Fits g b a f y x :=
  ⟨p.1,p.2.2.1,p.2.1,fun eq => (p.2.2.2 eq.symm).symm⟩

theorem flipRows (p : Rows g a b k i j) : Rows g b a k j i := by
  obtain ⟨hi,hj,s,fs,small⟩ := p
  exact ⟨hj,hi,s,flipFits fs,small⟩

theorem flipReal (p : Realizes g a b L x y) : Realizes g b a L y x := by
  obtain ⟨f,ok,mem⟩ := p
  exact ⟨f,flipFits ok,mem⟩

variable [Fintype V] [Fintype E]

theorem avoid (sm : Small k n) (less : Fintype.card E < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (cg : ConnectedAt g a)
    (rg : Rows g a b k i j) (lg : ∀ d, (L d).card = k) (x : ℕ) :
    ∃ f, Proper g f ∧ (∀ d, f d ∈ L d) ∧ ∀ d, a ∈ g d → f d ≠ x := by
  obtain ⟨hi,_,s,⟨ok,miss,_,_⟩,bd⟩ := rg
  by_cases pos : ∃ d, a ∈ g d
  · have avail (d) : k - 1 ≤ ((L d).erase x).card := by
      by_cases hx : x ∈ L d
      · rw [card_erase_of_mem hx,lg]
      rw [erase_eq_of_notMem hx,lg]
      omega
    choose A sub sz using fun d => exists_subset_card_eq (avail d)
    let T := fun d => if a ∈ g d then A d else L d
    obtain ⟨f,good,mem⟩ := sm V E less g ng a cg pos s ok bd ⟨i,hi,miss⟩ T
      (fun d hd => by simp [T,hd,sz]) (fun d hd => by simp [T,hd,lg])
    refine ⟨f,good,?_,?_⟩
    · intro d
      by_cases h : a ∈ g d
      · exact (mem_erase.mp (sub d (by simpa [T,h] using mem d))).2
      simpa [T,h] using mem d
    · intro d h
      exact (mem_erase.mp (sub d (by simpa [T,h] using mem d))).1
  have iso (d : E) : False := by
    have atA : ∀ t, t = a := cg (fun v => v = a) rfl
      (fun e r _ hr _ eq => False.elim (pos ⟨e,eq ▸ hr⟩))
    have ex : ∃ t, t ∈ g d := by
      generalize g d = pair
      induction pair using Sym2.inductionOn with
      | _ r t => exact ⟨r,by simp⟩
    obtain ⟨t,ht⟩ := ex
    exact pos ⟨d,atA t ▸ ht⟩
  exact ⟨s,ok,fun d => (iso d).elim,fun d => (iso d).elim⟩

omit [Fintype V] in
/-- Use ordinary rows only for counting the occupied colours at b,
including the first prescribed input when the two bases coincide. -/
theorem joint (rg : Rows g a b k i j) {f : E → ℕ} (ok : Proper g f)
    (miss : ∀ d, a ∈ g d → f d ≠ x) (sz : Q.card = k) :
    ∃ q ∈ Q, Fits g a b f x q := by
  obtain ⟨hi,hj,s,⟨p,sa,sb,diff⟩,bd⟩ := rg
  let A := univ.filter fun d : Option E => d.elim (a = b) (fun e => b ∈ g e)
  let row : Option E → ℕ := fun d => d.elim i s
  let use : Option E → ℕ := fun d => d.elim x f
  have cap : A.card ≤ ((range k).erase j).card := by
    apply card_le_card_of_injOn row
    · intro d hd
      have h := (mem_filter.mp hd).2
      cases d with
      | none => exact mem_erase.mpr ⟨diff h,mem_range.mpr hi⟩
      | some e => exact mem_erase.mpr ⟨sb e h,mem_range.mpr (bd e)⟩
    intro d hd d' hd' eq
    have m := (mem_filter.mp hd).2
    have m' := (mem_filter.mp hd').2
    cases d <;> cases d'
    · rfl
    · rename_i e
      change a = b at m
      exact (sa e (m.symm ▸ (show b ∈ g e from m')) eq.symm).elim
    · rename_i e
      change a = b at m'
      exact (sa e (m'.symm ▸ (show b ∈ g e from m)) eq).elim
    rename_i e e'
    by_contra bad
    exact p e e' ⟨fun ee => bad (congrArg some ee),b,m,m'⟩ eq
  have lt : (A.image use).card < Q.card := by
    rw [sz]
    exact card_image_le.trans_lt (cap.trans_lt
      (by simpa using card_lt_card (erase_ssubset (mem_range.mpr hj))))
  obtain ⟨q,hq,free⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨q,hq,ok,miss,?_,?_⟩
  · intro d hd eq
    exact free (mem_image.mpr ⟨some d,mem_filter.mpr ⟨mem_univ _,hd⟩,eq⟩)
  · intro eq bad
    exact free (mem_image.mpr ⟨none,mem_filter.mpr ⟨mem_univ _,eq⟩,bad⟩)

theorem total (sm : Small k n) (less : Fintype.card E < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (cg : ConnectedAt g a)
    (rg : Rows g a b k i j) (lg : ∀ d, (L d).card = k)
    (sz : Q.card = k) (x : ℕ) : ∃ q ∈ Q, Realizes g a b L x q := by
  obtain ⟨f,ok,mem,miss⟩ := avoid sm less ng cg rg lg x
  obtain ⟨q,hq,hf⟩ := joint rg ok miss sz
  exact ⟨q,hq,f,hf,mem⟩

#print axioms total

section Relations
variable {R S : ℕ → ℕ → Prop}

/-- A nonempty row at each of x and y and a way of reaching z from
the right force two individual transitions. No cardinality assumptions
are hidden in this lemma. -/
theorem splitPair (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (left : ∀ i, ∃ j ∈ Q, R i j)
    (right : ∀ i, ∃ j ∈ ({x,y,z} : Finset ℕ), S i j)
    (sur : ∃ i ∈ Q, S i z)
    (fx : ∀ i ∈ Q, R x i → ∀ j ∈ ({x,y,z} : Finset ℕ), S i j → j = y)
    (fy : ∀ i ∈ Q, R y i → ∀ j ∈ ({x,y,z} : Finset ℕ), S i j → j = x) :
    ∃ r ∈ Q, ∃ t ∈ Q, ∃ e ∈ Q,
      Forces R x y r t e ∧ Forces S r t y x z := by
  obtain ⟨r,hr,rx⟩ := left x
  obtain ⟨t,ht,ty⟩ := left y
  obtain ⟨e,he,ez⟩ := sur
  have hz : z ∈ ({x,y,z} : Finset ℕ) := by simp
  have hx : x ∈ ({x,y,z} : Finset ℕ) := by simp
  have hy : y ∈ ({x,y,z} : Finset ℕ) := by simp
  have xe : ¬R x e := fun h => yz (fx e he h z hz ez).symm
  have ye : ¬R y e := fun h => xz (fy e he h z hz ez).symm
  have dis (d) (hd : d ∈ Q) (ha : R x d) (hb : R y d) : False := by
    obtain ⟨j,hj,ok⟩ := right d
    exact xy ((fy d hd hb j hj ok).symm.trans (fx d hd ha j hj ok))
  have rt : r ≠ t := fun eq => dis t ht (eq ▸ rx) ty
  have re : r ≠ e := fun eq => xe (eq ▸ rx)
  have te : t ≠ e := fun eq => ye (eq ▸ ty)
  refine ⟨r,hr,t,ht,e,he,
    ⟨xy,rt,re,te,⟨xe,ye,dis r hr rx⟩,⟨ye,xe,fun h => dis t ht h ty⟩⟩,?_⟩
  have rz : ¬S r z := fun h => yz (fx r hr rx z hz h).symm
  have tz : ¬S t z := fun h => xz (fy t ht ty z hz h).symm
  exact ⟨rt,xy.symm,yz,xz,⟨rz,tz,fun h => xy (fy t ht ty y hy h).symm⟩,
    ⟨tz,rz,fun h => xy (fx r hr rx x hx h)⟩⟩
end Relations

/-- A single piece already exchanging a pair cannot have h+3 < n.
The second graph has one vertex and no edges. -/
theorem noDirect (sm : Small 3 n) (less : Fintype.card E + 3 < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (cg : ConnectedAt g a)
    (rg : Rows g a b 3 i j) (lg : ∀ d, (L d).card = 3)
    (p : Forces (Realizes g a b L) x y y x e) : False := by
  let h : Empty → Sym2 Unit := Empty.elim
  let M : Empty → Finset ℕ := Empty.elim
  have ch : ConnectedAt h () := fun _ ht _ _ => ht
  have rh : Rows h () () 3 0 1 := by
    refine ⟨by decide,by decide,Empty.elim,⟨?_,?_,?_,?_⟩,?_⟩
    · exact fun d => d.elim
    · exact fun d => d.elim
    · exact fun d => d.elim
    · exact fun _ => by decide
    exact fun d => d.elim
  have block (a : ℕ) : ¬ Realizes h () () M a a := by
    rintro ⟨_,ok,_⟩
    exact ok.2.2.2 rfl rfl
  have cut := mixedThree (Q := {x,y,e}) sm (by simpa using less)
    ng (fun d => d.elim) cg ch rg rh (.inr (by decide)) lg
    (M := M) (fun d => d.elim) p.xy (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨Or.inl p.second.2.2,Or.inr (block _)⟩
      · exact ⟨Or.inr (block _),Or.inl p.first.2.2⟩
      · exact ⟨Or.inl p.first.1,Or.inl p.first.2.1⟩)
  have sz : ({x,y,e} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨x,y,e,p.xy,p.te,p.re,rfl⟩
  omega
#print axioms splitPair
#print axioms noDirect
variable [Fintype W] [Fintype D]

/-- A bridge with list Q separates two connected pieces. No other
interaction is allowed. The two assumptions fx and fy refer to *all*
actual pairs that would work across that one bridge. -/
theorem separate (sm : Small 3 n) (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (rg : Rows g a b 3 i j) (rh : Rows h u v 3 w l)
    (lg : ∀ d, (L d).card = 3) (lh : ∀ d, (M d).card = 3)
    (sq : Q.card = 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fx : ∀ m ∈ Q, Realizes g a b L x m →
      ∀ c ∈ ({x,y,z} : Finset ℕ), Realizes h u v M m c → c = y)
    (fy : ∀ m ∈ Q, Realizes g a b L y m →
      ∀ c ∈ ({x,y,z} : Finset ℕ), Realizes h u v M m c → c = x) :
    ∃ r t e, Forces (Realizes g a b L) x y r t e ∧
      Forces (Realizes h u v M) r t y x z ∧
      ((r ≠ x ∧ r ≠ y) ∨ (t ≠ y ∧ t ≠ x)) := by
  have psize : ({x,y,z} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  obtain ⟨d,hd,hz⟩ := total sm (by omega) nh (reroot ch v) (flipRows rh) lh sq z
  obtain ⟨r,_,t,_,e,_,p,q⟩ := splitPair xy xz yz
    (total sm (by omega) ng cg rg lg sq) (total sm (by omega) nh ch rh lh psize)
    ⟨d,hd,flipReal hz⟩ fx fy
  refine ⟨r,t,e,p,q,?_⟩
  have rt := p.rt
  by_contra bad
  have hit : (r = x ∧ t = y) ∨ (r = y ∧ t = x) := by omega
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact noDirect sm (by omega) nh ch rh lh q
  · exact noDirect sm (by omega) ng cg rg lg p

theorem onlySame (sm : Small 3 n) (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (rg : Rows g a b 3 i j) (rh : Rows h u v 3 w l)
    (lg : ∀ d, (L d).card = 3) (lh : ∀ d, (M d).card = 3)
    (sq : Q.card = 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fx : ∀ m ∈ Q, Realizes g a b L x m →
      ∀ c ∈ ({x,y,z} : Finset ℕ), Realizes h u v M m c → c = y)
    (fy : ∀ m ∈ Q, Realizes g a b L y m →
      ∀ c ∈ ({x,y,z} : Finset ℕ), Realizes h u v M m c → c = x) :
    i = j ∧ w = l := by
  obtain ⟨r,t,e,p,q,H⟩ := separate sm less ng nh cg ch rg rh lg lh sq xy xz yz fx fy
  rcases H with ⟨rx,ry⟩ | ⟨ty,tx⟩
  · exact outside sm less ng nh cg ch rg rh lg lh p q rx ry
  exact outside sm less ng nh cg ch rg rh lg lh p.reverse q.reverse ty tx

/-- When a slice admits ordinary equal rows, the two input colours
are both used at the input base in a single colouring avoiding e at
the output base. This pins two different real edges. -/
theorem twoAt (sm : Small 3 n) (less : Fintype.card E < n)
    (ng : ∀ d, ¬ (g d).IsDiag) (cg : ConnectedAt g a)
    (rg : Rows g a b 3 i i) (lg : ∀ d, (L d).card = 3)
    (p : Forces (Realizes g a b L) x y r t e) :
    ∃ d d', d ≠ d' ∧ a ∈ g d ∧ a ∈ g d' := by
  obtain ⟨f,ok,mem,miss⟩ := avoid sm less ng (reroot cg b) (flipRows rg) lg e
  have sep : a ≠ b := by
    obtain ⟨_,_,_,fs,_⟩ := rg
    exact fun same => fs.2.2.2 same rfl
  have used (m) (deny : ¬Realizes g a b L m e) : ∃ d, a ∈ g d ∧ f d = m := by
    by_contra bad
    exact deny ⟨f,⟨ok,fun d hd eq => bad ⟨d,hd,eq⟩,miss,
      fun same => (sep same).elim⟩,mem⟩
  obtain ⟨d,hd,dx⟩ := used _ p.first.1
  obtain ⟨d',hd',dy⟩ := used _ p.first.2.1
  exact ⟨d,d',fun eq => p.xy (dx.symm.trans ((congrArg f eq).trans dy)),hd,hd'⟩

#print axioms separate
#print axioms onlySame
#print axioms twoAt
end LECC.Series