import GeneralListEdgeColoringSpec
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic

/-!
# A short root and a shared output on two connected fragments

Edges, including parallel edges, have identities. The two ordinary port
colours need to differ on at least one side. The fragments can have
different graphs, internal lists and input lists. A strict edge bound
suffices, with no assumption on a disconnected unrooted component.
-/

open LECC.General Finset
namespace LECC.Twin

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {k n i j z w x y q : ℕ}
  {L : E → Finset ℕ} {M : D → Finset ℕ} {S T Q : Finset ℕ}

/-- Every property that holds at the base and propagates along edges
holds on the whole vertex set. -/
def ConnectedAt (g : E → Sym2 V) (p : V) : Prop :=
  ∀ P : V → Prop, P p → (∀ e r t, r ∈ g e → t ∈ g e → P r → P t) → ∀ t, P t

/-- The smaller-instance hypothesis only concerns connected instances.
The marked root is incident to an edge and misses an ordinary colour. -/
def Small (k n : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E], Fintype.card E < n →
    ∀ (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ p, ConnectedAt g p → (∃ e, p ∈ g e) →
    ∀ s : E → ℕ, Proper g s → (∀ e, s e < k) →
    (∃ j < k, ∀ e, p ∈ g e → s e ≠ j) →
    ∀ L : E → Finset ℕ, (∀ e, p ∈ g e → (L e).card = k - 1) →
      (∀ e, p ∉ g e → (L e).card = k) →
      ∃ c, Proper g c ∧ ∀ e, c e ∈ L e

/-- Attaching two leaf edges of colours x, q to bases a, b is proper. -/
def Fits (g : E → Sym2 V) (a b : V) (c : E → ℕ) (x q : ℕ) : Prop :=
  Proper g c ∧ (∀ e, a ∈ g e → c e ≠ x) ∧ (∀ e, b ∈ g e → c e ≠ q) ∧
  (a = b → x ≠ q)

def Rows (g : E → Sym2 V) (a b : V) (k x q : ℕ) : Prop :=
  x < k ∧ q < k ∧ ∃ s, Fits g a b s x q ∧ ∀ e, s e < k

def Realizes (g : E → Sym2 V) (a b : V) (L : E → Finset ℕ) (x q : ℕ) : Prop :=
  ∃ c, Fits g a b c x q ∧ ∀ e, c e ∈ L e

abbrev Vertex (V W : Type) := Option (V ⊕ W)
abbrev Edge (E D : Type) := (E ⊕ D) ⊕ Option Bool

def net (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W) :
    Edge E D → Sym2 (Vertex V W)
  | .inl (.inl e) => (g e).map (fun r => some (.inl r))
  | .inl (.inr d) => (h d).map (fun t => some (.inr t))
  | .inr (some false) => s(none,some (.inl a))
  | .inr (some true) => s(none,some (.inr u))
  | .inr none => s(some (.inl b),some (.inr v))

def pack {A : Type} (l : E → A) (r : D → A) (x y q : A) : Edge E D → A
  | .inl (.inl e) => l e
  | .inl (.inr d) => r d
  | .inr (some false) => x
  | .inr (some true) => y
  | .inr none => q

theorem card [Fintype E] [Fintype D] :
    Fintype.card (Edge E D) = Fintype.card E + Fintype.card D + 3 := by
  simp [Edge]

theorem loopFree (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  rintro ((e | d) | (_ | (_ | _)))
  · exact fun he => ng e ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Option.some.inj eq))).mp he)
  · exact fun hd => nh d ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Option.some.inj eq))).mp hd)
  all_goals simp [net,Sym2.mk_isDiag_iff]

theorem connected (hg : ConnectedAt g a) (hh : ConnectedAt h u) :
    ConnectedAt (net g a b h u v) none := by
  intro P root step
  have left : P (some (.inl a)) :=
    step (.inr (some false)) none _ (by simp [net]) (by simp [net]) root
  have right : P (some (.inr u)) :=
    step (.inr (some true)) none _ (by simp [net]) (by simp [net]) root
  rintro (_ | (t | r))
  · exact root
  · apply hg (fun s => P (some (.inl s))) left _ t
    intro e r s hr hs
    exact step (.inl (.inl e)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)
  · apply hh (fun s => P (some (.inr s))) right _ r
    intro d r s hr hs
    exact step (.inl (.inr d)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)

theorem glued {l : E → ℕ} {r : D → ℕ} (hl : Fits g a b l x q)
    (hr : Fits h u v r y q) (xy : x ≠ y) :
    Proper (net g a b h u v) (pack l r x y q) := by
  obtain ⟨pl,la,lb,lab⟩ := hl
  obtain ⟨pr,ru,rv,ruv⟩ := hr
  rintro e f ⟨ne,(_ | (t | s)),he,hf⟩
  · rcases e with ((e | d) | (_ | (_ | _))) <;>
      rcases f with ((f | j) | (_ | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact xy
    · exact xy.symm
  · rcases e with ((e | d) | (_ | (_ | _))) <;>
      rcases f with ((f | j) | (_ | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pl e f ⟨ne,t,he,hf⟩
    · exact lb e (hf ▸ he)
    · exact la e (hf ▸ he)
    · exact (lb f (he ▸ hf)).symm
    · exact (lab (hf.symm.trans he)).symm
    · exact (la f (he ▸ hf)).symm
    · exact lab (he.symm.trans hf)
  · rcases e with ((e | d) | (_ | (_ | _))) <;>
      rcases f with ((f | j) | (_ | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pr d j ⟨ne,s,he,hf⟩
    · exact rv d (hf ▸ he)
    · exact ru d (hf ▸ he)
    · exact (rv j (he ▸ hf)).symm
    · exact (ruv (hf.symm.trans he)).symm
    · exact (ru j (he ▸ hf)).symm
    · exact ruv (he.symm.trans hf)

theorem read {c : Edge E D → ℕ} (pc : Proper (net g a b h u v) c) :
    c (.inr (some false)) ≠ c (.inr (some true)) ∧
    Fits g a b (fun e => c (.inl (.inl e))) (c (.inr (some false))) (c (.inr none)) ∧
    Fits h u v (fun d => c (.inl (.inr d))) (c (.inr (some true))) (c (.inr none)) := by
  refine ⟨pc _ _ ⟨by simp, none, by simp [net], by simp [net]⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rintro e f ⟨ne,t,he,hf⟩
    exact pc _ _ ⟨by simpa using ne, some (.inl t),
      Sym2.mem_map.mpr ⟨t,he,rfl⟩,Sym2.mem_map.mpr ⟨t,hf,rfl⟩⟩
  · intro e he
    exact pc _ _ ⟨by simp,some (.inl a),Sym2.mem_map.mpr ⟨a,he,rfl⟩, by simp [net]⟩
  · intro e he
    exact pc _ _ ⟨by simp,some (.inl b),Sym2.mem_map.mpr ⟨b,he,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,some (.inl a),by simp [net],by simp [net]⟩
  · rintro d j ⟨ne,t,hd,hj⟩
    exact pc _ _ ⟨by simpa using ne,some (.inr t),
      Sym2.mem_map.mpr ⟨t,hd,rfl⟩,Sym2.mem_map.mpr ⟨t,hj,rfl⟩⟩
  · intro d hd
    exact pc _ _ ⟨by simp,some (.inr u),Sym2.mem_map.mpr ⟨u,hd,rfl⟩, by simp [net]⟩
  · intro d hd
    exact pc _ _ ⟨by simp,some (.inr v),Sym2.mem_map.mpr ⟨v,hd,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,some (.inr u),by simp [net],by simp [net]⟩

theorem atRoot (f : Edge E D) :
    none ∈ net g a b h u v f ↔
      f = .inr (some false) ∨ f = .inr (some true) := by
  rcases f with ((e | d) | (_ | (_ | _))) <;> simp [net,Sym2.mem_map]

/-- This specification works before any induction assumption. In
particular if every jointly admissible output forces equal inputs, the
actual joined graph is not colourable from the displayed lists. -/
theorem solve_iff :
    (∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M S T Q e) ↔
    ∃ x ∈ S, ∃ y ∈ T, ∃ q ∈ Q,
      x ≠ y ∧ Realizes g a b L x q ∧ Realizes h u v M y q := by
  constructor
  · rintro ⟨c,ok,mem⟩
    obtain ⟨xy,left,right⟩ := read ok
    exact ⟨_,mem (.inr (some false)),_,mem (.inr (some true)),_,mem (.inr none),
      xy,⟨_,left,fun e => mem (.inl (.inl e))⟩,⟨_,right,fun d => mem (.inl (.inr d))⟩⟩
  · rintro ⟨x,hx,y,hy,q,hq,ne,⟨l,hl,ml⟩,⟨r,hr,mr⟩⟩
    refine ⟨pack l r x y q, glued hl hr ne,?_⟩
    rintro ((e | d) | (_ | (_ | _)))
    · exact ml e
    · exact mr d
    · exact hq
    · exact hx
    · exact hy

theorem Rows.swap (ord : Rows g a b k x q) (hi : i < k) (hj : j < k) :
    Rows g a b k (Equiv.swap i j x) (Equiv.swap i j q) := by
  obtain ⟨hx,hq,c,⟨ok,left,right,both⟩,bd⟩ := ord
  have maps (t : ℕ) (ht : t < k) : Equiv.swap i j t < k := by
    simp only [Equiv.swap_apply_def]
    split
    · exact hj
    split
    · exact hi
    exact ht
  have inj := (Equiv.swap i j).injective
  exact ⟨maps x hx,maps q hq,(fun e => Equiv.swap i j (c e)),
    ⟨fun e f hadj => inj.ne (ok e f hadj),fun e he => inj.ne (left e he),
      fun e he => inj.ne (right e he),fun he => inj.ne (both he)⟩,
    fun e => maps _ (bd e)⟩

/-- Renumber ordinary colours in one copy, preserving equality type. -/
theorem Rows.align (ord : Rows g a b k x q) (hi : i < k) (hj : j < k)
    (same : x = q ↔ i = j) : Rows g a b k i j := by
  have p := ord.swap ord.2.1 hj
  rw [Equiv.swap_apply_left] at p
  by_cases h : x = q
  · rw [h,Equiv.swap_apply_left] at p
    rw [same.mp h]
    exact p
  have free : Equiv.swap q j x ≠ j := by
    have hn := (Equiv.swap q j).injective.ne h
    rwa [Equiv.swap_apply_left] at hn
  have ne : i ≠ j := fun e => h (same.mpr e)
  have t := p.swap p.1 hi
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne free.symm ne.symm] at t
  exact t

theorem ordinary (three : 3 ≤ k) (r₁ : Rows g a b k i z)
    (r₂ : Rows h u v k j w) (diff : i ≠ z ∨ j ≠ w) :
    ∃ s, Proper (net g a b h u v) s ∧ (∀ f, s f < k) ∧
      (∃ r < k, ∀ f, none ∈ net g a b h u v f → s f ≠ r) := by
  let x := if i = z then 0 else 1
  let y := if j = w then 0 else 2
  have hx : x < k := by unfold x; split <;> omega
  have hy : y < k := by unfold y; split <;> omega
  have hq : 0 < k := by omega
  have ix : i = z ↔ x = 0 := by simp [x]
  have jy : j = w ↔ y = 0 := by simp [y]
  have xy : x ≠ y := by
    unfold x y
    split <;> split <;> omega
  obtain ⟨_,_,l,left,el⟩ := r₁.align hx hq ix
  obtain ⟨_,_,r,right,er⟩ := r₂.align hy hq jy
  have few : ({x,y} : Finset ℕ).card < (range k).card := by
    rw [card_range]
    exact (card_insert_le _ _).trans_lt (by simp; omega)
  obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card few
  simp only [mem_insert,mem_singleton,not_or] at nc
  refine ⟨pack l r x y 0, glued left right xy,?_,c,mem_range.mp hc,?_⟩
  · rintro ((e | d) | (_ | (_ | _)))
    · exact el e
    · exact er d
    · exact hq
    · exact hx
    · exact hy
  · rintro ((e | d) | (_ | (_ | _))) he <;> simp [net,Sym2.mem_map] at he
    · exact Ne.symm nc.1
    · exact Ne.symm nc.2

variable [Fintype V] [Fintype W] [Fintype E] [Fintype D]

/-- Different fragments and lists are allowed. The new root has precisely
the two short input edges; the single output edge is shared. -/
theorem mixed (three : 3 ≤ k) (sm : Small k n)
    (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b k i z) (r₂ : Rows h u v k j w) (diff : i ≠ z ∨ j ≠ w)
    (l : ∀ e, (L e).card = k) (r : ∀ d, (M d).card = k)
    (sz : S.card = k - 1) (tz : T.card = k - 1) (qz : Q.card = k) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ q ∈ Q,
      x ≠ y ∧ Realizes g a b L x q ∧ Realizes h u v M y q := by
  have count : Fintype.card (Edge E D) < n := by rwa [card]
  obtain ⟨s,hs,bd,miss⟩ := ordinary three r₁ r₂ diff
  have sh : ∀ f, none ∈ net g a b h u v f → (pack L M S T Q f).card = k - 1 := by
    rintro ((e | d) | (_ | (_ | _))) he <;> simp [net,Sym2.mem_map] at he
    · exact sz
    · exact tz
  have lg : ∀ f, none ∉ net g a b h u v f → (pack L M S T Q f).card = k := by
    rintro ((e | d) | (_ | (_ | _))) he <;> simp [net,Sym2.mem_map] at he
    · exact l e
    · exact r d
    · exact qz
  exact solve_iff.mp (sm _ _ count _ (loopFree ng nh)
    none (connected cg ch) ⟨.inr (some false),by simp [net]⟩ s hs bd miss _ sh lg)

/-- On two identical copies some output occurs with two distinct inputs.
The two witnessing internal colourings may differ. -/
theorem overlap (three : 3 ≤ k) (sm : Small k n) (less : 2 * Fintype.card E + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (cg : ConnectedAt g a)
    (ord : Rows g a b k i z) (diff : i ≠ z)
    (l : ∀ e, (L e).card = k) (sz : S.card = k - 1) (qz : Q.card = k) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ q ∈ Q,
      x ≠ y ∧ Realizes g a b L x q ∧ Realizes g a b L y q :=
  mixed three sm (by omega) ng ng cg cg ord ord (.inl diff) l l sz sz qz

theorem bound (three : 3 ≤ k) (sm : Small k n)
    (ng : ∀ e, ¬ (g e).IsDiag) (cg : ConnectedAt g a)
    (ord : Rows g a b k i z) (diff : i ≠ z)
    (l : ∀ e, (L e).card = k) (sz : S.card = k - 1) (qz : Q.card = k)
    (unique : ∀ x ∈ S, ∀ y ∈ S, ∀ q ∈ Q,
      Realizes g a b L x q → Realizes g a b L y q → x = y) :
    n ≤ 2 * Fintype.card E + 3 := by
  apply le_of_not_gt
  intro less
  obtain ⟨x,hx,y,hy,q,hq,ne,h₁,h₂⟩ := overlap three sm less ng cg ord diff l sz qz
  exact ne (unique x hx y hy q hq h₁ h₂)

/-- A common output is blocked if no two distinct inputs can use it
on the two sides. Every finite set of such outputs has size at most k-1. -/
theorem blocked (three : 3 ≤ k) (sm : Small k n)
    (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b k i z) (r₂ : Rows h u v k j w) (diff : i ≠ z ∨ j ≠ w)
    (l : ∀ e, (L e).card = k) (r : ∀ d, (M d).card = k)
    (sz : S.card = k - 1) (tz : T.card = k - 1)
    (deny : ∀ q ∈ Q, ∀ x ∈ S, ∀ y ∈ T,
      Realizes g a b L x q → Realizes h u v M y q → x = y) :
    Q.card < k := by
  apply lt_of_not_ge
  intro big
  obtain ⟨B,sub,cardB⟩ := exists_subset_card_eq big
  obtain ⟨x,hx,y,hy,q,hq,ne,p₁,p₂⟩ :=
    mixed three sm less ng nh cg ch r₁ r₂ diff l r sz tz cardB
  exact ne (deny q (sub hq) x hx y hy p₁ p₂)

/-- The binary input test only examines the two opposite orders. -/
theorem mixedThree {s t : ℕ} (sm : Small 3 n)
    (less : Fintype.card E + Fintype.card D + 3 < n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b 3 i z) (r₂ : Rows h u v 3 j w) (diff : i ≠ z ∨ j ≠ w)
    (l : ∀ e, (L e).card = 3) (r : ∀ d, (M d).card = 3) (st : s ≠ t)
    (deny : ∀ q ∈ Q,
      (¬ Realizes g a b L s q ∨ ¬ Realizes h u v M t q) ∧
      (¬ Realizes g a b L t q ∨ ¬ Realizes h u v M s q)) :
    Q.card ≤ 2 := by
  have sz : ({s,t} : Finset ℕ).card = 3 - 1 := by simp [st]
  have hit : ∀ q ∈ Q, ∀ x ∈ ({s,t} : Finset ℕ), ∀ y ∈ ({s,t} : Finset ℕ),
      Realizes g a b L x q → Realizes h u v M y q → x = y := by
    intro q hq x hx y hy p₁ p₂
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact ((deny q hq).1.elim (fun no => no p₁) (fun no => no p₂)).elim
    · exact ((deny q hq).2.elim (fun no => no p₁) (fun no => no p₂)).elim
    · rfl
  exact Nat.le_of_lt_succ (blocked le_rfl sm less ng nh cg ch r₁ r₂ diff l r sz sz hit)

#print axioms card
#print axioms loopFree
#print axioms connected
#print axioms glued
#print axioms read
#print axioms atRoot
#print axioms solve_iff
#print axioms Rows.swap
#print axioms Rows.align
#print axioms ordinary
#print axioms mixed
#print axioms overlap
#print axioms bound
#print axioms blocked
#print axioms mixedThree

end LECC.Twin
