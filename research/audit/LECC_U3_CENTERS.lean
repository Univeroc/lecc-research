import LECC_U3_TWIN

/-!
# Two centres, with a short root and a separate full-list output centre

Two fragments may have different internal lists and different output
lists. Each permits two equal ordinary port colours. At the new root
the two inputs must differ, and at the second centre the outputs must
also differ. The selected root can have two neighbours of full degree.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Twin.Centers
noncomputable section

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {k n i j x y p q : ℕ}
  {L : E → Finset ℕ} {M : D → Finset ℕ} {S T P Q : Finset ℕ}

abbrev Vertex (V W : Type) := Bool ⊕ (V ⊕ W)
abbrev Edge (E D : Type) := (E ⊕ D) ⊕ (Bool ⊕ Bool)

def net (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W) :
    Edge E D → Sym2 (Vertex V W)
  | .inl (.inl e) => (g e).map (fun r => .inr (.inl r))
  | .inl (.inr d) => (h d).map (fun t => .inr (.inr t))
  | .inr (.inl false) => s(.inl true,.inr (.inl b))
  | .inr (.inl true) => s(.inl true,.inr (.inr v))
  | .inr (.inr false) => s(.inl false,.inr (.inl a))
  | .inr (.inr true) => s(.inl false,.inr (.inr u))

def pack {A : Type} (l : E → A) (r : D → A) (x y p q : A) : Edge E D → A
  | .inl (.inl e) => l e
  | .inl (.inr d) => r d
  | .inr (.inl false) => p
  | .inr (.inl true) => q
  | .inr (.inr false) => x
  | .inr (.inr true) => y

theorem card [Fintype E] [Fintype D] :
    Fintype.card (Edge E D) = Fintype.card E + Fintype.card D + 4 := by
  simp [Edge]

theorem loopFree (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  rintro ((e | d) | ((_ | _) | (_ | _)))
  · exact fun he => ng e ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Sum.inr.inj eq))).mp he)
  · exact fun hd => nh d ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Sum.inr.inj eq))).mp hd)
  all_goals simp [net,Sym2.mk_isDiag_iff]

theorem connected (hg : ConnectedAt g a) (hh : ConnectedAt h u) :
    ConnectedAt (net g a b h u v) (.inl false) := by
  intro A root step
  have left : ∀ t, A (.inr (.inl t)) := by
    apply hg (fun s => A (.inr (.inl s)))
    · exact step (.inr (.inr false)) (.inl false) _ (by simp [net]) (by simp [net]) root
    intro e r s hr hs
    exact step (.inl (.inl e)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)
  rintro ((_ | _) | (t | r))
  · exact root
  · exact step (.inr (.inl false)) _ _ (by simp [net]) (by simp [net]) (left b)
  · exact left t
  · apply hh (fun s => A (.inr (.inr s))) _ _ r
    · exact step (.inr (.inr true)) (.inl false) _ (by simp [net]) (by simp [net]) root
    intro d r s hr hs
    exact step (.inl (.inr d)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)

theorem glued {l : E → ℕ} {r : D → ℕ} (hl : Fits g a b l x p)
    (hr : Fits h u v r y q) (xy : x ≠ y) (pq : p ≠ q) :
    Proper (net g a b h u v) (pack l r x y p q) := by
  obtain ⟨pl,la,lb,lab⟩ := hl
  obtain ⟨pr,ru,rv,ruv⟩ := hr
  rintro e f ⟨ne,((_ | _) | (t | s)),he,hf⟩
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact xy
    · exact xy.symm
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pq
    · exact pq.symm
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pl e f ⟨ne,t,he,hf⟩
    · exact lb e (hf ▸ he)
    · exact la e (hf ▸ he)
    · exact (lb f (he ▸ hf)).symm
    · exact (lab (hf.symm.trans he)).symm
    · exact (la f (he ▸ hf)).symm
    · exact lab (he.symm.trans hf)
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pr d j ⟨ne,s,he,hf⟩
    · exact rv d (hf ▸ he)
    · exact ru d (hf ▸ he)
    · exact (rv j (he ▸ hf)).symm
    · exact (ruv (hf.symm.trans he)).symm
    · exact (ru j (he ▸ hf)).symm
    · exact ruv (he.symm.trans hf)

theorem read {c : Edge E D → ℕ} (pc : Proper (net g a b h u v) c) :
    c (.inr (.inr false)) ≠ c (.inr (.inr true)) ∧
    c (.inr (.inl false)) ≠ c (.inr (.inl true)) ∧
    Fits g a b (fun e => c (.inl (.inl e))) (c (.inr (.inr false))) (c (.inr (.inl false))) ∧
    Fits h u v (fun d => c (.inl (.inr d))) (c (.inr (.inr true))) (c (.inr (.inl true))) := by
  refine ⟨pc _ _ ⟨by simp, .inl false, by simp [net], by simp [net]⟩,
    pc _ _ ⟨by simp, .inl true, by simp [net], by simp [net]⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rintro e f ⟨ne,t,he,hf⟩
    exact pc _ _ ⟨by simpa using ne, .inr (.inl t),
      Sym2.mem_map.mpr ⟨t,he,rfl⟩,Sym2.mem_map.mpr ⟨t,hf,rfl⟩⟩
  · intro e he
    exact pc _ _ ⟨by simp,.inr (.inl a),Sym2.mem_map.mpr ⟨a,he,rfl⟩, by simp [net]⟩
  · intro e he
    exact pc _ _ ⟨by simp,.inr (.inl b),Sym2.mem_map.mpr ⟨b,he,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,.inr (.inl a),by simp [net],by simp [net]⟩
  · rintro d j ⟨ne,t,hd,hj⟩
    exact pc _ _ ⟨by simpa using ne,.inr (.inr t),
      Sym2.mem_map.mpr ⟨t,hd,rfl⟩,Sym2.mem_map.mpr ⟨t,hj,rfl⟩⟩
  · intro d hd
    exact pc _ _ ⟨by simp,.inr (.inr u),Sym2.mem_map.mpr ⟨u,hd,rfl⟩, by simp [net]⟩
  · intro d hd
    exact pc _ _ ⟨by simp,.inr (.inr v),Sym2.mem_map.mpr ⟨v,hd,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,.inr (.inr u),by simp [net],by simp [net]⟩

theorem atRoot (f : Edge E D) :
    Sum.inl false ∈ net g a b h u v f ↔
      f = .inr (.inr false) ∨ f = .inr (.inr true) := by
  rcases f with ((e | d) | ((_ | _) | (_ | _))) <;> simp [net,Sym2.mem_map]

theorem solve_iff :
    (∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M S T P Q e) ↔
    ∃ x ∈ S, ∃ y ∈ T, ∃ p ∈ P, ∃ q ∈ Q,
      x ≠ y ∧ p ≠ q ∧ Realizes g a b L x p ∧ Realizes h u v M y q := by
  constructor
  · rintro ⟨c,ok,mem⟩
    obtain ⟨xy,pq,left,right⟩ := read ok
    exact ⟨_,mem (.inr (.inr false)),_,mem (.inr (.inr true)),
      _,mem (.inr (.inl false)),_,mem (.inr (.inl true)),
      xy,pq,⟨_,left,fun e => mem (.inl (.inl e))⟩,⟨_,right,fun d => mem (.inl (.inr d))⟩⟩
  · rintro ⟨x,hx,y,hy,p,hp,q,hq,xy,pq,⟨l,hl,ml⟩,⟨r,hr,mr⟩⟩
    refine ⟨pack l r x y p q, glued hl hr xy pq,?_⟩
    rintro ((e | d) | ((_ | _) | (_ | _)))
    · exact ml e
    · exact mr d
    · exact hp
    · exact hq
    · exact hx
    · exact hy

theorem ordinary (three : 3 ≤ k) (r₁ : Rows g a b k i i) (r₂ : Rows h u v k j j) :
    ∃ s, Proper (net g a b h u v) s ∧ (∀ f, s f < k) ∧
      (∀ f, Sum.inl false ∈ net g a b h u v f → s f ≠ 2) := by
  have h₀ : 0 < k := by omega
  have h₁ : 1 < k := by omega
  obtain ⟨_,_,l,left,el⟩ := r₁.align h₀ h₀ (by simp)
  obtain ⟨_,_,r,right,er⟩ := r₂.align h₁ h₁ (by simp)
  refine ⟨pack l r 0 1 0 1, glued left right (by decide) (by decide),?_,?_⟩
  · rintro ((e | d) | ((_ | _) | (_ | _)))
    · exact el e
    · exact er d
    · exact h₀
    · exact h₁
    · exact h₀
    · exact h₁
  · intro f hf
    rcases (atRoot f).mp hf with rfl | rfl <;> simp [pack]

/-- Input disagreement implies output agreement for every feasible pair. -/
def Collide (g : E → Sym2 V) (a b : V) (L : E → Finset ℕ)
    (h : D → Sym2 W) (u v : W) (M : D → Finset ℕ) (S T P Q : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ∀ p ∈ P, ∀ q ∈ Q,
    x ≠ y → Realizes g a b L x p → Realizes h u v M y q → p = q

theorem fail_iff :
    (¬ ∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M S T P Q e) ↔
    Collide g a b L h u v M S T P Q := by
  rw [solve_iff]
  constructor
  · intro no x hx y hy p hp q hq xy left right
    by_contra ne
    exact no ⟨x,hx,y,hy,p,hp,q,hq,xy,ne,left,right⟩
  · rintro hit ⟨x,hx,y,hy,p,hp,q,hq,xy,ne,left,right⟩
    exact ne (hit x hx y hy p hp q hq xy left right)

/-- This is the real-edge cut formulation on the support. -/
theorem linked {p : V} (cg : ConnectedAt g p) :
    ∀ A : E → Prop, (∃ e, A e) → (∃ f, ¬ A f) →
      ∃ e f, A e ∧ ¬ A f ∧ Adj g e f := by
  rintro A ⟨i,hi⟩ ⟨j,hj⟩
  by_contra no
  let R (v : V) := ∃ e, A e ∧ v ∈ g e
  have step (f : E) (r : V) (hr : r ∈ g f) (a : R r) : A f := by
    obtain ⟨e,he,er⟩ := a
    by_contra neg
    exact no ⟨e,f,he,neg,fun eq => neg (eq ▸ he),r,er,hr⟩
  have path : ∀ v, R p ↔ R v := by
    apply cg (fun v => R p ↔ R v) Iff.rfl
    intro f r t hr ht eq
    exact eq.trans ⟨fun h => ⟨f,step f r hr h,ht⟩,
      fun h => ⟨f,step f t ht h,hr⟩⟩
  have point (s : Sym2 V) : ∃ t, t ∈ s := by
    induction s using Sym2.inductionOn with
    | _ r t => exact ⟨r,by simp⟩
  obtain ⟨l,hl⟩ := point (g i)
  obtain ⟨r,hr⟩ := point (g j)
  exact hj (step j r hr ((path r).mp ((path l).mpr ⟨i,hi,hl⟩)))

/-- Degrees count real edges, keeping parallel edges separate. -/
def starAt [Fintype E] (g : E → Sym2 V) (r : V) : Finset E :=
  univ.filter (fun e => r ∈ g e)

def Two (g : E → Sym2 V) (a : V) : Prop :=
  ∃ e f, e ≠ f ∧ a ∈ g e ∧ a ∈ g f

def Next (g : E → Sym2 V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ e, a ∈ g e ∧ b ∈ g e

theorem next_iff (t : Vertex V W) :
    Next (net g a b h u v) (.inl false) t ↔
      t = .inr (.inl a) ∨ t = .inr (.inr u) := by
  constructor
  · rintro ⟨ne,f,hf,ht⟩
    rcases (atRoot f).mp hf with rfl | rfl
    · exact .inl ((Sym2.mem_iff.mp ht).resolve_left (Ne.symm ne))
    · exact .inr ((Sym2.mem_iff.mp ht).resolve_left (Ne.symm ne))
  · rintro (rfl | rfl)
    · exact ⟨by simp,.inr (.inr false),by simp [net],by simp [net]⟩
    · exact ⟨by simp,.inr (.inr true),by simp [net],by simp [net]⟩

/-- Actual right-side witnesses suffice. For each left input, choose
a different right input; all corresponding left outputs must agree. -/
theorem Collide.forces (hit : Collide g a b L h u v M S T P Q)
    (sz : 1 < T.card) (give : ∀ y ∈ T, ∃ q ∈ Q, Realizes h u v M y q) :
    ∃ f : ℕ → ℕ, ∀ x ∈ S, ∀ p ∈ P, Realizes g a b L x p → p = f x := by
  have each (x : ℕ) : ∃ w, x ∈ S → ∀ p ∈ P, Realizes g a b L x p → p = w := by
    have small : ({x} : Finset ℕ).card < T.card := by simpa using sz
    obtain ⟨y,hy,ne⟩ := exists_mem_notMem_of_card_lt_card small
    obtain ⟨q,hq,r⟩ := give y hy
    exact ⟨q,fun hx p hp l => hit x hx y hy p hp q hq
      (fun eq => ne (mem_singleton.mpr eq.symm)) l r⟩
  choose f hf using each
  exact ⟨f,hf⟩

theorem Collide.symm (hit : Collide g a b L h u v M S T P Q) :
    Collide h u v M g a b L T S Q P :=
  fun y hy x hx q hq p hp ne ry rx => (hit x hx y hy p hp q hq ne.symm rx ry).symm

/-- Every short input colour is occupied simultaneously in one real
internal colouring. Only an output witness for each p is needed. -/
theorem cover [Fintype E] (ab : a ≠ b) (sz : S.card < P.card)
    (out : ∀ p ∈ P, ∃ z, Realizes g a b L z p)
    (forced : ∃ f : ℕ → ℕ, ∀ x ∈ S, ∀ p ∈ P, Realizes g a b L x p → p = f x) :
    ∃ c, Proper g c ∧ (∀ e, c e ∈ L e) ∧ S ⊆ (starAt g a).image c := by
  obtain ⟨f,hf⟩ := forced
  obtain ⟨p,hp,nf⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image f).card < P.card from card_image_le.trans_lt sz)
  obtain ⟨_,c,⟨ok,_,free,_⟩,mem⟩ := out p hp
  refine ⟨c,ok,mem,?_⟩
  intro x hx
  by_contra no
  have away (e) (ha : a ∈ g e) : c e ≠ x :=
    fun eq => no (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,ha⟩,eq⟩)
  have real : Realizes g a b L x p := ⟨c,⟨ok,away,free,fun eq => (ab eq).elim⟩,mem⟩
  exact nf (mem_image.mpr ⟨x,hx,(hf x hx p hp real).symm⟩)

/-- The internal degree equals k-1. This conclusion only uses the
displayed port projections, with no simultaneous avoidance postulate. -/
theorem Collide.inputDegree [Fintype E] (hit : Collide g a b L h u v M S T P Q)
    (ord : Rows g a b k i i) (sz : S.card = k - 1) (ps : P.card = k)
    (tz : 1 < T.card)
    (out : ∀ p ∈ P, ∃ z, Realizes g a b L z p)
    (give : ∀ y ∈ T, ∃ q ∈ Q, Realizes h u v M y q) :
    (starAt g a).card = k - 1 := by
  obtain ⟨hi,_,s,⟨pr,miss,_,both⟩,bd⟩ := ord
  have ab : a ≠ b := fun eq => both eq rfl
  obtain ⟨c,_,_,sub⟩ := cover ab (by omega : S.card < P.card) out (hit.forces tz give)
  have lo : S.card ≤ (starAt g a).card := (card_le_card sub).trans card_image_le
  have hi' : (starAt g a).card ≤ ((range k).erase i).card := by
    apply card_le_card_of_injOn s
    · intro e he
      exact mem_erase.mpr ⟨miss e (mem_filter.mp he).2,mem_range.mpr (bd e)⟩
    intro e he f hf eq
    by_contra ne
    exact pr _ _ ⟨ne,a,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩ eq
  rw [card_erase_of_mem (mem_range.mpr hi),card_range] at hi'
  exact le_antisymm hi' (sz ▸ lo)

theorem two_of_degree [Fintype E] (big : 1 < (starAt g a).card) : Two g a := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp big
  exact ⟨e,f,ne,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩

/-- Both degree hypotheses in reselect follow from separate input and
output projections supplied by smaller fragments. -/
theorem Collide.twoInputs [Fintype E] [Fintype D] (hit : Collide g a b L h u v M S T P Q)
    (r₁ : Rows g a b 3 i i) (r₂ : Rows h u v 3 j j)
    (sz : S.card = 2) (tz : T.card = 2) (ps : P.card = 3) (qs : Q.card = 3)
    (in₁ : ∀ x ∈ S, ∃ p ∈ P, Realizes g a b L x p)
    (in₂ : ∀ y ∈ T, ∃ q ∈ Q, Realizes h u v M y q)
    (out₁ : ∀ p ∈ P, ∃ z, Realizes g a b L z p)
    (out₂ : ∀ q ∈ Q, ∃ z, Realizes h u v M z q) :
    Two g a ∧ Two h u := by
  constructor
  · apply two_of_degree
    rw [hit.inputDegree r₁ sz ps (by omega) out₁ in₂]
    decide
  · apply two_of_degree
    rw [hit.symm.inputDegree r₂ tz qs (by omega) out₂ in₁]
    decide

variable [Fintype E] [Fintype D]

theorem rootDegree :
    (starAt (net g a b h u v) (.inl false)).card = 2 := by
  have pair : starAt (net g a b h u v) (.inl false) =
      {.inr (.inr false), .inr (.inr true)} := by
    ext f
    simp only [starAt, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact atRoot f
  rw [pair]
  simp

theorem degreeLe {s : E → ℕ} (pr : Proper g s) (bd : ∀ f, s f < k) (t : V) :
    (starAt g t).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn s
  · intro f _
    exact mem_range.mpr (bd f)
  · intro i hi j hj eq
    by_contra ne
    exact pr _ _ ⟨ne,t,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩ eq

theorem degreeGe {t : V} {e f r : E} (ne : e ≠ f) (er : e ≠ r) (fr : f ≠ r)
    (he : t ∈ g e) (hf : t ∈ g f) (hr : t ∈ g r) :
    3 ≤ (starAt g t).card := by
  have sub : ({e,f,r} : Finset E) ⊆ starAt g t := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [starAt,he,hf,hr]
  have sz : ({e,f,r} : Finset E).card = 3 := by simp [ne,er,fr]
  rw [← sz]
  exact card_le_card sub

theorem bothLarge (lg : Two g a) (rh : Two h u) :
    3 ≤ (starAt (net g a b h u v) (.inr (.inl a))).card ∧
    3 ≤ (starAt (net g a b h u v) (.inr (.inr u))).card := by
  obtain ⟨e,f,ne,he,hf⟩ := lg
  obtain ⟨d,t,nt,hd,ht⟩ := rh
  constructor
  · exact degreeGe (e := .inl (.inl e)) (f := .inl (.inl f)) (r := .inr (.inr false))
      (by simpa using ne) (by simp) (by simp)
      (Sym2.mem_map.mpr ⟨a,he,rfl⟩) (Sym2.mem_map.mpr ⟨a,hf,rfl⟩) (by simp [net])
  · exact degreeGe (e := .inl (.inr d)) (f := .inl (.inr t)) (r := .inr (.inr true))
      (by simpa using nt) (by simp) (by simp)
      (Sym2.mem_map.mpr ⟨u,hd,rfl⟩) (Sym2.mem_map.mpr ⟨u,ht,rfl⟩) (by simp [net])

/-- A genuine rooted failure, with a prescribed count of real edges. -/
structure BadAt (k n : ℕ) (g : E → Sym2 V) (root : V) (L : E → Finset ℕ) : Prop where
  count : Fintype.card E = n
  loopless : ∀ e, ¬ (g e).IsDiag
  connected : ConnectedAt g root
  degree : (starAt g root).card = 2
  rows : ∃ s, Proper g s ∧ (∀ e, s e < k) ∧ (∃ j < k, ∀ e, root ∈ g e → s e ≠ j)
  sizes : ∀ e, (L e).card = if root ∈ g e then k - 1 else k
  fail : ¬ ∃ c, Proper g c ∧ ∀ e, c e ∈ L e

theorem bad (three : 3 ≤ k) (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b k i i) (r₂ : Rows h u v k j j)
    (l : ∀ e, (L e).card = k) (r : ∀ d, (M d).card = k)
    (sz : S.card = k - 1) (tz : T.card = k - 1) (ps : P.card = k) (qs : Q.card = k)
    (hit : Collide g a b L h u v M S T P Q) :
    BadAt k (Fintype.card E + Fintype.card D + 4)
      (net g a b h u v) (.inl false) (pack L M S T P Q) := by
  obtain ⟨s,hs,bd,away⟩ := ordinary three r₁ r₂
  refine ⟨card,loopFree ng nh,connected cg ch,rootDegree,
    ⟨s,hs,bd,2,three,away⟩,?_,fail_iff.mpr hit⟩
  rintro ((e | d) | ((_ | _) | (_ | _))) <;> simp [net,pack,Sym2.mem_map,l,r,sz,tz,ps,qs]

def FullNeighbors (g : E → Sym2 V) (root : V) : Prop :=
  ∃ m n, m ≠ n ∧ (∀ t, Next g root t ↔ t = m ∨ t = n) ∧
    (starAt g m).card = 3 ∧ (starAt g n).card = 3

theorem fullThree (r₁ : Rows g a b 3 i i) (r₂ : Rows h u v 3 j j)
    (lg : Two g a) (rh : Two h u) : FullNeighbors (net g a b h u v) (.inl false) := by
  obtain ⟨s,hs,bd,_⟩ := ordinary le_rfl r₁ r₂
  obtain ⟨left,right⟩ := bothLarge (b := b) (v := v) lg rh
  exact ⟨.inr (.inl a),.inr (.inr u),by simp,fun t => next_iff t,
    le_antisymm (degreeLe hs bd _) left,le_antisymm (degreeLe hs bd _) right⟩

theorem BadAt.lower [Fintype V] {root : V} {m : ℕ}
    (fail : BadAt k m g root L) (sm : Small k n) : n ≤ m := by
  apply le_of_not_gt
  intro lt
  obtain ⟨s,pr,bd,missing⟩ := fail.rows
  have pos : 0 < (starAt g root).card := by rw [fail.degree]; decide
  obtain ⟨e,he⟩ := card_pos.mp pos
  apply fail.fail
  exact sm V E (fail.count.trans_lt lt) g fail.loopless root fail.connected
    ⟨e,(mem_filter.mp he).2⟩ s pr bd missing L
    (fun i hi => by rw [fail.sizes,ite_eq_left hi])
    (fun i hi => by rw [fail.sizes,ite_eq_right hi])

/-- If this construction stays within the original minimum, it attains
that same minimum and the root may be selected with full neighbours. -/
theorem reselect [Fintype V] [Fintype W] (sm : Small 3 n)
    (budget : Fintype.card E + Fintype.card D + 4 ≤ n)
    (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag)
    (cg : ConnectedAt g a) (ch : ConnectedAt h u)
    (r₁ : Rows g a b 3 i i) (r₂ : Rows h u v 3 j j)
    (l : ∀ e, (L e).card = 3) (r : ∀ d, (M d).card = 3)
    (sz : S.card = 2) (tz : T.card = 2) (ps : P.card = 3) (qs : Q.card = 3)
    (hit : Collide g a b L h u v M S T P Q)
    (lg : Two g a) (rh : Two h u) :
    Fintype.card E + Fintype.card D + 4 = n ∧
    BadAt 3 n (net g a b h u v) (.inl false) (pack L M S T P Q) ∧
    FullNeighbors (net g a b h u v) (.inl false) := by
  have bad' := bad le_rfl ng nh cg ch r₁ r₂ l r sz tz ps qs hit
  have eq := le_antisymm budget (bad'.lower sm)
  exact ⟨eq,eq ▸ bad',fullThree r₁ r₂ lg rh⟩

#print axioms card
#print axioms loopFree
#print axioms connected
#print axioms glued
#print axioms read
#print axioms atRoot
#print axioms solve_iff
#print axioms ordinary
#print axioms fail_iff
#print axioms linked
#print axioms next_iff
#print axioms rootDegree
#print axioms degreeLe
#print axioms degreeGe
#print axioms bothLarge
#print axioms bad
#print axioms fullThree
#print axioms BadAt.lower
#print axioms reselect

#print axioms Collide.forces
#print axioms Collide.symm
#print axioms cover
#print axioms Collide.inputDegree
#print axioms two_of_degree
#print axioms Collide.twoInputs

end
end LECC.Twin.Centers
