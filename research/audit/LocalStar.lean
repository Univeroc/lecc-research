import GeneralListEdgeColoringSpec
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
open Finset
open scoped Classical
open LECC.General
namespace LECC.LocalStar

/- This reduction does not prove the bounded local palette assertion. -/
noncomputable section

variable {V E : Type} [Fintype E] {k : ℕ}

def pal (g : E → Sym2 V) (L : E → Finset ℕ) (v : V) : Finset ℕ :=
  (univ.filter fun e => v ∈ g e).biUnion L

theorem memPal {g : E → Sym2 V} {L : E → Finset ℕ} {v : V} {x : ℕ} :
    x ∈ pal g L v ↔ ∃ e, v ∈ g e ∧ x ∈ L e := by
  simp [pal]

def AtDegree (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    ∃ f : E → ℕ, Proper g f ∧ ∀ e, f e ∈ L e

def Bounded (k b : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
    ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
    (∀ v, (pal g L v).card ≤ b) →
    ∃ f : E → ℕ, Proper g f ∧ ∀ e, f e ∈ L e

/-- Two different occurrences for every colour would occupy too many
ordinary edge colour / list position pairs. -/
theorem single {g : E → Sym2 V} {c : E → ℕ} {L : E → Finset ℕ}
    (hc : Proper g c) (ck : ∀ e, c e < k) (lk : ∀ e, (L e).card = k)
    (v : V) (h : k*k/2 < (pal g L v).card) :
    ∃ x ∈ pal g L v, ∃ e, v ∈ g e ∧ x ∈ L e ∧
        ∀ j, v ∈ g j → x ∈ L j → j = e := by
  by_contra no
  have twice : ∀ x : ↥(pal g L v), ∃ d : Bool → E, Function.Injective d ∧
      ∀ i, v ∈ g (d i) ∧ x.val ∈ L (d i) := by
    intro x
    obtain ⟨e, ve, xe⟩ := memPal.mp x.property
    have ex : ∃ j, v ∈ g j ∧ x.val ∈ L j ∧ j ≠ e := by
      by_contra bad
      exact no ⟨x, x.property, e, ve, xe, fun j vj xj =>
        by_contra fun ne => bad ⟨j,vj,xj,ne⟩⟩
    obtain ⟨j,vj,xj,ne⟩ := ex
    refine ⟨fun b => if b then j else e, ?_, ?_⟩
    · intro a b
      cases a <;> cases b <;> simp [ne, Ne.symm ne]
    · intro a
      cases a
      · exact ⟨ve,xe⟩
      · exact ⟨vj,xj⟩
  choose d inj occ using twice
  let r (e : E) : ↥(L e) ≃ Fin k :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (lk e))
  let p (t : ↥(pal g L v) × Bool) : Fin k × Fin k :=
    (⟨c (d t.1 t.2), ck _⟩, r (d t.1 t.2) ⟨t.1.val, (occ t.1 t.2).2⟩)
  have ip : Function.Injective p := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have ce : c (d x i) = c (d y j) := congrArg (fun z => z.1.val) eq
    have de : d x i = d y j := by
      by_contra ne
      exact hc _ _ ⟨ne,v,(occ x i).1,(occ y j).1⟩ ce
    have ri := congrArg Prod.snd eq
    change r (d x i) ⟨x.val, (occ x i).2⟩ = r (d y j) ⟨y.val, (occ y j).2⟩ at ri
    have val : ∀ (a b : E) (hx : x.val ∈ L a) (hy : y.val ∈ L b),
        a = b → r a ⟨x.val,hx⟩ = r b ⟨y.val,hy⟩ → x = y := by
      rintro a b hx hy rfl he
      exact Subtype.ext (congrArg (fun z : ↥(L a) => z.val) ((r a).injective he))
    have xy := val _ _ _ _ de ri
    subst y
    exact Prod.ext rfl (inj x de)
  have size := Fintype.card_le_of_injective p ip
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool] at size
  omega

/-- The fresh end of the chain uses the new list. The ordinary colours
other than the colour of the original edge index the parallel edges. -/
def wire {A : Type} (g : E → Sym2 V) (e : E) (v w : V) :
    E ⊕ Option A → Sym2 (V ⊕ Bool)
  | .inl j => if j = e then s(.inr true, .inl w) else (g j).map Sum.inl
  | .inr none => s(.inl v, .inr false)
  | .inr (some _) => s(.inr false, .inr true)

def tables {A : Type} (L : E → Finset ℕ) (Q : Finset ℕ) :
    E ⊕ Option A → Finset ℕ
  | .inl j => L j
  | .inr _ => Q

variable {A : Type} {g : E → Sym2 V} {e : E} {v w : V} {L : E → Finset ℕ}

omit [Fintype E] in
theorem old (j : E) (u : V) :
    Sum.inl u ∈ wire (A := A) g e v w (.inl j) ↔
    (if j = e then u = w else u ∈ g j) := by
  by_cases h : j = e
  · simp [wire,h,Sym2.mem_iff]
  · simp only [wire, ite_eq_right h]
    generalize g j = z
    induction z using Sym2.inductionOn
    simp [Sym2.mem_iff]

omit [Fintype E] in
theorem new (j : E) (b : Bool) :
    Sum.inr b ∈ wire (A := A) g e v w (.inl j) ↔ j = e ∧ b = true := by
  by_cases h : j = e
  · simp [wire,h,Sym2.mem_iff]
  · simp only [wire, h, false_and]
    generalize g j = z
    induction z using Sym2.inductionOn
    simp [Sym2.mem_iff]

omit [Fintype E] in
theorem loops (hg : ∀ j, ¬(g j).IsDiag) :
    ∀ j, ¬(wire (A := A) g e v w j).IsDiag := by
  rintro (j | _ | a)
  · by_cases h : j = e
    · simp [wire,h,Sym2.mk_isDiag_iff]
    · simp only [wire, ite_eq_right h]
      have hj := hg j
      generalize g j = z at *
      induction z using Sym2.inductionOn
      simp [Sym2.mk_isDiag_iff] at *
      assumption
  · simp [wire,Sym2.mk_isDiag_iff]
  · simp [wire,Sym2.mk_isDiag_iff]

private abbrev sumFin (E A : Type) [Fintype E] [Fintype A] : Fintype (E ⊕ A) :=
  ⟨(univ.image Sum.inl) ∪ (univ.image Sum.inr), by
    rintro (x | y)
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ x))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ y))⟩

local instance (priority := low) {X Y : Type} [Fintype X] [Fintype Y] : Fintype (X ⊕ Y) :=
  sumFin X Y

omit [Fintype E] in
theorem ordinary {c : E → ℕ} (hc : Proper g c) (ck : ∀ j, c j < k)
    (ge : g e = s(v,w)) (vw : v ≠ w) :
    let I := (range k).erase (c e)
    ∃ d, Proper (wire (A := ↥I) g e v w) d ∧ ∀ j, d j < k := by
  let I := (range k).erase (c e)
  let b : Option ↥I → ℕ
    | none => c e
    | some a => a.val
  have diff (a : ↥I) : a.val ≠ c e := (mem_erase.mp a.property).1
  have ib : Function.Injective b := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (diff j h.symm).elim
    · exact (diff i h).elim
    · exact congrArg some (Subtype.ext h)
  let d : E ⊕ Option ↥I → ℕ := Sum.elim c b
  have left (i : E) (u : V) (hu : Sum.inl u ∈ wire (A := ↥I) g e v w (.inl i)) :
      u ∈ g i := by
    rw [old] at hu
    split at hu
    · subst i
      rw [ge, Sym2.mem_iff]
      exact Or.inr hu
    · exact hu
  have cross (i : E) (j : Option ↥I) (z : V ⊕ Bool)
      (hi : z ∈ wire (A := ↥I) g e v w (.inl i))
      (hj : z ∈ wire (A := ↥I) g e v w (.inr j)) : c i ≠ b j := by
    cases z with
    | inl u =>
      cases j with
      | some a => simp [wire,Sym2.mem_iff] at hj
      | none =>
        simp [wire,Sym2.mem_iff] at hj
        subst u
        have ne : i ≠ e := by
          intro eq
          subst i
          simp [old] at hi
          exact vw hi
        exact hc i e ⟨ne,v,left i v hi,by rw [ge]; exact Sym2.mem_mk_left v w⟩
    | inr u =>
      obtain ⟨rfl,rfl⟩ := (new _ _).mp hi
      cases j with
      | none => simp [wire,Sym2.mem_iff] at hj
      | some a => exact (diff a).symm
  refine ⟨d, ?_, ?_⟩
  · rintro (i | i) (j | j) ⟨ne, z, hi, hj⟩
    · cases z with
      | inl u => exact hc _ _ ⟨fun eq => ne (congrArg Sum.inl eq),u,left _ _ hi,left _ _ hj⟩
      | inr u => exact (ne (congrArg Sum.inl (((new _ _).mp hi).1.trans ((new _ _).mp hj).1.symm))).elim
    · exact cross _ _ _ hi hj
    · exact (cross _ _ _ hj hi).symm
    · exact fun eq => ne (congrArg Sum.inr (ib eq))
  · rintro (i | _ | a)
    · exact ck i
    · exact ck e
    · exact mem_range.mp (mem_erase.mp a.property).2

/- At the new left vertex the k different colours cover Q.
The k-1 parallel edges rule out all but one of these at the right. -/
omit [Fintype E] in
theorem transmit [Fintype A] {Q : Finset ℕ} (count : Q.card = Fintype.card A + 1)
    {f : E ⊕ Option A → ℕ} (ok : Proper (wire g e v w) f)
    (ins : ∀ j, f j ∈ tables L Q j) (hq : f (.inl e) ∈ Q) :
    f (.inl e) = f (.inr none) := by
  let b (a : Option A) := f (.inr a)
  have hit (a : Option A) : Sum.inr false ∈ wire (A := A) g e v w (.inr a) := by
    cases a <;> simp [wire,Sym2.mem_iff]
  have ib : Function.Injective b := by
    intro i j eq
    by_contra ne
    exact ok _ _ ⟨by simpa using ne,_,hit i,hit j⟩ eq
  have allQ : univ.image b = Q := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ins (.inr a)
    · rw [card_image_of_injective _ ib,card_univ,Fintype.card_option,count]
  obtain ⟨a,_,he⟩ := mem_image.mp (allQ.symm ▸ hq : f (.inl e) ∈ univ.image b)
  cases a with
  | none => exact he.symm
  | some i =>
    exact (ok (.inr (some i)) (.inl e)
      ⟨by simp,.inr true,by simp [wire,Sym2.mem_iff],by simp [wire,Sym2.mem_iff]⟩ he).elim

omit [Fintype E] in
theorem readback [Fintype A] {Q : Finset ℕ} {x : ℕ}
    (ge : g e = s(v,w)) (only : ∀ j, v ∈ g j → x ∈ L j → j = e)
    (keep : (L e).erase x ⊆ Q) (count : Q.card = Fintype.card A + 1)
    {f : E ⊕ Option A → ℕ} (ok : Proper (wire g e v w) f)
    (ins : ∀ j, f j ∈ tables L Q j) :
    ∃ a, Proper g a ∧ ∀ j, a j ∈ L j := by
  have one (j : E) (ne : j ≠ e) (u : V) (he : u ∈ g e) (hj : u ∈ g j) :
      f (.inl e) ≠ f (.inl j) := by
    rw [ge,Sym2.mem_iff] at he
    have hj' : Sum.inl u ∈ wire (A := A) g e v w (.inl j) := by simpa [old,ne]
    rcases he with rfl | rfl
    · intro eq
      by_cases hx : f (.inl e) = x
      · exact ne (only j hj (by rw [← hx,eq]; exact ins (.inl j)))
      have forced := transmit count ok ins (keep (mem_erase.mpr ⟨hx,ins (.inl e)⟩))
      exact ok (.inr none) (.inl j) ⟨by simp,_,by simp [wire,Sym2.mem_iff],hj'⟩
        (forced.symm.trans eq)
    · exact ok _ _ ⟨by simp [ne.symm],_,by simp [old],hj'⟩
  refine ⟨fun j => f (.inl j),?_,fun j => ins (.inl j)⟩
  rintro i j ⟨ne,u,hi,hj⟩
  by_cases ie : i = e
  · subst i
    exact one j ne.symm u hi hj
  by_cases je : j = e
  · subst j
    exact (one i ne u hj hi).symm
  exact ok _ _ ⟨by simp [ne],.inl u,by simpa [old,ie],by simpa [old,je]⟩

/-- A finite set covering every incidence (vertex, colour) at stars
above budget, even if the ambient vertex type is infinite. -/
def Covers (g : E → Sym2 V) (L : E → Finset ℕ) (b : ℕ) (S : Finset (V × ℕ)) : Prop :=
  ∀ u, b < (pal g L u).card → ∀ z ∈ pal g L u, (u,z) ∈ S

theorem start (g : E → Sym2 V) (L : E → Finset ℕ) (b : ℕ) :
    ∃ S, Covers g L b S := by
  have split : ∀ j, ∃ u w, g j = s(u,w) := by
    intro j
    generalize g j = t
    induction t using Sym2.inductionOn
    exact ⟨_,_,rfl⟩
  choose l r hr using split
  refine ⟨univ.biUnion (fun j => ({l j, r j} : Finset V) ×ˢ L j), ?_⟩
  intro u _ z hz
  obtain ⟨j,hj,lj⟩ := memPal.mp hz
  rw [hr,Sym2.mem_iff] at hj
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨by simpa using hj, lj⟩⟩

theorem decrease [Fintype A] {b x y : ℕ} {S : Finset (V × ℕ)}
    (cov : Covers g L b S) (large : b < (pal g L v).card)
    (ge : g e = s(v,w)) (vw : v ≠ w)
    (xe : x ∈ L e) (only : ∀ j, v ∈ g j → x ∈ L j → j = e)
    (yp : y ∈ pal g L v) (yn : y ∉ L e)
    (small : (L e).card + 1 ≤ b) :
    ∃ S', Covers (wire (A := A) g e v w) (tables L (insert y ((L e).erase x))) b S' ∧
      S'.card < S.card := by
  let Q := insert y ((L e).erase x)
  let G := wire (A := A) g e v w
  let M := tables (A := A) L Q
  have hv : v ∈ g e := by rw [ge]; exact Sym2.mem_mk_left _ _
  have xy : y ≠ x := fun h => yn (h.symm ▸ xe)
  have bd (a : Bool) : pal G M (.inr a) ⊆ insert y (L e) := by
    intro z hz
    obtain ⟨j,hj,lj⟩ := memPal.mp hz
    cases j with
    | inl j =>
      have je : j = e := ((new _ _).mp hj).1
      subst j
      exact mem_insert_of_mem (show z ∈ L e from lj)
    | inr i =>
      change z ∈ Q at lj
      rcases mem_insert.mp lj with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mp h).2
  have stay (u : V) (z : ℕ) (hz : z ∈ pal G M (.inl u)) :
      z ∈ pal g L u ∧ (u,z) ≠ (v,x) := by
    obtain ⟨j,hj,lj⟩ := memPal.mp hz
    cases j with
    | inl j =>
      have hi := (old _ _).mp hj
      change z ∈ L j at lj
      split at hi
      · subst j
        subst u
        exact ⟨memPal.mpr ⟨e,by rw [ge]; exact Sym2.mem_mk_right _ _,lj⟩,
          fun eq => vw (congrArg Prod.fst eq).symm⟩
      · rename_i ne
        refine ⟨memPal.mpr ⟨j,hi,lj⟩,?_⟩
        intro eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ne (only j hi lj)
    | inr i =>
      cases i with
      | some a => simp [G,wire,Sym2.mem_iff] at hj
      | none =>
        simp [G,wire,Sym2.mem_iff] at hj
        subst u
        change z ∈ Q at lj
        rcases mem_insert.mp lj with eq | h
        · subst z
          exact ⟨yp,fun eq => xy (congrArg Prod.snd eq)⟩
        · obtain ⟨ne,ze⟩ := mem_erase.mp h
          exact ⟨memPal.mpr ⟨e,hv,ze⟩,fun eq => ne (congrArg Prod.snd eq)⟩
  let lift (p : V × ℕ) : (V ⊕ Bool) × ℕ := (.inl p.1, p.2)
  refine ⟨(S.erase (v,x)).image lift,?_,?_⟩
  · rintro (u | a) h z hz
    · have sub : pal G M (.inl u) ⊆ pal g L u := fun _ hp => (stay u _ hp).1
      have big := lt_of_lt_of_le h (card_le_card sub)
      have hs := stay u z hz
      exact mem_image.mpr ⟨(u,z),mem_erase.mpr ⟨hs.2,cov u big z hs.1⟩,rfl⟩
    · exact (Nat.not_le_of_gt h (((card_le_card (bd a)).trans
        (card_insert_le y (L e))).trans small)).elim
  · have hmem := cov v large x (memPal.mpr ⟨e,hv,xe⟩)
    exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem hmem)

theorem reduce_bound {b : ℕ} (bk : k+1 ≤ b) (bt : k*k/2 ≤ b) (target : Bounded k b) :
    AtDegree k := by
  suffices aux : ∀ n : ℕ, ∀ (V E : Type) [Fintype E] (g : E → Sym2 V),
      (∀ e, ¬ (g e).IsDiag) → ∀ c : E → ℕ, Proper g c → (∀ e, c e < k) →
      ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      ∀ S, Covers g L b S → S.card ≤ n → ∃ a, Proper g a ∧ ∀ j, a j ∈ L j by
    intro V E inst g hg c hc ck L lk
    obtain ⟨S,hS⟩ := start g L b
    exact aux _ V E g hg c hc ck L lk S hS le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E inst g hg c hc ck L lk S cov sn
    by_cases h : ∀ v, (pal g L v).card ≤ b
    · exact target V E g hg c hc ck L lk h
    obtain ⟨v,hv⟩ := not_forall.mp h
    have large := Nat.lt_of_not_ge hv
    obtain ⟨x,_,e,ve,xe,only⟩ := single hc ck lk v (lt_of_le_of_lt bt large)
    let w := Sym2.Mem.other ve
    have ge : g e = s(v,w) := (Sym2.other_spec ve).symm
    have vw : v ≠ w := fun eq => hg e (by rw [ge,Sym2.mk_isDiag_iff]; exact eq)
    obtain ⟨y,yp,yn⟩ := exists_mem_notMem_of_card_lt_card
      (show (L e).card < (pal g L v).card by rw [lk]; omega)
    let Q := insert y ((L e).erase x)
    let I := (range k).erase (c e)
    have qk : Q.card = k := by
      have hy : y ∉ (L e).erase x := fun H => yn (mem_erase.mp H).2
      exact (card_insert_of_notMem hy).trans ((card_erase_add_one xe).trans (lk e))
    have cnt : Q.card = Fintype.card ↥I + 1 := by
      rw [Fintype.card_coe, qk]
      exact ((card_erase_add_one (mem_range.mpr (ck e))).trans (card_range k)).symm
    obtain ⟨d,pd,dk⟩ := ordinary hc ck ge vw
    obtain ⟨T,ct,ts⟩ := decrease (A := ↥I) cov large ge vw xe only yp yn
      (by rw [lk]; exact bk)
    have tk : ∀ j, (tables (A := ↥I) L Q j).card = k := by
      rintro (j | i)
      · exact lk j
      · exact qk
    obtain ⟨f,pf,ff⟩ := ih _ (lt_of_lt_of_le ts sn) _ _ _ (loops hg) d pd dk _ tk T ct le_rfl
    exact readback ge only (subset_insert _ _) cnt pf ff

def cap (k : ℕ) := max (k+1) (k*k/2)

theorem degree_iff (k : ℕ) : AtDegree k ↔ Bounded k (cap k) :=
  ⟨fun h V E _ g hg c hc ck L lk _ => h V E g hg c hc ck L lk,
   reduce_bound (le_max_left _ _) (le_max_right _ _)⟩

theorem cubic : AtDegree 3 ↔ Bounded 3 4 := degree_iff 3

theorem target_iff_local : Target ↔ ∀ k, Bounded k (cap k) := by
  rw [target_iff_targetWithWitness]
  constructor
  · intro h k V E inst g hg c hc ck L lk _
    exact h V E g hg k ⟨c,hc,ck⟩ L (fun j => (lk j).ge)
  · rintro h V E inst g hg k ⟨c,hc,ck⟩ L big
    choose S sub eq using fun e => exists_subset_card_eq (big e)
    obtain ⟨a,ha,sa⟩ := (degree_iff k).mpr (h k) V E g hg c hc ck S eq
    exact ⟨a,ha,fun j => sub j (sa j)⟩

#print axioms cubic
#print axioms target_iff_local
end
end LECC.LocalStar
