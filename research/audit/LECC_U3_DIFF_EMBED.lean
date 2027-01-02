import LECC_U3_DIFF_CERT

/-!
# Extract a complete bipartite subgraph inside an arbitrary loopless multigraph

A copy consists only of the vertex injection and one edge on each cross pair.
All the restrictions on the other edges are derived from the ordinary
edge coloring. Neither an induced copy nor a pre-existing cut is assumed.
-/
noncomputable section
namespace U3DiffSDR.Embed

open Finset LECC.Ports LECC.General U3DiffOverlap.Rectangle U3DiffOverlap.Shrink
open scoped Classical

variable {V E : Type} {k : ℕ} {g : E → Sym2 V}

structure Copy (k : ℕ) (g : E → Sym2 V) where
  vert : Node k → V
  inj : Function.Injective vert
  pick : Cell k → E
  ends : ∀ t, g (pick t) = s(vert (.inl t.1),vert (.inr t.2))

namespace Copy

variable (H : Copy k g) {s : E → ℕ} {e f : E}

theorem injective : Function.Injective H.pick := by
  intro u v eq
  have h := congrArg g eq
  rw [H.ends,H.ends,Sym2.eq_iff] at h
  rcases h with ⟨l,r⟩|⟨l,_⟩
  · exact Prod.ext (Sum.inl.inj (H.inj l)) (Sum.inr.inj (H.inj r))
  · exact absurd (H.inj l) (by simp)

abbrev Row (b : Fin (k-1)) := H.vert (.inl b)
abbrev Col (i : Fin k) := H.vert (.inr i)

theorem row_mem (b i) : H.Row b ∈ g (H.pick (b,i)) := by simp [Row,H.ends]
theorem col_mem (b i) : H.Col i ∈ g (H.pick (b,i)) := by simp [Col,H.ends]

variable (proper : LECC.General.Proper g s) (bound : ∀ e, s e < k)
include proper
theorem row_inj (b) : Function.Injective (fun i => s (H.pick (b,i))) := by
  intro i j eq
  by_contra ne
  exact proper _ _ ⟨H.injective.ne (by simpa using ne),H.Row b,H.row_mem b i,
    H.row_mem b j⟩ eq

theorem col_inj (i) : Function.Injective (fun b => s (H.pick (b,i))) := by
  intro b c eq
  by_contra ne
  exact proper _ _ ⟨H.injective.ne (by simpa using ne),H.Col i,H.col_mem b i,
    H.col_mem c i⟩ eq

include bound
theorem all_row (b) (c : ℕ) (lt : c < k) : ∃ i, s (H.pick (b,i)) = c := by
  let r := fun i => s (H.pick (b,i))
  have full : univ.image r = range k := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (bound _)
    · rw [card_image_of_injective _ (H.row_inj proper b),card_range,card_univ,Fintype.card_fin]
  have inside : c ∈ univ.image r := full.symm ▸ mem_range.mpr lt
  obtain ⟨i,_,eq⟩ := mem_image.mp inside
  exact ⟨i,eq⟩

theorem no_row (out : e ∉ Set.range H.pick) (b) : H.Row b ∉ g e := by
  intro hit
  obtain ⟨i,eq⟩ := H.all_row proper bound b _ (bound e)
  exact proper _ _ ⟨fun he => out ⟨(b,i),he⟩,H.Row b,H.row_mem b i,hit⟩ eq

/-- An ordinary color misses at most one column. -/
theorem unique_missing (t : ℕ) (lt : t < k) (i j)
    (mi : ∀ b, s (H.pick (b,i)) ≠ t) (mj : ∀ b, s (H.pick (b,j)) ≠ t) :
    i = j := by
  choose q hq using fun b => H.all_row proper bound b t lt
  have inj : Function.Injective q := by
    intro b d eq
    apply H.col_inj proper (q d)
    rw [← eq]
    exact (hq b).trans (by rw [eq]; exact (hq d).symm)
  have full : univ.image q = univ.erase i := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨b,_,rfl⟩ := mem_image.mp hc
      exact mem_erase.mpr ⟨fun eq => mi b (eq ▸ hq b),mem_univ _⟩
    · rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),
        card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  by_contra ne
  have m : j ∈ univ.image q := full.symm ▸ mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
  obtain ⟨b,_,eq⟩ := mem_image.mp m
  exact mj b (eq ▸ hq b)

omit bound in
theorem reserved (out : e ∉ Set.range H.pick) (i) (hit : H.Col i ∈ g e) (b) :
    s (H.pick (b,i)) ≠ s e :=
  proper _ _ ⟨fun eq => out ⟨(b,i),eq⟩,H.Col i,H.col_mem b i,hit⟩

theorem same_column (out : e ∉ Set.range H.pick) (i j) (l : H.Col i ∈ g e)
    (r : H.Col j ∈ g e) : i = j :=
  H.unique_missing proper bound _ (bound e) i j (H.reserved proper out i l)
    (H.reserved proper out j r)

/-- At most one nonselected edge is incident to any column. -/
theorem only_edge (out : e ∉ Set.range H.pick) (out' : f ∉ Set.range H.pick)
    (i) (l : H.Col i ∈ g e) (r : H.Col i ∈ g f) : e = f := by
  let c := fun b => s (H.pick (b,i))
  have full : univ.image c = (range k).erase (s e) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨H.reserved proper out i l b,mem_range.mpr (bound _)⟩
    · rw [card_image_of_injective _ (H.col_inj proper i),
        card_erase_of_mem (mem_range.mpr (bound e)),card_range,card_univ,Fintype.card_fin]
  by_contra ne
  have neq := proper e f ⟨ne,H.Col i,l,r⟩
  have m : s f ∈ univ.image c := by
    rw [full]
    exact mem_erase.mpr ⟨neq.symm,mem_range.mpr (bound f)⟩
  obtain ⟨b,_,eq⟩ := mem_image.mp m
  exact H.reserved proper out' i r b eq

omit proper bound


def Touch (e : E) : Prop := ∃ i, H.Col i ∈ g e

abbrev Outside := {e : E // e ∉ Set.range H.pick ∧ ¬ H.Touch e}
abbrev Arm := {e : E // e ∉ Set.range H.pick ∧ H.Touch e}
abbrev Split := (H.Outside ⊕ H.Arm) ⊕ Cell k

def outer (d : H.Outside) := g d.val
def slot (a : H.Arm) : Fin k := Classical.choose a.property.2
theorem touch_slot (a : H.Arm) : H.Col (H.slot a) ∈ g a.val :=
  Classical.choose_spec a.property.2

def other (a : H.Arm) : V := Sym2.Mem.other (H.touch_slot a)

def splitEdge : H.Split → E
  | .inl (.inl d) => d.val
  | .inl (.inr a) => a.val
  | .inr t => H.pick t

theorem split_injective : Function.Injective H.splitEdge := by
  rintro ((d|a)|t) ((d'|a')|t') eq
  · exact congrArg (fun d : H.Outside => (Sum.inl (Sum.inl d) : H.Split))
      (Subtype.ext eq)
  · change d.val = a'.val at eq
    exact (d.property.2 (eq.symm ▸ a'.property.2)).elim
  · exact (d.property.1 ⟨t',eq.symm⟩).elim
  · change a.val = d'.val at eq
    exact (d'.property.2 (eq ▸ a.property.2)).elim
  · exact congrArg (fun a : H.Arm => (Sum.inl (Sum.inr a) : H.Split))
      (Subtype.ext eq)
  · exact (a.property.1 ⟨t',eq.symm⟩).elim
  · exact (d'.property.1 ⟨t,eq⟩).elim
  · exact (a'.property.1 ⟨t,eq⟩).elim
  · exact congrArg Sum.inr (H.injective eq)

theorem split_surjective : Function.Surjective H.splitEdge := by
  intro e
  by_cases inside : e ∈ Set.range H.pick
  · obtain ⟨t,rfl⟩ := inside
    exact ⟨.inr t,rfl⟩
  by_cases h : H.Touch e
  · exact ⟨.inl (.inr ⟨e,inside,h⟩),rfl⟩
  exact ⟨.inl (.inl ⟨e,inside,h⟩),rfl⟩

def relabel : H.Split ≃ E :=
  Equiv.ofBijective H.splitEdge ⟨H.split_injective,H.split_surjective⟩

def tag : V → V ⊕ Node k := Function.extend H.vert Sum.inr Sum.inl

theorem tag_inside (u) : H.tag (H.vert u) = Sum.inr u :=
  H.inj.extend_apply Sum.inr Sum.inl u

theorem tag_outside (v) (out : v ∉ Set.range H.vert) : H.tag v = Sum.inl v :=
  Function.extend_apply' _ _ _ out

theorem tag_injective : Function.Injective H.tag := by
  have inv : Function.LeftInverse (Sum.elim id H.vert) H.tag := by
    intro v
    by_cases hit : v ∈ Set.range H.vert
    · obtain ⟨u,rfl⟩ := hit
      rw [H.tag_inside]
      rfl
    rw [H.tag_outside v hit]
    rfl
  exact inv.injective

def joined : H.Split → Sym2 (V ⊕ Node k) :=
  join H.outer H.other edge (attach H.slot)

include proper bound

theorem slots_injective : Function.Injective H.slot := by
  intro a b eq
  apply Subtype.ext
  apply H.only_edge proper bound a.property.1 b.property.1 (H.slot a) (H.touch_slot a)
  rw [eq]
  exact H.touch_slot b

theorem outer_off (d : H.Outside) (v) (hit : v ∈ H.outer d) : v ∉ Set.range H.vert := by
  rintro ⟨b|i,rfl⟩
  · exact H.no_row proper bound d.property.1 b hit
  · exact d.property.2 ⟨i,hit⟩

theorem other_off (nl : ∀ e, ¬(g e).IsDiag) (a : H.Arm) :
    H.other a ∉ Set.range H.vert := by
  have mem : H.other a ∈ g a.val := Sym2.other_mem (H.touch_slot a)
  rintro ⟨b|i,eq⟩
  · rw [← eq] at mem
    exact H.no_row proper bound a.property.1 b mem
  rw [← eq] at mem
  have same := H.same_column proper bound a.property.1 i (H.slot a) mem (H.touch_slot a)
  subst i
  exact Sym2.other_ne (nl _) (H.touch_slot a) eq.symm

theorem corresponding (nl : ∀ e, ¬(g e).IsDiag) (j : H.Split) :
    H.joined j = (g (H.relabel j)).map H.tag := by
  rcases j with (d|a)|t
  · change (H.outer d).map Sum.inl = (H.outer d).map H.tag
    exact Sym2.map_congr fun v hv => (H.tag_outside v (H.outer_off proper bound d v hv)).symm
  · change s(Sum.inl (H.other a), Sum.inr (.inr (H.slot a))) = (g a.val).map H.tag
    have eq : g a.val = s(H.Col (H.slot a),H.other a) := (Sym2.other_spec (H.touch_slot a)).symm
    rw [eq,Sym2.map_mk,H.tag_outside (H.other a) (H.other_off proper bound nl a)]
    unfold Col
    rw [H.tag_inside]
    exact Sym2.eq_swap
  · change (edge t).map Sum.inr = (g (H.pick t)).map H.tag
    rw [H.ends,Sym2.map_mk,H.tag_inside,H.tag_inside]
    rfl
omit proper bound


include proper bound

theorem adjacent (nl : ∀ e, ¬(g e).IsDiag) (i j : H.Split) :
    Adj H.joined i j ↔ Adj g (H.relabel i) (H.relabel j) := by
  unfold Adj
  rw [H.corresponding proper bound nl,H.corresponding proper bound nl]
  constructor
  · rintro ⟨ne,v,h,k⟩
    obtain ⟨x,mx,eqx⟩ := Sym2.mem_map.mp h
    obtain ⟨y,my,eqy⟩ := Sym2.mem_map.mp k
    have eq := H.tag_injective (eqx.trans eqy.symm)
    subst y
    exact ⟨H.relabel.injective.ne ne,x,mx,my⟩
  rintro ⟨ne,v,h,k⟩
  exact ⟨fun eq => ne (congrArg H.relabel eq),H.tag v,Sym2.mem_map.mpr ⟨v,h,rfl⟩,
    Sym2.mem_map.mpr ⟨v,k,rfl⟩⟩

theorem ordinary (nl : ∀ e, ¬(g e).IsDiag) :
    LECC.General.Proper H.joined (s ∘ H.relabel) :=
  fun i j h => proper _ _ ((H.adjacent proper bound nl i j).mp h)

theorem back (nl : ∀ e, ¬(g e).IsDiag) (L : E → Box)
    (sol : ∃ w, LECC.General.Proper H.joined w ∧
      ∀ j, w j ∈ Sum.elim (Sum.elim (fun d : H.Outside => L d.val)
        (fun a : H.Arm => L a.val)) (L ∘ H.pick) j) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ L e := by
  obtain ⟨w,hw,m⟩ := sol
  have lists (j : H.Split) : w j ∈ L (H.relabel j) := by
    rcases j with (d|a)|t
    · exact m (.inl (.inl d))
    · exact m (.inl (.inr a))
    · exact m (.inr t)
  refine ⟨w ∘ H.relabel.symm,?_,?_⟩
  · intro a b meet
    apply hw
    apply (H.adjacent proper bound nl _ _).mpr
    simpa only [Equiv.apply_symm_apply] using meet
  · intro e
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using lists (H.relabel.symm e)

omit proper bound

variable [Fintype E]

theorem cardinal : Fintype.card H.Split = Fintype.card E := Fintype.card_congr H.relabel

theorem remove_count : Fintype.card E =
    Fintype.card (H.Outside ⊕ H.Arm) + (k-1)*k :=
  H.cardinal.symm.trans (removed k H.Outside H.Arm)

/-- The six-cell criterion now applies to an ordinary subgraph in a given
edge-indexed multigraph. No partition of the other edges is supplied. -/
theorem embedded_six (H : Copy 3 g) {s : E → ℕ}
    (ord : LECC.General.Proper g s) (bd : ∀ e, s e < 3)
    (nl : ∀ e, ¬(g e).IsDiag)
    (smaller : Smaller 3 (Fintype.card E)) (L : E → Box)
    (sz : ∀ e, 3 ≤ (L e).card) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ L e := by
  have sm : Smaller 3 (Fintype.card H.Split) := by rw [H.cardinal]; exact smaller
  apply H.back ord bd nl L
  exact strict_six H.outer (fun d => nl d.val) H.other H.slot
    (H.slots_injective ord bd) sm (s ∘ H.relabel) (H.ordinary ord bd nl)
    (fun j => bd (H.relabel j)) (fun d => L d.val) (fun a => L a.val)
    (L ∘ H.pick) (fun d => sz d.val) (fun a => sz a.val) (fun t => sz (H.pick t))

include proper bound

/-- The same extraction works for any k and arbitrary overlapping row palettes. -/
theorem embedded_rectangle (hk : 2 ≤ k) (nl : ∀ e, ¬(g e).IsDiag)
    (smaller : Smaller k (Fintype.card E)) (L : E → Box)
    (sz : ∀ e, k ≤ (L e).card)
    {h : ℕ} (U : Fin (k-1) → Box) (C : Fin k → Box)
    (sizeU : ∀ b, (U b).card = h) (sizeC : ∀ i, (C i).card + h = k)
    (apart : ∀ b i, Disjoint (U b) (C i))
    (inc : ∀ t, U t.1 ∪ C t.2 ⊆ L (H.pick t)) :
    ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ L e := by
  have sm : Smaller k (Fintype.card H.Split) := by rw [H.cardinal]; exact smaller
  apply H.back proper bound nl L
  exact strict_reduction hk H.outer (fun d => nl d.val) H.other H.slot
    (H.slots_injective proper bound) sm (s ∘ H.relabel) (H.ordinary proper bound nl)
    (fun j => bound (H.relabel j)) (fun d => L d.val) (fun a => L a.val)
    (L ∘ H.pick) (fun d => sz d.val) (fun a => sz a.val) U C sizeU sizeC apart inc

omit proper bound



def Neighbor (g : E → Sym2 V) (v u : V) : Prop :=
  ∃ e, g e = s(v,u)

def SparseCommon (g : E → Sym2 V) : Prop :=
  ∀ v w : V, v ≠ w → ∀ N : Finset V,
    (∀ x ∈ N, Neighbor g v x ∧ Neighbor g w x) → N.card ≤ 2

omit [Fintype E] in
theorem of_common (nl : ∀ e, ¬(g e).IsDiag) (v w : V) (ne : v ≠ w)
    (x : Pos → V) (inj : Function.Injective x)
    (both : ∀ i, Neighbor g v (x i) ∧ Neighbor g w (x i)) : Nonempty (Copy 3 g) := by
  choose a ha using fun i => (both i).1
  choose b hb using fun i => (both i).2
  have side (i) : v ≠ x i ∧ w ≠ x i := by
    have l := nl (a i)
    have r := nl (b i)
    rw [ha] at l
    rw [hb] at r
    exact ⟨l,r⟩
  let row : Lines → V := fun r => if r = 0 then v else w
  let nodes : Node 3 → V := Sum.elim row x
  let edges : Grid → E := fun t => if t.1 = 0 then a t.2 else b t.2
  refine ⟨nodes,?_,edges,?_⟩
  · rintro (r|i) (s|j) eq
    · fin_cases r <;> fin_cases s
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    · fin_cases r
      · exact ((side j).1 eq).elim
      · exact ((side j).2 eq).elim
    · fin_cases s
      · exact ((side i).1 eq.symm).elim
      · exact ((side i).2 eq.symm).elim
    · exact congrArg Sum.inr (inj eq)
  rintro ⟨r,i⟩
  fin_cases r
  · exact ha i
  · exact hb i

theorem sparse_of_failure (nl : ∀ e, ¬(g e).IsDiag) {u : E → ℕ}
    (ord : LECC.General.Proper g u) (bd : ∀ e, u e < 3)
    (smaller : Smaller 3 (Fintype.card E)) (L : E → Box)
    (sz : ∀ e, 3 ≤ (L e).card)
    (bad : ¬∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ L e) :
    SparseCommon g := by
  intro v w ne N both
  by_contra! lt
  obtain ⟨S,sub,ss⟩ := exists_subset_card_eq lt
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ss
  let x := tri a b c
  have inj : Function.Injective x := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [x,tri] at eq ⊢ <;> grind
  have inside (i) : x i ∈ N := by
    apply sub
    fin_cases i <;> simp [x,tri]
  obtain ⟨copy⟩ := of_common nl v w ne x inj (fun i => both _ (inside i))
  exact bad (copy.embedded_six ord bd nl smaller L sz)

def ThreeLists (extra : ∀ (V E : Type), (E → Sym2 V) → Prop) : Prop :=
  ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬(g e).IsDiag) →
    extra V E g → ∀ s, LECC.General.Proper g s → (∀ e, s e < 3) →
    ∀ L : E → Box, (∀ e, 3 ≤ (L e).card) →
      ∃ c, LECC.General.Proper g c ∧ ∀ e, c e ∈ L e

/-- The entire three-list statement reduces to pairs having at most two
distinct common neighbors. This is an implication, not the residual proof. -/
theorem restrict_three :
    ThreeLists (fun _ _ _ => True) ↔ ThreeLists (fun _ _ g => SparseCommon g) := by
  constructor
  · intro all V E h g nl _ s ord bd L sz
    exact all V E g nl trivial s ord bd L sz
  intro reduced
  have ind (n : ℕ) : Smaller 3 n := by
    induction n with
    | zero =>
      intro V E h lt
      exact (Nat.not_lt_zero _ lt).elim
    | succ n ih =>
      intro V E h lt g nl s ord bd L sz
      have sm : Smaller 3 (Fintype.card E) :=
        fun V' E' _ fewer => ih V' E' (by omega)
      by_contra bad
      have p := sparse_of_failure nl ord bd sm L sz bad
      exact bad (reduced V E g nl p s ord bd L sz)
  intro V E h g nl _ s ord bd L sz
  exact ind (Fintype.card E + 1) V E (by omega) g nl s ord bd L sz

#print axioms injective
#print axioms unique_missing
#print axioms no_row
#print axioms same_column
#print axioms only_edge
#print axioms slots_injective
#print axioms corresponding
#print axioms adjacent
#print axioms remove_count
#print axioms embedded_six
#print axioms embedded_rectangle
#print axioms of_common
#print axioms sparse_of_failure
#print axioms restrict_three

end Copy
end U3DiffSDR.Embed
end
