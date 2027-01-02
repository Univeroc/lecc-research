import LECC_SW_STAR_K
import LECC_SW_ROOT_LEAN

/-! From the smaller connected short-star hypothesis to an actual solution.
The ordinary witness and the support connectivity test concern the rewired graph.
-/

open Finset LECC.General LECC.Ports LECC.SWRoot
open scoped Classical
namespace LECC.SWStarK
noncomputable section
variable {V E R I : Type} [Fintype R] [Fintype I]
  {k : ℕ} {A : Finset ℕ}

/-- Natural colours are restricted to the union of the used colours and A. -/
theorem liftNat (w : R × I → ℕ) (h : R × I → I) (r₀ : R) (u : I)
    (ok : ∀ e e', h e = h e' → w e = w e' → e = e')
    (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (escape : ∃ e, h e = u ∧ w e ∉ A) :
    ∃ f : I → R → ℕ, ∃ b : I → ℕ,
      (∀ i, Function.Injective (f i) ∧ f i r₀ = w (r₀,i)) ∧
      (∀ r c, (univ.filter (fun i => w (r,i) = c)).card =
        (univ.filter (fun i => f i r = c)).card) ∧
      Function.Injective b ∧ (∀ i, b i ∈ A ∧ ∀ r, f i r ≠ b i) := by
  let U := A ∪ univ.image w
  let W (e : R × I) : ↥U := ⟨w e,mem_union_right _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩)⟩
  let T := univ.filter (fun c : ↥U => c.val ∈ A)
  have eq : T.image Subtype.val = A := by
    ext a
    constructor
    · intro ha'
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ha'
      exact (mem_filter.mp hc).2
    · exact fun h' => mem_image.mpr ⟨⟨a,mem_union_left _ h'⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩
  have ht : T.card = k-1 := by
    rw [← card_image_of_injective T Subtype.val_injective,eq,ha]
  obtain ⟨e,he,out⟩ := escape
  obtain ⟨f,b,good,cnt,inj,mem⟩ := lifted W h r₀ u
    (fun _ _ a c => ok _ _ a (congrArg Subtype.val c)) T ht sz
    ⟨e,he,fun hc => out (mem_filter.mp hc).2⟩
  refine ⟨fun i r => (f i r).val,fun i => (b i).val,
    fun i => ⟨Subtype.val_injective.comp (good i).1,congrArg Subtype.val (good i).2⟩,
    ?_,Subtype.val_injective.comp inj,fun i => ⟨(mem_filter.mp (mem i).1).2,fun r h' =>
      (mem i).2 r (Subtype.ext h')⟩⟩
  intro r c
  by_cases hc : c ∈ U
  · simpa only [Subtype.ext_iff,W] using cnt r ⟨c,hc⟩
  have left (i : I) : w (r,i) ≠ c := fun h' => hc (h' ▸ (W (r,i)).property)
  have right (i : I) : (f i r).val ≠ c := fun h' => hc (h' ▸ (f i r).property)
  simp [left,right]

def wired (g : E → Sym2 V) (o : R × I → V) (h : R × I → I) :
    E ⊕ (R × I) → Sym2 (V ⊕ I)
  | .inl e => (g e).map Sum.inl
  | .inr e => s(Sum.inl (o e),Sum.inr (h e))

def spoke (i : I) : Sym2 (Option I) := s(none,some i)

def original (g : E → Sym2 V) (o : R × I → V) :=
  join g o spoke (fun t => some t.2)

variable {g : E → Sym2 V} {o : R × I → V} {h : R × I → I}
  {P : E ⊕ (R × I) → Finset ℕ} {c : E ⊕ (R × I) → ℕ}

/-- Reconstruct on the original edge types, with arbitrary outside graph. -/
theorem decode (r₀ : R) (u : I)
    (swap : ∀ r, r ≠ r₀ → ∀ i j, o (r,i) = o (r,j) ∧ P (.inr (r,i)) = P (.inr (r,j)))
    (pr : Proper (wired g o h) c) (fit : ∀ e, c e ∈ P e)
    (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (escape : ∃ e, h e = u ∧ c (.inr e) ∉ A) :
    ∃ a, Proper (original g o) a ∧ ∀ e, a e ∈ Sum.elim P (fun _ => A) e := by
  let w (t : R × I) := c (.inr t)
  have same (v : V) (e : E ⊕ (R × I)) :
      Sum.inl v ∈ wired g o h e ↔ atOuter g o v e := by
    cases e <;> simp [wired,atOuter,Sym2.mem_map]
  have sf : Safe g o c := fun v i j vi vj ne =>
    pr i j ⟨ne,.inl v,(same v i).mpr vi,(same v j).mpr vj⟩
  have clean (t s : R × I) (eq : h t = h s) (col : w t = w s) : t = s := by
    by_contra ne
    exact pr (.inr t) (.inr s) ⟨fun a => ne (Sum.inr.inj a),.inr (h t),
      by simp [wired],by simp [wired,eq]⟩ col
  obtain ⟨f,b,good,cnt,inj,mem⟩ := liftNat w h r₀ u clean ha sz escape
  have each (r : R) : ∃ π : I → I, Function.Injective π ∧
      ∀ i, f i r = w (r,π i) ∧ o (r,π i) = o (r,i) ∧ P (.inr (r,π i)) = P (.inr (r,i)) := by
    by_cases hh : r = r₀
    · subst r
      exact ⟨id,Function.injective_id,fun i => ⟨(good i).2,rfl,rfl⟩⟩
    have iv : Function.Injective (fun i => w (r,i)) := by
      intro i j he
      by_contra ne
      exact sf (o (r,i)) (.inr (r,i)) (.inr (r,j)) rfl (swap r hh i j).1
        (fun h' => ne (Prod.mk.inj (Sum.inr.inj h')).2) he
    obtain ⟨iff',eq⟩ := retain _ (fun i => f i r) iv (cnt r)
    have hit (i : I) : ∃ j, w (r,j) = f i r := by
      have hm : f i r ∈ univ.image (fun j => w (r,j)) := by
        rw [← eq]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,hj⟩ := mem_image.mp hm
      exact ⟨j,hj⟩
    choose π hp using hit
    refine ⟨π,?_,fun i => ⟨(hp i).symm,swap r hh (π i) i⟩⟩
    intro i j h'
    apply iff'
    exact (hp i).symm.trans ((congrArg (fun z => w (r,z)) h').trans (hp j))
  choose π ip tr using each
  let q : E ⊕ (R × I) → E ⊕ (R × I) := Sum.map id (fun t => (t.1,π t.1 t.2))
  have iq : Function.Injective q := by
    rintro (e|⟨r,i⟩) (a|⟨s,j⟩) he <;> simp [q] at he ⊢
    · exact he
    · obtain ⟨rfl,eq⟩ := he
      exact ⟨rfl,ip _ eq⟩
  have keep (v : V) (e) (hv : atOuter g o v e) : atOuter g o v (q e) := by
    rcases e with e|⟨r,i⟩
    · exact hv
    exact Eq.trans hv (tr r i).2.1.symm
  have safe : Safe g o (c ∘ q) :=
    fun v i j hi hj ne => sf v _ _ (keep v i hi) (keep v j hj) (fun a => ne (iq a))
  have ok : Fits spoke (fun t : R × I => some t.2) (fun t => (c ∘ q) (.inr t)) b := by
    refine ⟨fun i j a he => a.1 (inj he),?_,?_⟩
    · rintro ⟨r,i⟩ ⟨s,j⟩ ne eq he
      change some i = some j at eq
      obtain rfl := Option.some.inj eq
      exact ne (Prod.ext ((good i).1 ((tr r i).1.trans (he.trans (tr s i).1.symm))) rfl)
    · rintro ⟨r,i⟩ j hj he
      simp [spoke] at hj
      subst j
      exact (mem i).2 r ((tr r i).1.trans he)
  refine ⟨_,properJoin safe ok,?_⟩
  rintro ((e|⟨r,i⟩)|i)
  · exact fit (.inl e)
  · change c (.inr (r,π r i)) ∈ P (.inr (r,i))
    rw [← (tr r i).2.2]
    exact fit (.inr (r,π r i))
  · exact (mem i).1
#print axioms liftNat
#print axioms decode



/-- Prescribe an edge colour at one end by using Below on a proper
restriction. The far-end test is on input lists, including parallel edges. -/
theorem pinned {U F : Type} [Fintype F] {a : F → Sym2 U} {s : F → ℕ}
    {L : F → Finset ℕ} (sm : Below k (Fintype.card F))
    (nl : ∀ e, ¬(a e).IsDiag) (pr : Proper a s) (bd : ∀ e, s e < k)
    (ln : Linked a) (large : ∀ e, k ≤ (L e).card)
    (t : F) (v : U) (tv : v ∈ a t) (x : ℕ) (xt : x ∈ L t)
    (shield : ∀ i, Adj a t i → x ∈ L i → v ∈ a i) :
    ∃ c, Proper a c ∧ (∀ e, c e ∈ L e) ∧ c t = x := by
  let M (e : F) := if v ∈ a e then (L e).erase x else L e
  let T := univ.erase t
  have sh (i) (_ : i ∈ T) (hv : v ∈ a i) : k-1 ≤ (M i).card := by
    simp only [M,hv,↓reduceIte]
    by_cases hi : x ∈ L i
    · rw [card_erase_of_mem hi]
      exact Nat.sub_le_sub_right (large i) 1
    rw [erase_eq_of_notMem hi]
    exact (Nat.sub_le k 1).trans (large i)
  obtain ⟨b,hb,pb⟩ := sm.restrict (T := T) (M := M) (p := v) nl pr bd ln
    ((card_erase_lt_of_mem (mem_univ t)).trans_eq card_univ)
    ⟨s t,bd t,fun i hi vi => pr i t ⟨(mem_erase.mp hi).1,v,vi,tv⟩⟩
    sh (fun i _ hv => by simpa [M,hv] using large i)
  have on (i : F) (ne : i ≠ t) : i ∈ T := mem_erase.mpr ⟨ne,mem_univ i⟩
  have old (i : F) (ne : i ≠ t) : b i ∈ L i := by
    have z := hb i (on i ne)
    by_cases hv : v ∈ a i
    · exact (mem_erase.mp (show b i ∈ (L i).erase x by simpa [M,hv] using z)).2
    simpa [M,hv] using z
  have free (i : F) (adj : Adj a t i) : b i ≠ x := by
    intro eq
    have ne := Ne.symm adj.1
    have vi := shield i adj (eq ▸ old i ne)
    have m := hb i (on i ne)
    simp [M,vi,eq] at m
  refine ⟨fun i => if i = t then x else b i,?_,?_,by simp⟩
  · intro i j hij
    by_cases it : i = t
    · subst i
      simpa [Ne.symm hij.1] using Ne.symm (free j hij)
    by_cases jt : j = t
    · subst j
      simpa [it] using free i (LECC.Hole.flip hij)
    simpa [it,jt] using pb i (on i it) j (on j jt) hij
  intro i
  dsimp only
  split
  · next hi => exact hi.symm ▸ xt
  · next hi => exact old _ hi

variable [Fintype E]

/-- The enlarged real edge type consists of the outside graph, the
array of nonroot edges, and exactly one root edge per original centre.
Only the first two groups survive in the connected rewiring, and one
more edge is absent in the invocation of the short-star hypothesis. -/
theorem strict (r₀ : R) (u : I)
    (sm : Below k (Fintype.card ((E ⊕ (R × I)) ⊕ I)))
    (nl : ∀ e, ¬(g e).IsDiag) (s : E ⊕ (R × I) → ℕ)
    (pr : Proper (wired g o h) s) (bd : ∀ e, s e < k)
    (ln : Linked (wired g o h)) (large : ∀ e, k ≤ (P e).card)
    (swap : ∀ r, r ≠ r₀ → ∀ i j, o (r,i) = o (r,j) ∧ P (.inr (r,i)) = P (.inr (r,j)))
    (ha : A.card = k-1)
    (sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k)
    (t : R × I) (ht : h t = u) (x : ℕ) (xt : x ∈ P (.inr t)) (out : x ∉ A)
    (shield : ∀ i, h i = u → x ∈ P (.inr i) → o i = o t) :
    ∃ a, Proper (original g o) a ∧ ∀ e, a e ∈ Sum.elim P (fun _ => A) e := by
  have low : Below k (Fintype.card (E ⊕ (R × I))) := by
    intro W D inst lt
    exact sm W D (lt.trans_le (by rw [Fintype.card_sum (α := E ⊕ (R × I))]
                                  exact Nat.le_add_right _ _))
  have loop (e) : ¬ (wired g o h e).IsDiag := by
    cases e with
    | inl i => exact fun diag => nl i ((Sym2.isDiag_map Sum.inl_injective).mp diag)
    | inr i => simp [wired]
  have protect (i) (adj : Adj (wired g o h) (.inr t) i) (xi : x ∈ P i) :
      Sum.inl (o t) ∈ wired g o h i := by
    obtain ⟨_,v,hv,vi⟩ := adj
    simp only [wired,Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact vi
    cases i with
    | inl e => simp [wired,Sym2.mem_map] at vi
    | inr i =>
      simp [wired] at vi
      have eq := shield i (vi.symm.trans ht) xi
      simp [wired,eq]
  obtain ⟨c,ok,mem,eq⟩ := pinned low loop pr bd ln large (.inr t)
    (Sum.inl (o t)) (by simp [wired]) x xt protect
  exact decode r₀ u swap ok mem ha sz ⟨t,ht,eq.symm ▸ out⟩

#print axioms pinned
#print axioms strict
end
end LECC.SWStarK


open LECC.General LECC.Ports LECC.SWRoot
open scoped Classical
namespace LECC.SWStarK
noncomputable section
variable {V E R I : Type} [Fintype E] [Fintype I] [Fintype R]
  {k : ℕ} {A : Finset ℕ} {P : E ⊕ (R × I) → Finset ℕ}
  {g : E → Sym2 V} {o : R × I → V} {h : R × I → I}

/-- When exactly one position is sent to u, the list test disappears. -/
theorem one (r₀ : R) (u : I)
    (sm : Below k (Fintype.card ((E ⊕ (R × I)) ⊕ I)))
    (nl : ∀ e, ¬(g e).IsDiag) (s : E ⊕ (R × I) → ℕ)
    (pr : Proper (wired g o h) s) (bd : ∀ e, s e < k)
    (ln : Linked (wired g o h)) (large : ∀ e, k ≤ (P e).card)
    (swap : ∀ r, r ≠ r₀ → ∀ i j, o (r,i) = o (r,j) ∧ P (.inr (r,i)) = P (.inr (r,j)))
    (ha : A.card = k-1) (deg : Fintype.card I + 1 = k)
    (t : R × I) (uniq : ∀ e, h e = u ↔ e = t) :
    ∃ a, Proper (original g o) a ∧ ∀ e, a e ∈ Sum.elim P (fun _ => A) e := by
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (P (.inr t)).card from lt_of_lt_of_le (by omega) (large _))
  have sz : Fintype.card I + (univ.filter (fun e => h e = u)).card ≤ k := by
    have eq : univ.filter (fun e => h e = u) = {t} := by ext e; simp [uniq]
    rw [eq,card_singleton,deg]
  exact strict r₀ u sm nl s pr bd ln large swap ha sz t ((uniq t).mpr rfl)
    x hx out (fun e he _ => congrArg o ((uniq e).mp he))

#print axioms one
end
end LECC.SWStarK


