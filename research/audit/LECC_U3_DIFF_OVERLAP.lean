import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
A finite bipartite multigraph with distinct labels at each endpoint.
Color 0 means an unfilled edge or an absent veto.  All actual colors are positive.
Colors 1,...,q-1 denote the selected names; every other color is numbered at least q.
See LECC_U3_DIFF_OVERLAP.md, Theorem 2, including the varying-list version.
-/

namespace U3DiffOverlap

open Finset

variable {E B I : Type*}

/-- Original labels and the two endpoints. Edges have identities, even in parallel. -/
structure Grid (E B I : Type*) where
  edges : Finset E
  row : E → B
  col : E → I
  num : E → ℕ
  q : ℕ
  pos : ∀ e ∈ edges, 1 ≤ num e
  top : ∀ e ∈ edges, num e ≤ q
  unique : ∀ a ∈ edges, ∀ b ∈ edges, (row a = row b ∨ col a = col b) →
    num a = num b → a = b

namespace Grid

variable (G : Grid E B I)

def Meets (a b : E) : Prop := G.row a = G.row b ∨ G.col a = G.col b

def Better (a b : E) : Prop :=
  (G.row a = G.row b ∧ G.num a < G.num b) ∨
  (G.col a = G.col b ∧ G.num b < G.num a)

def First (S : Finset E) (e : E) : Prop :=
  ∀ f ∈ S, G.col f = G.col e → G.num f ≤ G.num e

structure Stable (S M : Finset E) : Prop where
  sub : M ⊆ S
  matching : ∀ a ∈ M, ∀ b ∈ M, G.Meets a b → a = b
  covers : ∀ e ∈ S, e ∉ M → ∃ f ∈ M, G.Better f e

/-- Every column has a favorite among its edges, when it has any. -/
theorem favorite {S : Finset E} {e : E} (he : e ∈ S) :
    ∃ f ∈ S, G.First S f ∧ G.col f = G.col e ∧ G.num e ≤ G.num f := by
  classical
  let T := S.filter (fun f => G.col f = G.col e)
  have heT : e ∈ T := mem_filter.mpr ⟨he, rfl⟩
  obtain ⟨f, hf, best⟩ := exists_max_image T G.num ⟨e, heT⟩
  obtain ⟨hfs, hfc⟩ := mem_filter.mp hf
  refine ⟨f, hfs, ?_, hfc, best e heT⟩
  exact fun w hw h => best w (mem_filter.mpr ⟨hw, h.trans hfc⟩)

/-- If two column favorites meet in one row, delete the one the row likes less.
The surviving favorite still protects the deleted edge, directly or via its row. -/
theorem stable (S : Finset E) (ss : S ⊆ G.edges) :
    ∃ M, G.Stable S M := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases bad : ∃ e ∈ S, ∃ f ∈ S, G.First S f ∧
        G.row f = G.row e ∧ G.num f < G.num e ∧ G.First S e
    · obtain ⟨e, he, f, hf, first, same, lt, _⟩ := bad
      obtain ⟨M, hM⟩ := ih (S.erase e) (erase_ssubset he)
        (Subset.trans (erase_subset e S) ss)
      have fne : f ≠ e := fun h => lt.ne (congrArg G.num h)
      refine ⟨M, ⟨Subset.trans hM.sub (erase_subset e S), hM.matching, ?_⟩⟩
      intro w hw hn
      by_cases eq : w = e
      · subst w
        by_cases hfm : f ∈ M
        · exact ⟨f, hfm, Or.inl ⟨same, lt⟩⟩
        obtain ⟨u, hu, huf⟩ := hM.covers f (mem_erase.mpr ⟨fne, hf⟩) hfm
        rcases huf with h|h
        · exact ⟨u, hu, Or.inl ⟨h.1.trans same, h.2.trans lt⟩⟩
        · exact (not_lt_of_ge (first u (mem_erase.mp (hM.sub hu)).2 h.1) h.2).elim
      · exact hM.covers w (mem_erase.mpr ⟨eq, hw⟩) hn
    · let M := S.filter (G.First S)
      refine ⟨M, ⟨filter_subset _ _, ?_, ?_⟩⟩
      · intro a ha b hb hab
        obtain ⟨haS, fa⟩ := mem_filter.mp ha
        obtain ⟨hbS, fb⟩ := mem_filter.mp hb
        refine G.unique a (ss haS) b (ss hbS) hab ?_
        rcases hab with row|col
        · rcases lt_trichotomy (G.num a) (G.num b) with h|h|h
          · exact (bad ⟨b, hbS, a, haS, fa, row, h, fb⟩).elim
          · exact h
          · exact (bad ⟨a, haS, b, hbS, fb, row.symm, h, fa⟩).elim
        · exact le_antisymm (fb a haS col) (fa b hbS col.symm)
      · intro e he hn
        obtain ⟨f, hf, first, col, le⟩ := G.favorite he
        have hfm : f ∈ M := mem_filter.mpr ⟨hf, first⟩
        have ne : G.num e ≠ G.num f := fun eq =>
          hn ((G.unique e (ss he) f (ss hf) (Or.inr col.symm) eq).symm ▸ hfm)
        exact ⟨f, hfm, Or.inr ⟨col, lt_of_le_of_ne le ne⟩⟩

/-- At most one veto per column.  Its label is the color number capped at q.
If a larger label in a row can use color c, a c-edge there must be able to as well. -/
structure Rules (L : E → Finset ℕ) (veto : I → ℕ) : Prop where
  size : ∀ e ∈ G.edges, (L e).card = G.q
  positive : ∀ e ∈ G.edges, ∀ c ∈ L e, 1 ≤ c
  missed : ∀ e ∈ G.edges, G.num e ≠ min (veto (G.col e)) G.q
  along : ∀ e ∈ G.edges, ∀ c ∈ L e, c < G.num e →
    ∀ f ∈ G.edges, G.row f = G.row e → G.num f = c → c ∈ L f

variable {G} {L : E → Finset ℕ} {veto : I → ℕ}

/-- A slot j is on the row side for j < num(e), on the column side for j > num(e). -/
def Occupies (G : Grid E B I) (e : E) (j : ℕ) (w : E) : Prop :=
  w ∈ G.edges ∧ G.Better w e ∧ G.num w = j

theorem same_slot {e w u : E} {j : ℕ} (hw : G.Occupies e j w)
    (hu : G.Occupies e j u) : w = u := by
  refine G.unique w hw.1 u hu.1 ?_ (hw.2.2.trans hu.2.2.symm)
  obtain ⟨_, bw, nw⟩ := hw
  obtain ⟨_, bu, nu⟩ := hu
  rcases bw with ⟨rw, lt⟩|⟨cw, gt⟩ <;> rcases bu with ⟨ru, lt'⟩|⟨cu, gt'⟩
  · exact Or.inl (rw.trans ru.symm)
  · omega
  · omega
  · exact Or.inr (cw.trans cu.symm)

/-- A removed color either pays for an original gap or a better edge painted that color. -/
def Charge (G : Grid E B I) (veto : I → ℕ) (f : E → ℕ) (e : E) (c j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ G.q ∧ j ≠ G.num e ∧
  ((j = min c G.q ∧ (c < G.q ∨ veto (G.col e) = c) ∧
    ¬ ∃ w, G.Occupies e j w) ∨
    (∃ w, G.Occupies e j w ∧ f w = c))

variable {f : E → ℕ} {e : E} {c j d : ℕ}

theorem charge_unique (hc : G.Charge veto f e c j) (hd : G.Charge veto f e d j) :
    c = d := by
  rcases hc.2.2.2 with ⟨jc, sc, nc⟩|⟨w, hw, fw⟩ <;>
    rcases hd.2.2.2 with ⟨jd, sd, nd⟩|⟨u, hu, fu⟩
  · rcases sc with h|h <;> rcases sd with h'|h' <;> omega
  · exact (nc ⟨u, hu⟩).elim
  · exact (nd ⟨w, hw⟩).elim
  · exact fw.symm.trans ((congrArg f (same_slot hw hu)).trans fu)

theorem charge_keep {g : E → ℕ} (h : G.Charge veto f e c j) (hc : 1 ≤ c)
    (keep : ∀ w, f w ≠ 0 → g w = f w) : G.Charge veto g e c j := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2 with gap|⟨w, hw, fw⟩
  · exact Or.inl gap
  · exact Or.inr ⟨w, hw, (keep w (by omega)).trans fw⟩

theorem charge_painted {w : E} (hw : w ∈ G.edges)
    (better : G.Better w e) (col : f w = c) : ∃ t, G.Charge veto f e c t := by
  refine ⟨G.num w, G.pos w hw, G.top w hw, ?_, Or.inr ⟨w, ⟨hw, better, rfl⟩, col⟩⟩
  rcases better with h|h
  · exact h.2.ne
  · exact h.2.ne'

theorem not_all_charged (R : G.Rules L veto) (he : e ∈ G.edges)
    (all : ∀ c ∈ L e, ∃ t, G.Charge veto f e c t) : False := by
  classical
  let pick := fun c => if hc : c ∈ L e then (all c hc).choose else 0
  have chosen (c) (hc : c ∈ L e) : G.Charge veto f e c (pick c) := by
    simp only [pick, dite_eq_left hc]
    exact (all c hc).choose_spec
  let pool := Icc 1 G.q
  have here : G.num e ∈ pool := mem_Icc.mpr ⟨G.pos e he, G.top e he⟩
  have hle : (L e).card ≤ (pool.erase (G.num e)).card := by
    apply card_le_card_of_injOn pick
    · intro x hx
      have hh := chosen x hx
      exact mem_erase.mpr ⟨hh.2.2.1, mem_Icc.mpr ⟨hh.1, hh.2.1⟩⟩
    · intro a ha b hb eq
      apply charge_unique (chosen a ha)
      rw [eq]
      exact chosen b hb
  rw [R.size e he, card_erase_of_mem here, show pool.card = G.q by
    simp [pool, Nat.card_Icc]] at hle
  have p := G.pos e he
  have b := G.top e he
  omega

/-- Invariants after processing every actual color at most n. -/
structure Stage (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (n : ℕ) (f : E → ℕ) : Prop where
  legal : ∀ e ∈ G.edges, f e ≠ 0 →
    G.num e ≤ f e ∧ f e ≤ n ∧ f e ∈ L e ∧ veto (G.col e) ≠ f e
  proper : ∀ a ∈ G.edges, ∀ b ∈ G.edges, G.Meets a b →
    f a ≠ 0 → f a = f b → a = b
  paid : ∀ e ∈ G.edges, f e = 0 → ∀ c ∈ L e, c ≤ n → ∃ j, G.Charge veto f e c j

def Eligible (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (f : E → ℕ) (t : ℕ) (e : E) : Prop :=
  e ∈ G.edges ∧ f e = 0 ∧ t ∈ L e ∧ G.num e ≤ t ∧ veto (G.col e) ≠ t

variable {n : ℕ} {M : Finset E}

/-- The current matching covers every active but unmatched edge. -/
structure Round (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (f : E → ℕ) (t : ℕ) (M : Finset E) : Prop where
  active : ∀ e ∈ M, G.Eligible L veto f t e
  matching : ∀ a ∈ M, ∀ b ∈ M, G.Meets a b → a = b
  covers : ∀ e, G.Eligible L veto f t e → e ∉ M → ∃ w ∈ M, G.Better w e

theorem choose_round (G : Grid E B I) (L : E → Finset ℕ) (veto : I → ℕ)
    (f : E → ℕ) (t : ℕ) : ∃ M, G.Round L veto f t M := by
  classical
  let S := G.edges.filter (G.Eligible L veto f t)
  obtain ⟨M, hM⟩ := G.stable S (filter_subset _ _)
  refine ⟨M, ⟨fun _ he => (mem_filter.mp (hM.sub he)).2, hM.matching, ?_⟩⟩
  exact fun e h => hM.covers e (mem_filter.mpr ⟨h.1, h⟩)

/-- A row with a compatible edge carrying the current label cannot go unmatched. -/
theorem force_row (R : G.Rules L veto) (A : G.Stage L veto n f)
    (B' : G.Round L veto f (n+1) M) (he : e ∈ G.edges)
    (hc : n+1 ∈ L e) (lt : n+1 < G.num e)
    {w : E} (hw : w ∈ G.edges) (row : G.row w = G.row e)
    (num : G.num w = n+1) : ∃ u ∈ M, G.row u = G.row e := by
  have empty : f w = 0 := by
    by_contra hn
    obtain ⟨h1,h2,_⟩ := A.legal w hw hn
    omega
  have ok : veto (G.col w) ≠ n+1 := by
    intro eq
    apply R.missed w hw
    rw [eq, ← num, min_eq_left (G.top w hw)]
  have eligible : G.Eligible L veto f (n+1) w :=
    ⟨hw, empty, R.along e he _ hc lt w hw row num, num.le, ok⟩
  by_cases h : w ∈ M
  · exact ⟨w, h, row⟩
  obtain ⟨u, hu, better⟩ := B'.covers w eligible h
  rcases better with b|b
  · exact ⟨u, hu, b.1.trans row⟩
  · have le := (B'.active u hu).2.2.2.1
    exact (not_lt_of_ge (le.trans num.ge) b.2).elim

theorem charge_new (R : G.Rules L veto) (A : G.Stage L veto n f)
    (B' : G.Round L veto f (n+1) M) {g : E → ℕ} (paint : ∀ w ∈ M, g w = n+1)
    (he : e ∈ G.edges) (empty : f e = 0) (left : e ∉ M) (hc : n+1 ∈ L e) :
    ∃ j, G.Charge veto g e (n+1) j := by
  have top := G.top e he
  by_cases lt : n+1 < G.num e
  · by_cases hit : ∃ u ∈ M, G.row u = G.row e
    · obtain ⟨u, hu, row⟩ := hit
      have act := B'.active u hu
      exact charge_painted act.1 (Or.inl ⟨row, lt_of_le_of_lt act.2.2.2.1 lt⟩)
        (paint u hu)
    · refine ⟨n+1, by omega, by omega, lt.ne,
        Or.inl ⟨by omega, Or.inl (by omega), ?_⟩⟩
      rintro ⟨w, hw, better, num⟩
      rcases better with row|col
      · exact hit (force_row R A B' he hc lt hw row.1 num)
      · have := col.2
        omega
  · by_cases collision : veto (G.col e) = n+1
    · have miss := R.missed e he
      rw [collision] at miss
      refine ⟨min (n+1) G.q, by omega, by omega, miss.symm,
        Or.inl ⟨rfl, Or.inr collision, ?_⟩⟩
      rintro ⟨w, hw, better, num⟩
      rcases better with row|col
      · have := row.2
        omega
      · apply R.missed w hw
        rw [col.1, collision, num]
    · obtain ⟨w, hw, better⟩ := B'.covers e
        ⟨he, empty, hc, le_of_not_gt lt, collision⟩ left
      exact charge_painted (B'.active w hw).1 better (paint w hw)

theorem stages (R : G.Rules L veto) (n : ℕ) : ∃ f, G.Stage L veto n f := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ⟨?_, ?_, ?_⟩⟩
    · exact fun _ _ hn => (hn rfl).elim
    · exact fun _ _ _ _ _ hn => (hn rfl).elim
    · intro e he _ c hc le
      have := R.positive e he c hc
      omega
  | succ n ih =>
    obtain ⟨f, A⟩ := ih
    obtain ⟨M, B'⟩ := choose_round G L veto f (n+1)
    let g := fun e => if e ∈ M then n+1 else f e
    have paint : ∀ w ∈ M, g w = n+1 := fun w hw => ite_eq_left hw
    have keep : ∀ w, f w ≠ 0 → g w = f w := by
      intro w hw
      exact ite_eq_right (fun hm => hw (B'.active w hm).2.1)
    have detect : ∀ w ∈ G.edges, g w = n+1 → w ∈ M := by
      intro w hw hg
      by_contra hn
      have eq : g w = f w := ite_eq_right hn
      have nz : f w ≠ 0 := by omega
      have le := (A.legal w hw nz).2.1
      omega
    refine ⟨g, ⟨?_, ?_, ?_⟩⟩
    · intro e he nz
      by_cases hm : e ∈ M
      · rw [paint e hm]
        obtain ⟨_, _, hc, le, ok⟩ := B'.active e hm
        exact ⟨le, le_rfl, hc, ok⟩
      have eq : g e = f e := ite_eq_right hm
      rw [eq] at nz ⊢
      obtain ⟨a,b,c,d⟩ := A.legal e he nz
      exact ⟨a, Nat.le_succ_of_le b, c, d⟩
    · intro a ha b hb meet nz eq
      by_cases hm : a ∈ M
      · exact B'.matching a hm b (detect b hb (eq.symm.trans (paint a hm))) meet
      have hn : b ∉ M := fun h => hm (detect a ha (eq.trans (paint b h)))
      have ea : g a = f a := ite_eq_right hm
      have eb : g b = f b := ite_eq_right hn
      rw [ea, eb] at eq
      exact A.proper a ha b hb meet (ea ▸ nz) eq
    · intro e he empty c hc le
      have left : e ∉ M := by
        intro h
        have := paint e h
        omega
      have old : f e = 0 := (show g e = f e from ite_eq_right left).symm.trans empty
      rcases Nat.eq_or_lt_of_le le with eq|lt
      · subst c
        exact charge_new R A B' paint he old left hc
      · obtain ⟨j, paid⟩ := A.paid e he old c hc (Nat.le_of_lt_succ lt)
        exact ⟨j, charge_keep paid (R.positive e he c hc) keep⟩

/-- A genuine complete list coloring, with all column vetoes observed. -/
structure Solution (G : Grid E B I) (L : E → Finset ℕ)
    (veto : I → ℕ) (f : E → ℕ) : Prop where
  allowed : ∀ e ∈ G.edges, f e ∈ L e
  avoids : ∀ e ∈ G.edges, f e ≠ veto (G.col e)
  proper : ∀ a ∈ G.edges, ∀ b ∈ G.edges, G.Meets a b → f a = f b → a = b

/-- Theorem 2 with varying lists. No matching is assumed in the hypotheses. -/
theorem solve (R : G.Rules L veto) : ∃ f, G.Solution L veto f := by
  classical
  let values := G.edges.biUnion L
  let N := values.sup id
  obtain ⟨f, A⟩ := stages R N
  have nz (e) (he : e ∈ G.edges) : f e ≠ 0 := by
    intro h
    apply not_all_charged (f := f) R he
    intro c hc
    apply A.paid e he h c hc
    have mem : c ∈ values := mem_biUnion.mpr ⟨e, he, hc⟩
    exact le_sup (f := id) mem
  exact ⟨f, ⟨fun e he => (A.legal e he (nz e he)).2.2.1,
    fun e he => (A.legal e he (nz e he)).2.2.2.symm,
    fun a ha b hb meet => A.proper a ha b hb meet (nz a ha)⟩⟩

/-- The constant-row formulation. Row palettes may intersect arbitrarily. -/
theorem solve_rows (G : Grid E B I) (palette : B → Finset ℕ) (veto : I → ℕ)
    (size : ∀ b, (palette b).card = G.q)
    (positive : ∀ b, ∀ c ∈ palette b, 1 ≤ c)
    (missed : ∀ e ∈ G.edges, G.num e ≠ min (veto (G.col e)) G.q) :
    ∃ f, G.Solution (fun e => palette (G.row e)) veto f := by
  refine solve ⟨fun e _ => size (G.row e), fun e _ => positive (G.row e), missed, ?_⟩
  intro e _ c hc _ w _ row _
  simpa only [row] using hc

#print axioms stable
#print axioms not_all_charged
#print axioms force_row
#print axioms charge_new
#print axioms stages
#print axioms solve
#print axioms solve_rows

end Grid
end U3DiffOverlap
