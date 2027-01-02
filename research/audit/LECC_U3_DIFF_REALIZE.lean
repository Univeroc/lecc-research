import LECC_U3_DIFF_REPRESENT

/-! Realizing any scheduled template with nonzero active palette smaller than k. -/
noncomputable section
namespace U3DiffPrivate.RowCore
open Finset U3DiffOverlap Profile
open scoped Classical

variable {n : ℕ} {P : Finset ℕ} {x : Word n} {L : Lists n}
    {b d : Row n} {i : Col n} {a : ℕ}
    {A : Row n → Finset (Col n)} {w : Cell n → ℕ}
    {R : Finset (Row n)} {y : Row n → Word n}
    {q j : Row n → Col n} {u : Cell n → ℕ}

theorem solve_above {E B I : Type} {G : Grid E B I} (L : E → Finset ℕ) (v : I → ℕ)
    (rules : G.Rules L v) :
    ∃ f, G.Solution L v f ∧ ∀ e ∈ G.edges, G.num e ≤ f e := by
  let colors := G.edges.biUnion L
  let M := colors.sup id
  obtain ⟨f,st⟩ := Grid.stages rules M
  have nz (e) (m : e ∈ G.edges) : f e ≠ 0 := by
    intro blank
    apply Grid.not_all_charged (f := f) rules m
    intro c mc
    have m' : c ∈ colors := mem_biUnion.mpr ⟨e,m,mc⟩
    exact st.paid e m blank c mc (le_sup (f := id) m')
  exact ⟨f,⟨fun e m => (st.legal e m (nz e m)).2.2.1,
    fun e m => (st.legal e m (nz e m)).2.2.2.symm,
    fun e me v mv pair => st.proper e me v mv pair (nz e me)⟩,
    fun e m => (st.legal e m (nz e m)).1⟩

theorem numbered (sz : Normalize.lengths L) (eq : P = palette L x)
    (small : P.card ≤ n) (lab : Numbering A (n+1) u)
    (avoid : ∀ e : Cell n, e.2 ∈ A e.1 → u e ≠ vetoCode P x e.2) :
    ∃ w, Provisional L x P A w ∧ ∀ e : Cell n, e.2 ∈ A e.1 → u e ≤ w e := by
  let G := lab.grid
  let T : Cell n → Finset ℕ := fun e => synth L P e.1
  have rules : G.Rules T (vetoCode P x) := by
    refine ⟨fun e _ => names_size sz _ _,fun _ _ _ m => positive _ m,?_,?_⟩
    · intro e me
      change u e ≠ min (vetoCode P x e.2) (n+1)
      rw [min_eq_left (vetoCode.cap small x _)]
      exact avoid e (dom.mp me)
    · intro e _ c mc _ g _ row _
      change g.1 = e.1 at row
      unfold T
      rw [row]
      exact mc
  obtain ⟨w,ok,le⟩ := solve_above _ _ rules
  refine ⟨w,⟨fun b i m => ok.allowed (b,i) (dom.mpr m),?_,
    fun e m g h => ok.proper _ (dom.mpr m) _ (dom.mpr h)⟩,
    fun e m => le e (dom.mpr m)⟩
  intro b i m h
  have hit : x i ∈ P := by
    rw [eq]
    exact mem_palette.mpr ⟨⟨_,rfl⟩,b,h⟩
  have v := ok.avoids (b,i) (dom.mpr m)
  change w (b,i) ≠ vetoCode P x i at v
  rw [vetoCode,ite_eq_left hit] at v
  rw [code,ite_eq_left hit]
  exact v

theorem low_one (sz : Normalize.lengths L) (eq : P = palette L x)
    (small : P.card ≤ n) (lab : Numbering A (n+1) u)
    (avoid : ∀ e : Cell n, e.2 ∈ A e.1 → u e ≠ vetoCode P x e.2) :
    ∃ w, Provisional L x P A w ∧
      ∀ b i, 0 < gap L b → u (b,i) = 1 → i ∈ blank L P A w b := by
  obtain ⟨w,h,lo⟩ := numbered sz eq small lab avoid
  let g (e : Cell n) := if 0 < gap L e.1 ∧ u e = 1 then 1 else w e
  have good (e : Cell n) (me : e.2 ∈ A e.1) : u e ≤ g e := by
    unfold g
    split
    next l => exact l.2.le
    exact lo _ me
  refine ⟨g,⟨?_,?_,?_⟩,?_⟩
  · intro b i m
    unfold g
    split
    next l => exact mem_union.mpr (Or.inr (token_one l.1))
    exact h.incl _ _ m
  · intro b i m hit
    unfold g
    split
    · exact (code.high _ _).ne
    exact h.avoid _ _ m hit
  · intro e me r mr meet same
    by_cases g1 : g e = 1
    · apply lab.apart e me r mr meet
      have le := good e me
      have lr := good r mr
      have := lab.lo e me
      have := lab.lo r mr
      omega
    apply h.prop _ me _ mr meet
    unfold g at same g1
    split at g1
    · contradiction
    next m =>
      rw [ite_eq_right m] at same
      split at same
      · contradiction
      exact same
  · intro b i pos one
    exact mem_blank.mpr (Or.inr (by simp only [g,pos,one,and_self,ite_true]; exact token_one pos))

def Extra (L : Lists n) (x : Word n) (R : Finset (Row n)) (y : Row n → Word n) :=
  ∀ b ∈ R, gap L b = 1 ∧ ∀ i, y b i ∈ priv L x b i

theorem Scheduled.actual (w : Scheduled P x R (free L x) y q j u)
    (sz : Normalize.lengths L) (fixed : Fixed L univ) (eq : P = palette L x)
    (small : P.card ≤ n) (bonus : Extra L x R y) :
    Extends L x := by
  obtain ⟨f,h,low⟩ := low_one sz eq small w.labels w.avoid
  apply h.actual fixed
  intro b
  have cnt := h.count b (tokens P (gap L b)) (fun _ _ m => m)
  rw [token_size,card_compl,Fintype.card_fin] at cnt
  by_cases m : b ∈ R
  · obtain ⟨gap1,leg⟩ := bonus b m
    have size : (keepCols R j b).card = n := by
      simp [keepCols,m,Col]
    rw [size,gap1] at cnt
    have left := low b (q b) (by omega) (w.low b)
    have right : j b ∈ blank L P (keepCols R j) f b := by
      simp [m]
    exact two_room left right (by omega) (leg _) (leg _) (w.diff b m)
  have size : (keepCols R j b).card = n+1 := by simp [keepCols,m,Col]
  rw [size] at cnt
  apply enough_room sz (by omega)
  intro pos
  exact Or.inl ⟨q b,low _ _ pos (w.low b),w.safe b⟩

theorem middle (hn : 2 ≤ n) (sz : Normalize.lengths L) (fixed : Fixed L univ)
    (eq : P = palette L x) (small : P.card ≤ n) (non : P.Nonempty)
    (size : R.card = repeats P x) (bonus : Extra L x R y)
    (spread : Spread P R y) : Extends L x := by
  subst P
  have safe (b : Row n) (m : b ∈ R) (i : Col n) : free L x b i := by
    obtain ⟨one,hit⟩ := bonus b m
    obtain ⟨ne,mem⟩ := mem_priv.mp (hit i)
    have one' : (avail L b i).card = 1 := (avail_size sz b i).trans one
    exact fun bad => ne (card_le_one.mp one'.le _ mem _ bad)
  obtain ⟨_,_,_,w⟩ := schedule hn (fun _ mem => (mem_palette.mp mem).1)
    small non size (fixed.one x) (fun b i m => fixed.all b i m) safe spread
  exact w.actual sz fixed rfl small bonus

#print axioms solve_above
#print axioms low_one
#print axioms middle
end U3DiffPrivate.RowCore
end
