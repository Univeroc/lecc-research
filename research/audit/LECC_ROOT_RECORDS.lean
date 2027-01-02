import LECC_SW_ROOT_LEAN

/-!
# Counting actual surviving records after partial bans at a neighbour

Each record is a projection of a single proper colouring of the entire
exterior. A partial ban can be chosen on an arbitrary subset of that star.
The full least-obstruction hypothesis is used only through Least.avoid.
-/
open LECC.General LECC.Hole LECC.SWRoot Finset
open scoped Classical
noncomputable section
namespace LECC.Records
variable {I A : Type}

/-- One (possibly different) colour to avoid in each column. -/
def Evades (S : Finset I) (R : Finset A) (val : A → I → ℕ) : Prop :=
  ∀ t : I → ℕ, ∃ a ∈ R, ∀ i ∈ S, val a i ≠ t i

variable {S T : Finset I} {R : Finset A} {val : A → I → ℕ}

theorem Evades.count (h : Evades S R val) : S.card < R.card := by
  by_contra! small
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥R ≤ Fintype.card ↥S by simpa using small)
  let pos := fun a : ↥R => (φ a).val
  have inj : Function.Injective pos := fun _ _ e => φ.injective (Subtype.ext e)
  let vals := fun a : ↥R => val a.val (pos a)
  let t := Function.extend pos vals (fun _ => 0)
  obtain ⟨a,ha,avoid⟩ := h t
  let b : ↥R := ⟨a,ha⟩
  exact avoid _ (φ b).property (inj.extend_apply vals (fun _ => 0) b).symm

def survivors (R : Finset A) (val : A → I → ℕ) (T : Finset I) (b : I → ℕ) : Finset A :=
  R.filter (fun a => ∀ i ∈ T, val a i ≠ b i)

theorem Evades.remaining (h : Evades S R val) (ht : T ⊆ S) (b : I → ℕ) :
    Evades (S \ T) (survivors R val T b) val := by
  intro t
  obtain ⟨a,ha,good⟩ := h (fun i => if i ∈ T then b i else t i)
  refine ⟨a,mem_filter.mpr ⟨ha,?_⟩,?_⟩
  · intro i hi
    have f := good i (by exact ht hi)
    rwa [ite_eq_left hi] at f
  intro i hi
  obtain ⟨hS,hT⟩ := mem_sdiff.mp hi
  have f := good i hS
  rwa [ite_eq_right hT] at f

theorem Evades.loss (h : Evades S R val) (ht : T ⊆ S) (b : I → ℕ) :
    (R \ survivors R val T b).card + S.card < R.card + T.card := by
  have f := (h.remaining ht b).count
  have sub : survivors R val T b ⊆ R := filter_subset _ _
  rw [card_sdiff_of_subset ht] at f
  rw [card_sdiff_of_subset sub]
  have u := card_le_card ht
  have v := card_le_card sub
  omega

theorem Evades.tight (h : Evades S R val) (eq : R.card = S.card + 1)
    {i : I} (hi : i ∈ S) {a d : A} (ha : a ∈ R) (hd : d ∈ R)
    (same : val a i = val d i) : a = d := by
  let b := fun _ : I => val d i
  let U := R \ survivors R val {i} b
  have loss : U.card + S.card < R.card + ({i} : Finset I).card :=
    h.loss (singleton_subset_iff.mpr hi) b
  rw [card_singleton] at loss
  have cap : U.card ≤ 1 := by omega
  apply card_le_one.mp cap
  · refine mem_sdiff.mpr ⟨ha,fun bad => ?_⟩
    exact (mem_filter.mp bad).2 i (mem_singleton_self i) same
  refine mem_sdiff.mpr ⟨hd,fun bad => ?_⟩
  exact (mem_filter.mp bad).2 i (mem_singleton_self i) rfl

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
  {p q : V} {e : E} {k : ℕ}

/-- Keep these unbanned positions. Other positions at q are given one ban. -/
def Free (g : E → Sym2 V) (p q : V) (U : Finset E)
    (b : E → ℕ) (c : E → ℕ) : Prop :=
  ∀ i ∈ exterior g p, q ∈ g i → i ∉ U → c i ≠ b i

/-- If a list of codes covers all real records, it must evade every ban. -/
theorem real (H : Least k g p L) (pe : p ∈ g e) (qe : q ∈ g e)
    {U : Finset E} (sub : U ⊆ exterior g p) (inc : ∀ i ∈ U, q ∈ g i)
    (b : E → ℕ) {val : A → E → ℕ}
    (cover : ∀ c, Valid g (exterior g p) L c → Free g p q U b c →
      ∃ a ∈ R, ∀ i ∈ U, val a i = c i) :
    Evades U R val := by
  intro t
  obtain ⟨c,hc,ok⟩ := H.avoid pe qe (fun i => if i ∈ U then t i else b i)
  have hf : Free g p q U b c := by
    intro i hi qi out
    have good := ok i hi qi
    rwa [ite_eq_right out] at good
  obtain ⟨a,ha,code⟩ := cover c hc hf
  refine ⟨a,ha,fun i hi => ?_⟩
  have good := ok i (sub hi) (inc i hi)
  rwa [ite_eq_left hi,← code i hi] at good

theorem lower_bound (H : Least k g p L) (pe : p ∈ g e) (qe : q ∈ g e)
    {U : Finset E} (sub : U ⊆ exterior g p) (inc : ∀ i ∈ U, q ∈ g i)
    (b : E → ℕ) {val : A → E → ℕ}
    (cover : ∀ c, Valid g (exterior g p) L c → Free g p q U b c →
      ∃ a ∈ R, ∀ i ∈ U, val a i = c i) : U.card + 1 ≤ R.card :=
  (real H pe qe sub inc b cover).count

#print axioms Evades.count
#print axioms Evades.remaining
#print axioms Evades.loss
#print axioms Evades.tight
#print axioms real
#print axioms lower_bound

end LECC.Records
end