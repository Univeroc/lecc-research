import LECC_U3_DIFF_CERT
import LECC_U3_DIFF_K23

/-!
# Readable polynomials for the entire three-port fragment
Independent true color variables are natural-number-indexed indeterminates.
The same coefficient polynomials work at every rational encoding.
-/
noncomputable section
namespace U3DiffSDR

open Finset U3DiffOverlap.Rectangle U3DiffOverlap.Shrink
open LECC.Boundary LECC.Boundary.Three MvPolynomial
open scoped Classical

abbrev Ports : Pos → Node 3 := attach id

def Accept (J : Grid → Box) (y : Pos → ℕ) := ∃ w, Side edge Ports J y w

variable {J : Grid → Box}

theorem good_accept {y : Pos → ℕ} (h : Good J y) : Accept J y := by
  obtain ⟨w,t,m⟩ := h
  have q := fit_inner (id : Pos → Pos) Function.injective_id y w t (by
    intro i e eq
    rw [show i = e.2 from eq]
    exact (m e).2)
  exact ⟨w,q.1,fun e => (m e).1,q.2.2,q.2.1⟩

theorem cover_one {T : Box} (h : T.card ≤ 1) : ∃ d : ℕ, T ⊆ {d} := by
  rcases T.eq_empty_or_nonempty with rfl|⟨d,md⟩
  · exact ⟨0,empty_subset _⟩
  exact ⟨d,fun i mi => mem_singleton.mpr (card_le_one.mp h i mi d md)⟩

theorem cover_two {T : Box} (h : T.card ≤ 2) : ∃ u v : ℕ, T ⊆ {u,v} := by
  by_cases eq : T.card = 2
  · obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp eq
    exact ⟨u,v,Subset.rfl⟩
  obtain ⟨u,sub⟩ := cover_one (T := T) (by omega)
  exact ⟨u,u,sub.trans (subset_insert _ _)⟩

theorem actual_rule (sz : ∀ e, 3 ≤ (J e).card) : PortRule (Accept J) := by
  obtain ⟨r,E,r3,room,go⟩ := six sz
  have use (x) (h : r ≤ (names E x).card) : Accept J x := good_accept (go x h)
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact .distinct (fun y _ _ _ => use y (Nat.zero_le _))
  · have small (i) : ∃ u v : ℕ, E i ⊆ {u,v} := by
      apply cover_two
      have le := room i
      omega
    choose u v sub using small
    refine .one u v ?_
    rintro y ⟨i,hu,hv⟩
    apply use
    have miss : y i ∉ E i := by
      intro m
      have h := sub i m
      simp [hu,hv] at h
    exact card_pos.mpr ⟨y i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,miss⟩,rfl⟩⟩
  · have small (i) : ∃ d : ℕ, E i ⊆ {d} := by
      apply cover_one
      have le := room i
      omega
    choose d sub using small
    refine .two d ?_
    rintro y ⟨i,j,hi,hj,ne⟩
    apply use
    have survivor (t) (out : y t ≠ d t) : y t ∈ names E y :=
      mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,
        fun m => out (mem_singleton.mp (sub t m))⟩,rfl⟩
    exact one_lt_card.mpr ⟨y i,survivor _ hi,y j,survivor _ hj,ne⟩
  · refine .distinct ?_
    intro y a b c
    apply use
    have none (i) : E i = ∅ := by
      have le := room i
      apply card_eq_zero.mp
      omega
    have inj : Function.Injective y := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> grind
    simp [names,none,card_image_of_injective _ inj,Ix]

theorem six_certificate (sz : ∀ e, 3 ≤ (J e).card) (z : ℕ → ℚ) :
    ∃ R, Reads edge Ports J z R ∧ Leading R :=
  portCertificate edge Ports J z (actual_rule sz)

theorem six_glue {W F : Type} (sz : ∀ e, 3 ≤ (J e).card)
    (h : F → Sym2 W) (d : Pos → W) (M : F → Box)
    {z : ℕ → ℚ} (hz : Function.Injective z)
    {S : P} (c : Reads h d M z S) (s : Leading S)
    (T : Pos → Box) (large : ∀ i, 3 ≤ (T i).card) :
    ∃ f, LECC.General.Proper (sewn edge Ports h d) f ∧
      ∀ e, f e ∈ Sum.elim (Sum.elim J M) T e :=
  glueFromPortRule edge Ports J h d M hz (actual_rule sz) c s T large


abbrev TrueNames := MvPolynomial ℕ ℚ

/-- All choices are made before specializing the true colors. -/
theorem six_translated (sz : ∀ e, 3 ≤ (J e).card) :
    ∃ A B : Pos → TrueNames, (∀ i, (A i).totalDegree ≤ 1) ∧
      (∀ i, (B i).totalDegree ≤ 2) ∧
      ∀ z : ℕ → ℚ, Reads edge Ports J z
        (translated (fun i => eval z (A i)) (fun i => eval z (B i))) := by
  cases actual_rule sz with
  | distinct ok =>
    refine ⟨0,0,fun i => by simp,fun i => by simp,?_⟩
    intro z y nz
    simp only [Pi.zero_apply,map_zero] at nz
    change eval (z ∘ y) (translated 0 0) ≠ 0 at nz
    rw [evalDistinct] at nz
    apply ok
    · intro eq
      exact nz (by simp [eq])
    · intro eq
      exact nz (by simp [eq])
    · intro eq
      exact nz (by simp [eq])
  | one u v ok =>
    refine ⟨fun i => X (u i) + X (v i),fun i => X (u i) * X (v i),?_,?_,?_⟩
    · intro i
      exact (totalDegree_add _ _).trans (by simp)
    · intro i
      exact (totalDegree_mul _ _).trans (by simp)
    intro z y nz
    simp only [map_mul,map_add,eval_X] at nz
    exact ok y (boxHit u v y z nz)
  | two d ok =>
    refine ⟨fun i => X (d i),0,fun i => by simp,fun i => by simp,?_⟩
    intro z y nz
    simp only [Pi.zero_apply,map_zero,eval_X] at nz
    exact ok y (twoHit d y z nz)

def expanded (a b c d e : TrueNames) (z : ℕ → ℚ) : P :=
  det 1 + (quad (eval z a) (eval z b) + lin (eval z c) (eval z d) + scalar (eval z e))

theorem six_terms (sz : ∀ e, 3 ≤ (J e).card) :
    ∃ a b c d e : TrueNames, a.totalDegree ≤ 1 ∧ b.totalDegree ≤ 1 ∧
      c.totalDegree ≤ 2 ∧ d.totalDegree ≤ 2 ∧ e.totalDegree ≤ 3 ∧
      ∀ z : ℕ → ℚ, Reads edge Ports J z (expanded a b c d e z) ∧
        Leading (expanded a b c d e z) := by
  obtain ⟨A,B,ha,hb,use⟩ := six_translated sz
  have diff (i j) : (A i - A j).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (ha i) (ha j))
  have tw (i j k) : (A i * (A k - A j) + B j - B k).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (Nat.add_le_add (ha i) (diff k j))) (hb j))) (hb k))
  have th (i j k) : (A i * (B j - B k)).totalDegree ≤ 3 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (ha i)
      ((totalDegree_sub _ _).trans (max_le (hb j) (hb k))))
  refine ⟨A 1 - A 2,A 2 - A 0,A 0 * (A 2 - A 1) + B 1 - B 2,
    A 1 * (A 0 - A 2) + B 2 - B 0,
    A 0 * (B 2 - B 1) + A 1 * (B 0 - B 2) + A 2 * (B 1 - B 0),
    diff 1 2,diff 2 0,tw 0 1 2,tw 1 2 0,
    (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (th 0 2 1) (th 1 0 2))) (th 2 1 0)),?_⟩
  intro z
  simp only [expanded,map_add,map_mul,map_sub]
  exact ⟨use z,translated_leading (fun i => eval z (A i)) (fun i => eval z (B i))⟩

#print axioms actual_rule
#print axioms six_certificate
#print axioms six_glue
#print axioms six_translated
#print axioms six_terms


theorem idx_plus (s : Exps Ix) (i j k u v w : ℕ) :
    idx i j k = s + idx u v w ↔
    u ≤ i ∧ v ≤ j ∧ w ≤ k ∧ idx (i-u) (j-v) (k-w) = s := by
  have proj (a b c : ℕ) (r : Exps Ix) :
      idx a b c = r ↔ r 0 = a ∧ r 1 = b ∧ r 2 = c := by
    constructor
    · rintro rfl
      simp [idx]
    · rintro ⟨x,y,z⟩
      ext t
      fin_cases t
      · simpa [idx] using x.symm
      · simpa [idx] using y.symm
      · simpa [idx] using z.symm
  rw [proj,proj]
  simp [idx]
  omega

theorem shifted_term (s : Exps Ix) (i j k u v w : ℕ) (r : ℚ) :
    (term i j k r).coeff (s + idx u v w) =
      if u ≤ i ∧ v ≤ j ∧ w ≤ k then (term (i-u) (j-v) (k-w) r).coeff s else 0 := by
  simp only [term,coeff_monomial,idx_plus]
  split_ifs <;> grind

theorem coefficient_factor (s : Exps Ix) (i j k : ℕ) (r : ℚ) :
    (term i j k r).coeff s = r * (if idx i j k = s then (1:ℚ) else 0) := by
  simp only [term,coeff_monomial]
  split <;> simp

set_option maxHeartbeats 800000 in
theorem shifted_expansion (a b c d e : TrueNames) (z : ℕ → ℚ) (s : Exps Ix) :
    (expanded a b c d e z).coeff s =
    (det 1).coeff s +
      eval z b * (det 1).coeff (s + idx 1 0 0) -
      eval z a * (det 1).coeff (s + idx 0 1 0) +
      eval z c * (det 1).coeff (s + idx 0 2 0) -
      eval z d * (det 1).coeff (s + idx 2 0 0) +
      eval z e * (det 1).coeff (s + idx 0 1 2) := by
  have add (u v : P) (s : Exps Ix) : (u+v).coeff s = u.coeff s + v.coeff s := by simp
  simp only [expanded,quad,lin,scalar,det,add,shifted_term]
  norm_num
  simp only [coefficient_factor]
  ring
#print axioms shifted_expansion


def shifts : Finset (Exps Ix) :=
  {idx 0 0 0,idx 1 0 0,idx 0 1 0,idx 0 2 0,idx 2 0 0,idx 0 1 2}

def weights (a b c d e : TrueNames) (t : Exps Ix) : TrueNames :=
  if t = idx 0 0 0 then 1 else if t = idx 1 0 0 then b else
  if t = idx 0 1 0 then -a else if t = idx 0 2 0 then c else
  if t = idx 2 0 0 then -d else if t = idx 0 1 2 then e else 0

theorem idx_zero : idx 0 0 0 = 0 := by simp [idx]

theorem weights_room {a b c d e : TrueNames} (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) (hc : c.totalDegree ≤ 2) (hd : d.totalDegree ≤ 2)
    (he : e.totalDegree ≤ 3) (t) (m : t ∈ shifts) :
    (weights a b c d e t).totalDegree ≤ t.degree := by
  simp only [shifts,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [weights,idx_eq,idx_degree,ha,hb,hc,hd,he]

set_option maxHeartbeats 800000 in
theorem weights_sum (a b c d e : TrueNames) (z : ℕ → ℚ) (s : Exps Ix) :
    (expanded a b c d e z).coeff s =
      ∑ t ∈ shifts, eval z (weights a b c d e t) * (det 1).coeff (s+t) := by
  rw [shifted_expansion]
  simp [shifts,weights,idx_eq]
  rw [idx_zero,add_zero]
  ring

/-- A true-name polynomial version of the lowering identity.
The index set and all true-name coefficients precede all color encodings.
The degree-zero term is exactly one copy of the alternating determinant. -/
theorem six_monic (sz : ∀ e, 3 ≤ (J e).card) :
    ∃ (T : Finset (Exps Ix)) (W : Exps Ix → TrueNames),
      0 ∈ T ∧ W 0 = 1 ∧ (∀ t ∈ T, (W t).totalDegree ≤ t.degree) ∧
      ∀ z : ℕ → ℚ, ∃ R : P, Reads edge Ports J z R ∧ Leading R ∧
        ∀ s : Exps Ix, R.coeff s =
          ∑ t ∈ T, eval z (W t) * (det 1).coeff (s+t) := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,v⟩ := six_terms sz
  refine ⟨shifts,weights a b c d e,?_,?_,weights_room ha hb hc hd he,?_⟩
  · exact mem_insert.mpr (.inl idx_zero.symm)
  · simp [weights,idx_zero]
  intro z
  exact ⟨expanded a b c d e z,(v z).1,(v z).2,weights_sum a b c d e z⟩

theorem six_lower (sz : ∀ e, 3 ≤ (J e).card) (z : ℕ → ℚ) :
    ∃ R, Reads edge Ports J z R ∧ Leading R ∧ LowerSpan (det 1) R := by
  obtain ⟨T,W,_,_,_,use⟩ := six_monic sz
  obtain ⟨R,r,h,p⟩ := use z
  exact ⟨R,r,h,T,fun t => eval z (W t),p⟩

#print axioms weights_room
#print axioms weights_sum
#print axioms six_monic
#print axioms six_lower

end U3DiffSDR
end
