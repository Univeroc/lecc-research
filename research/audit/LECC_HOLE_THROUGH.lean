import LECC_HOLE_HALL

/-! # Representatives with an exit from every set meeting a fault -/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s c d p q : E → ℕ} {B : Finset (V × ℕ)} {k a b r : ℕ}
  {A R S T U W X F : Finset E} {i j e f z : E}

variable {w : E → E}

structure Through (g : E → Sym2 V) (c : E → ℕ) (a b : ℕ)
    (T U : Finset E) (w : E → E) : Prop where
  edge : ∀ i ∈ U, Adj g i (w i) ∧ c (w i) = b
  inj : Set.InjOn w ↑U
  exits : ∀ W ⊆ U, (W ∩ T).Nonempty →
    ∃ i ∈ W, ∃ z ∉ W, c z = a ∧ Adj g z (w i)

theorem Best.through (K : Best g L a p T c) (ba : b ≠ a)
    (all : U ⊆ demand g L c a b (actual c a)) :
    ∃ w, Through g c a b T U w := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases op : OpenEnd g c a b U
    · obtain ⟨j,hj,z,nz,cz,zj⟩ := op
      obtain ⟨cj,i,hi,ij⟩ := memRequest.mp hj
      obtain ⟨w,hw⟩ := ih _ (erase_ssubset hi) ((erase_subset ..).trans all)
      let v (e) := if e = i then j else w e
      have vi : v i = j := ite_eq_left rfl
      have vo (e) (ne : e ≠ i) : v e = w e := ite_eq_right ne
      have fresh (e) (he : e ∈ U.erase i) : w e ≠ j := by
        intro eq
        apply K.privateBlock (b := b) (all.trans (filter_subset ..)) hi ij nz cz zj
        exact memRequest.mpr ⟨cj,e,he,eq ▸ (hw.edge _ he).1⟩
      refine ⟨v,?_,?_,?_⟩
      · intro e he
        by_cases ei : e = i
        · rw [ei,vi]
          exact ⟨ij,cj⟩
        rw [vo _ ei]
        exact hw.edge e (mem_erase.mpr ⟨ei,he⟩)
      · intro e he f hf eq
        by_cases ei : e = i
        · subst e
          by_contra ne
          rw [vi,vo _ (Ne.symm ne)] at eq
          exact fresh _ (mem_erase.mpr ⟨Ne.symm ne,hf⟩) eq.symm
        by_cases fi : f = i
        · subst f
          rw [vo _ ei,vi] at eq
          exact False.elim (fresh _ (mem_erase.mpr ⟨ei,he⟩) eq)
        rw [vo _ ei,vo _ fi] at eq
        exact hw.inj (mem_erase.mpr ⟨ei,he⟩) (mem_erase.mpr ⟨fi,hf⟩) eq
      intro W sub hit
      by_cases iw : i ∈ W
      · exact ⟨i,iw,z,fun t => nz (sub t),cz,by rwa [vi]⟩
      have su : W ⊆ U.erase i :=
        fun _ t => mem_erase.mpr ⟨fun eq => iw (eq ▸ t),sub t⟩
      obtain ⟨e,he,y,ny,cy,ye⟩ := hw.exits W su hit
      exact ⟨e,he,y,ny,cy,by rwa [vo _ (mem_erase.mp (su he)).1]⟩
    obtain ⟨w,inj,edge⟩ := K.injectBlock ba all
    refine ⟨w,edge,inj,?_⟩
    rintro W sub ⟨e,t⟩
    obtain ⟨ew,et⟩ := mem_inter.mp t
    exact False.elim (disjoint_left.mp (K.closedTrade ba all op).1 et (sub ew))

def wants (L : E → Finset ℕ) (a b : ℕ) (A : Finset E) :=
  A.filter fun i => b ∈ (L i).erase a

omit [Fintype E] in
@[simp] theorem memWants : i ∈ wants L a b A ↔ i ∈ A ∧ b ≠ a ∧ b ∈ L i := by
  simp [wants]

structure BlockPlan (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ)
    (T A : Finset E) (w : E → E) : Prop where
  edge : ∀ i ∈ wants L a b A, Adj g i (w i) ∧ w i ∉ A ∧ b ∈ L (w i)
  shared : ∀ i ∈ wants L a b A, ∀ f ∈ wants L a b A,
    w i = w f → a ∈ L (w i) → i = f
  exits : ∀ W ⊆ wants L a b A, (W ∩ T).Nonempty →
    ∃ i ∈ W, a ∉ L (w i) ∨ ∃ z ∈ A, z ∉ W ∧ Adj g z (w i)

theorem Best.plan (K : Best g L a p T c) (b : ℕ) :
    ∃ w, BlockPlan g L a b T (actual c a) w ∧
      ∀ i ∈ wants L a b (actual c a), c (w i) = b := by
  by_cases ba : b = a
  · subst b
    have no : wants L a a (actual c a) = ∅ := by ext i; simp
    refine ⟨id,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [no]
  let U := demand g L c a b (actual c a)
  let Q := wants L a b (actual c a)
  obtain ⟨u,hu⟩ := K.through ba (show U ⊆ demand g L c a b (actual c a) from Subset.rfl)
  have dirty (i : E) (hi : i ∈ Q) (ni : i ∉ U) :
      ∃ j, Adj g i j ∧ c j = b ∧ a ∉ L j := by
    obtain ⟨ia,_,bi⟩ := memWants.mp hi
    have neg : ¬ Eligible g L c i a b := fun h => ni (mem_filter.mpr ⟨ia,bi,h⟩)
    unfold Eligible at neg
    push Not at neg
    exact neg
  have chooseOne (i : E) : ∃ j, (i ∈ Q → Adj g i j ∧ c j = b) ∧
      (i ∈ U → j = u i) ∧ (i ∈ Q → a ∈ L j → i ∈ U) := by
    by_cases hi : i ∈ U
    · exact ⟨u i,fun _ => hu.edge i hi,fun _ => rfl,fun _ _ => hi⟩
    by_cases qi : i ∈ Q
    · obtain ⟨j,ij,cj,aj⟩ := dirty i qi hi
      exact ⟨j,fun _ => ⟨ij,cj⟩,fun h => False.elim (hi h),
        fun _ h => False.elim (aj h)⟩
    exact ⟨i,fun h => False.elim (qi h),fun h => False.elim (hi h),
      fun h => False.elim (qi h)⟩
  choose v hv using chooseOne
  refine ⟨v,⟨?_,?_,?_⟩,fun i h => ((hv i).1 h).2⟩
  · intro i hi
    obtain ⟨ij,cj⟩ := (hv i).1 hi
    have na : c (v i) ≠ a := fun h => ba (cj.symm.trans h)
    exact ⟨ij,fun h => na (memActual.mp h),cj ▸ K.fit _ (fun h => na (K.mark _ h))⟩
  · intro i hi f hf eq av
    have it := (hv i).2.2 hi av
    have ft := (hv f).2.2 hf (eq ▸ av)
    rw [(hv i).2.1 it,(hv f).2.1 ft] at eq
    exact hu.inj it ft eq
  intro W sw hit
  by_cases d : ∃ i ∈ W, a ∉ L (v i)
  · obtain ⟨i,hi,ai⟩ := d
    exact ⟨i,hi,.inl ai⟩
  push Not at d
  have su : W ⊆ U := fun i hi => (hv i).2.2 (sw hi) (d i hi)
  obtain ⟨i,hi,z,nz,cz,zj⟩ := hu.exits W su hit
  exact ⟨i,hi,.inr ⟨z,memActual.mpr cz,nz,by rwa [(hv i).2.1 (su hi)]⟩⟩

#print axioms Best.through
#print axioms Best.plan

end
end LECC.Hole.Junction
