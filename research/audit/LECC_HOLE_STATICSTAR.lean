import LECC_HOLE_BANKCOVER

/-! # Static forced colours on a star with the outside fixed -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L N : E → Finset ℕ}
  {e i j f h p q r z : E} {u v w x y : V} {c d b s : E → ℕ}
  {T X Y : Finset E} {W : Finset ℕ} {k t a : ℕ}


variable {P Q : V → Prop}

variable {B : V → Prop}

def StarChoice (g : E → Sym2 V) (T : Finset E) (N : E → Finset ℕ) (c : E → ℕ)
    (u : V) (s : E → ℕ) : Prop :=
  Set.InjOn s (↑(starAt g u) : Set E) ∧
    ∀ j, u ∈ g j → (j ∈ T → s j ∈ N j) ∧ (j ∉ T → s j = c j)

def StarNeeds (g : E → Sym2 V) (T : Finset E) (N : E → Finset ℕ) (c : E → ℕ)
    (a : ℕ) (u : V) : Prop :=
  ∀ s, StarChoice g T N c u s → ∃ j ∈ T, u ∈ g j ∧ s j = a

theorem Travel.star (tr : Travel g L e c i d) (base : Near g L e c)
    (out : u ∉ g i) : StarChoice g (region g L e c) (room g L e c) c u d := by
  have ne {z} (uz : u ∈ g z) : z ≠ i := fun h => out (h ▸ uz)
  constructor
  · intro j hj f hf eq
    have uj := (mem_filter.mp hj).2
    have uf := (mem_filter.mp hf).2
    by_contra n
    exact tr.ne base (ne uj) (ne uf) ⟨n,u,uj,uf⟩ eq
  intro j uj
  exact ⟨fun _ => tr.legal base (ne uj),tr.away⟩

theorem starRequest (base : Near g L e c) :
    Request g L e c a (StarNeeds g (region g L e c) (room g L e c) c a) := by
  intro i d tr u force out
  obtain ⟨j,hj,uj,eq⟩ := force d (tr.star base out)
  exact ⟨j,hj,fun h => out (h ▸ uj),uj,eq⟩

theorem Instance.starChoice (H : Instance g L k) (base : Near g L e c) (u : V) :
    ∃ d, StarChoice g (region g L e c) (room g L e c) c u d := by
  by_cases ue : u ∈ g e
  · obtain ⟨t,ht,nt⟩ := H.gap ue c
    obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp ue
    obtain ⟨mv,other⟩ := missing H.bad base ends ht nt
    obtain ⟨j,je,vj,rfl⟩ := rimMem.mp other
    have tr : Travel g L e c j (Function.update c e (c j)) :=
      Travel.step .start ⟨je.symm,v,by simp [ends],vj⟩ mv
    exact ⟨_,tr.star base (fun uj => nt (rimMem.mpr ⟨j,je,uj,rfl⟩))⟩
  exact ⟨c,Travel.start.star base ue⟩

/-- No demand quantifier and no walk in this local test. -/
structure UniformStar (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) (T : Finset E)
    (c : E → ℕ) (a : ℕ) (u : V) : Prop where
  full : (starAt g u).card = k
  uniform : ∃ W : Finset ℕ, W.card = k ∧ a ∈ W ∧
    (∀ i ∈ T, u ∈ g i → L i = W) ∧ (∀ j, j ∉ T → u ∈ g j → c j ∈ W ∧ c j ≠ a)

theorem UniformStar.force (F : UniformStar g L k (region g L e c) c a u) :
    StarNeeds g (region g L e c) (room g L e c) c a u := by
  obtain ⟨W,sz,ha,same,outside⟩ := F.uniform
  rintro s ⟨inj,ok⟩
  have eq : (starAt g u).image s = W := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have uj := (mem_filter.mp hj).2
      by_cases h : j ∈ region g L e c
      · rw [← same j h uj]
        exact (roomMem.mp ((ok j uj).1 h)).1
      rw [(ok j uj).2 h]
      exact (outside j h uj).1
    rw [card_image_of_injOn inj,sz,F.full]
  obtain ⟨j,hj,eqj⟩ := mem_image.mp (eq.symm ▸ ha : a ∈ (starAt g u).image s)
  have uj := (mem_filter.mp hj).2
  refine ⟨j,?_,uj,eqj⟩
  by_contra h
  exact (outside j h uj).2 (((ok j uj).2 h).symm.trans eqj)

theorem Shortage.uniform (A : Shortage g L k e c a P)
    (cut : Bipartition g (region g L e c) B) (big : Larger g (region g L e c) B)
    (hu : u ∈ bank g (region g L e c) B) :
    UniformStar g L k (region g L e c) c a u := by
  obtain ⟨⟨i,hi,ui⟩,bu⟩ := bankMem.mp hu
  obtain ⟨_,eq,full⟩ := A.bankList cut big bu hi ui
  obtain ⟨ai,ok⟩ := roomMem.mp (A.allowed hi)
  refine ⟨full,L i,A.ins.size i,ai,fun j hj uj => A.bankUniform cut big bu hj hi uj ui,?_⟩
  intro j out uj
  have ej : e ≠ j := fun h => out (h ▸ startMem)
  have ij : i ≠ j := fun h => out (h ▸ hi)
  have mem : c j ∈ rim g e c u := rimMem.mpr ⟨j,ej.symm,uj,rfl⟩
  exact ⟨eq.symm ▸ mem_insert_of_mem mem,fun h => out (ok j ⟨ij,u,ui,uj⟩ h)⟩

#print axioms starRequest
#print axioms Instance.starChoice
#print axioms UniformStar.force
#print axioms Shortage.uniform

end
end LECC.Hole
