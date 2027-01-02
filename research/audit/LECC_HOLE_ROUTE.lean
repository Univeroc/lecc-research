import LECC_HOLE_BATCH

/-!
# Assigning one actual edge to each simultaneous request for a colour

For a fixed b, the assignments point out of every nonempty subset.
At a receiver that lists b, an additional neighbour of colour b is
kept apart from all edges assigned to that receiver.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

variable {U W : Finset E} {u w h : E → E}

omit [Fintype E] in
theorem third (ok : Proper g c) (ij : Adj g i j) (zj : Adj g z j)
    (fj : Adj g f j) (ci : c i = a) (cz : c z = a) (cf : c f = a)
    (ne : i ≠ z) : f = i ∨ f = z := by
  obtain ⟨_,v,vi,vj⟩ := ij
  obtain ⟨_,x,xz,xj⟩ := zj
  obtain ⟨_,y,yf,yj⟩ := fj
  have vx : v ≠ x := by
    rintro rfl
    exact ok _ _ ⟨ne,v,vi,xz⟩ (ci.trans cz.symm)
  have sides : y = v ∨ y = x := by
    obtain ⟨⟨d,q⟩,p⟩ := Sym2.mk_surjective (g j)
    change s(d,q) = g j at p
    rw [← p,Sym2.mem_iff] at vj xj yj
    rcases vj with rfl | rfl <;> rcases xj with rfl | rfl <;>
      rcases yj with rfl | rfl <;> simp_all
  rcases sides with rfl | rfl
  · exact .inl (by_contra fun n => ok _ _ ⟨n,_,yf,vi⟩ (cf.trans ci.symm))
  exact .inr (by_contra fun n => ok _ _ ⟨n,_,yf,xz⟩ (cf.trans cz.symm))

def demand (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a b : ℕ) (T : Finset E) :=
  T.filter fun i => b ∈ L i ∧ Eligible g L c i a b

structure Arc (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a b : ℕ) (i j z : E) : Prop where
  first : Adj g i j
  use : c j = b
  allow : a ∈ L j
  second : Adj g j z
  dest : c z = a
  ne : i ≠ z

structure Routes (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a b : ℕ) (U : Finset E) (w h : E → E) : Prop where
  arc : ∀ i ∈ U, Arc g L c a b i (w i) (h i)
  inj : Set.InjOn w ↑U
  exit : ∀ W ⊆ U, W.Nonempty → ∃ i ∈ W, h i ∉ W
  spare : ∀ z, (∃ i ∈ U, h i = z) → b ∈ L z →
    ∃ j, Adj g z j ∧ c j = b ∧ ∀ i ∈ U, h i = z → w i ≠ j

theorem Routes.adjoin (old : Routes g L c a b (U.erase e) w h)
    (he : e ∈ U) (s : Arc g L c a b e j z) (out : z ∉ U)
    (fresh : ∀ i ∈ U.erase e, w i ≠ j)
    (free : b ∈ L z → ∃ q, Adj g z q ∧ c q = b ∧ q ∉ request g c b U) :
    ∃ w' h', Routes g L c a b U w' h' := by
  let w' (i) := if i = e then j else w i
  let h' (i) := if i = e then z else h i
  have we : w' e = j := by simp [w']
  have pe : h' e = z := by simp [h']
  have wo (i) (ne : i ≠ e) : w' i = w i := by simp [w',ne]
  have po (i) (ne : i ≠ e) : h' i = h i := by simp [h',ne]
  have step (i) (hi : i ∈ U) : Arc g L c a b i (w' i) (h' i) := by
    by_cases t : i = e
    · subst i
      rwa [we,pe]
    rw [wo i t,po i t]
    exact old.arc _ (mem_erase.mpr ⟨t,hi⟩)
  refine ⟨w',h',step,?_,?_,?_⟩
  · intro x hx y hy eq
    by_cases xe : x = e
    · subst x
      by_contra ey
      change e ≠ y at ey
      rw [we,wo y ey.symm] at eq
      exact fresh y (mem_erase.mpr ⟨ey.symm,hy⟩) eq.symm
    by_cases ye : y = e
    · subst y
      rw [we,wo x xe] at eq
      exact False.elim (fresh x (mem_erase.mpr ⟨xe,hx⟩) eq)
    rw [wo x xe,wo y ye] at eq
    exact old.inj (mem_erase.mpr ⟨xe,hx⟩) (mem_erase.mpr ⟨ye,hy⟩) eq
  · intro W sub non
    by_cases ew : e ∈ W
    · exact ⟨e,ew,fun t => out (pe ▸ sub t)⟩
    have su : W ⊆ U.erase e :=
      fun i hi => mem_erase.mpr ⟨fun eq => ew (eq ▸ hi),sub hi⟩
    obtain ⟨i,hi,l⟩ := old.exit W su non
    exact ⟨i,hi,by rwa [po i (mem_erase.mp (su hi)).1]⟩
  intro f got bf
  by_cases same : f = z
  · subst f
    obtain ⟨q,zq,cq,nq⟩ := free bf
    refine ⟨q,zq,cq,?_⟩
    intro i hi _ eq
    exact nq (memRequest.mpr ⟨cq,i,hi,eq ▸ (step _ hi).first⟩)
  have prev (i) (hi : i ∈ U) (eq : h' i = f) : i ∈ U.erase e ∧ h i = f := by
    have ne : i ≠ e := by
      rintro rfl
      exact same (eq.symm.trans pe)
    exact ⟨mem_erase.mpr ⟨ne,hi⟩,(po _ ne).symm.trans eq⟩
  obtain ⟨x,hx,eq⟩ := got
  obtain ⟨q,fq,cq,no⟩ := old.spare f ⟨x,prev _ hx eq⟩ bf
  refine ⟨q,fq,cq,?_⟩
  intro i hi hi'
  obtain ⟨it,t⟩ := prev _ hi hi'
  rw [wo _ (mem_erase.mp it).1]
  exact no i it t

theorem Best.routes (K : Best g L a p T c) (ba : b ≠ a)
    (sub : U ⊆ demand g L c a b T) : ∃ w h, Routes g L c a b U w h := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases non : U.Nonempty
    · obtain ⟨x,hx⟩ := non
      have info (i) (hi : i ∈ U) := mem_filter.mp (sub hi)
      have mark (i) (hi : i ∈ U) := K.mark i (info i hi).1
      obtain ⟨z,stop⟩ := K.batch ba ⟨x,mem_inter.mpr ⟨(info x hx).1,hx⟩⟩
        (fun i hi => (info i hi).2)
      obtain ⟨j,hj,jz⟩ := stop.path
      obtain ⟨cj,e,he,ej⟩ := memRequest.mp hj
      have ez : e ≠ z := fun eq => stop.outside (eq ▸ he)
      have step : Arc g L c a b e j z :=
        ⟨ej,cj,(info _ he).2.2 _ ej cj,jz,stop.atZ,ez⟩
      obtain ⟨w,h,old⟩ := ih _ (erase_ssubset he) ((erase_subset ..).trans sub)
      apply old.adjoin he step stop.outside
      · intro i it eq
        obtain ⟨ne,hi⟩ := mem_erase.mp it
        have ij : Adj g i j := eq ▸ (old.arc _ it).first
        have same := third K.ok ej (flip jz) ij (mark e he) stop.atZ (mark i hi) ez
        exact stop.outside ((same.resolve_left ne) ▸ hi)
      intro bz
      obtain ⟨q,zq,nq,cq⟩ := stop.blocked b bz ba
      exact ⟨q,zq,cq,nq⟩
    rw [not_nonempty_iff_eq_empty.mp non]
    exact ⟨id,id,by simp,by simp,by simp,by simp⟩

#print axioms third
#print axioms Best.routes

end
end LECC.Hole.Junction
