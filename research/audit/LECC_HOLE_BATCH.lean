import LECC_HOLE_TRADE

/-!
# Forcing a simultaneous obstruction at a boundary of the shifted set

One matching can try the same replacement at every chosen bad position.
At least one edge outside the chosen set resists the entire operation.
-/

open LECC.General LECC.LocalStar Finset
open scoped Classical
namespace LECC.Hole.Junction
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L M : E → Finset ℕ}
  {s : E → ℕ} {B : Finset (V × ℕ)} {k a b : ℕ} {S : Finset E} {i j : E}

variable {c d p : E → ℕ} {e f z : E} {X : Finset ℕ} {T A R F : Finset E}
  {r : ℕ}

theorem Best.fixed (K : Best g L a p T c) (hi : c i = a)
    (hx : b ∈ L i) (ne : b ≠ a) : ∃ j, Adj g i j ∧ c j = b := by
  by_contra! miss
  have h : Trade g L c a ∅ {i} := by
    refine ⟨⟨by simp,by simp⟩,singleton_subset_iff.mpr (memActual.mpr hi),by simp,?_⟩
    intro j hj
    rw [mem_singleton] at hj
    subst j
    exact ⟨b,hx,ne,fun z iz _ => miss z iz⟩
  have l := (K.stops h).2
  simp at l

theorem Best.held (K : Best g L a p T c) (he : e ∈ T)
    (be : b ∈ L e) (ba : b ≠ a) (el : Eligible g L c e a b) :
    ∃ j, Held g L c e a b j := by
  let F := blockers g e c b
  have incoming : Incoming g L c a F := by
    constructor
    · intro i hi
      obtain ⟨ei,ci⟩ := blockerMem.mp hi
      exact ⟨ci ▸ ba,el i ei ci⟩
    · intro i hi j hj adj
      exact K.ok i j adj ((blockerMem.mp hi).2.trans (blockerMem.mp hj).2.symm)
  have candidate : Choice g L c a F e b :=
    ⟨be,ba,fun i ei ni ci => ni (blockerMem.mpr ⟨ei,ci⟩)⟩
  obtain ⟨j,hj,fail⟩ := K.prevent incoming he ⟨b,candidate⟩
  have je : j ≠ e := fun eq => fail (eq.symm ▸ (show ∃ y, Choice g L c a F e y from ⟨b,candidate⟩))
  obtain ⟨ja,i,hi,ji⟩ := mem_filter.mp hj
  rw [memActual] at ja
  refine ⟨j,⟨ja,i,blockerMem.mp hi,flip ji,je⟩,?_⟩
  intro y yj ya
  by_contra! no
  refine fail ⟨y,yj,ya,?_⟩
  intro z jz nf
  have ze : z ≠ e := by
    rintro rfl
    exact K.ok _ _ jz (ja.trans (K.mark _ he).symm)
  exact no z ze jz (fun f => nf (blockerMem.mpr f))

theorem Best.guarded (K : Best g L a p T c)
    (init : ∀ i ∈ faults L p, p i = a) : Guarded g L a T c := by
  have miss (i) (hi : i ∈ T) : a ∉ L i := by
    have h := memFaults.mp (K.sub hi)
    rwa [init _ (K.sub hi)] at h
  refine ⟨K.ok,fun i hi => ⟨K.mark i hi,miss i hi⟩,K.fit,?_⟩
  intro e b he be el
  exact K.held he be (fun h => miss e he (h ▸ be)) el

def request (g : E → Sym2 V) (c : E → ℕ) (b : ℕ) (R : Finset E) :=
  univ.filter fun j => c j = b ∧ ∃ i ∈ R, Adj g i j

@[simp] theorem memRequest :
    j ∈ request g c b R ↔ c j = b ∧ ∃ i ∈ R, Adj g i j := by simp [request]

structure Stop (g : E → Sym2 V) (L : E → Finset ℕ) (c : E → ℕ)
    (a b : ℕ) (R : Finset E) (z : E) : Prop where
  outside : z ∉ R
  atZ : c z = a
  path : ∃ j ∈ request g c b R, Adj g j z
  blocked : ∀ y ∈ L z, y ≠ a →
    ∃ i, Adj g z i ∧ i ∉ request g c b R ∧ c i = y

theorem Best.batch (K : Best g L a p T c) (ba : b ≠ a)
    (both : (T ∩ R).Nonempty)
    (offer : ∀ i ∈ R, b ∈ L i ∧ Eligible g L c i a b) :
    ∃ z, Stop g L c a b R z := by
  obtain ⟨e,t⟩ := both
  obtain ⟨he,er⟩ := mem_inter.mp t
  have incoming : Incoming g L c a (request g c b R) := by
    constructor
    · intro j hj
      obtain ⟨bj,i,hi,ij⟩ := memRequest.mp hj
      exact ⟨fun eq => ba (bj.symm.trans eq),(offer i hi).2 j ij bj⟩
    · intro i hi j hj adj
      exact K.ok i j adj ((memRequest.mp hi).1.trans (memRequest.mp hj).1.symm)
  have choose (i) (hi : i ∈ R) : Choice g L c a (request g c b R) i b :=
    ⟨(offer i hi).1,ba,fun j ij nj eq => nj (memRequest.mpr ⟨eq,i,hi,ij⟩)⟩
  obtain ⟨z,hz,fail⟩ := K.prevent incoming he ⟨b,choose e er⟩
  obtain ⟨az,j,hj,zj⟩ := mem_filter.mp hz
  refine ⟨z,fun h => fail ⟨b,choose z h⟩,memActual.mp az,⟨j,hj,flip zj⟩,?_⟩
  intro y yz ne
  by_contra! none
  exact fail ⟨y,yz,ne,none⟩

theorem Best.batchShift (K : Best g L a p T c) (H : Shifted g L a b S p)
    (non : T.Nonempty) :
    ∃ z, Stop g L c a b T z ∧ z ∉ S ∧ a ∈ L z ∧
      ∃ i j, i ∈ T ∧ Triple g L a b S c i j z ∧ p i = a ∧ p j = b := by
  obtain ⟨e,et⟩ := non
  have data (i) (hi : i ∈ T) := H.side i (H.root (K.sub hi)).1
  have ba : b ≠ a := fun h => (data e et).2 (h ▸ (data e et).1)
  obtain ⟨z,st⟩ := K.batch ba ⟨e,mem_inter.mpr ⟨et,et⟩⟩
    (fun i hi => ⟨(data i hi).1,H.eligible K.toKept hi⟩)
  have za : a ∈ L z := st.atZ ▸ K.fit z st.outside
  have nz : z ∉ S := fun h => (H.side z h).2 za
  obtain ⟨j,hj,jz⟩ := st.path
  obtain ⟨bj,i,hi,ij⟩ := memRequest.mp hj
  have pi := H.root (K.sub hi)
  have pj := (K.save i hi j ij).symm.trans bj
  obtain ⟨ns,db⟩ := H.double pi ij pj
  exact ⟨z,st,nz,za,i,j,hi,⟨pi.1,ns,nz,ij,jz,⟨fun eq => nz (eq ▸ pi.1),
    fun iz => K.ok i z iz ((K.mark i hi).trans st.atZ.symm)⟩,
    K.mark i hi,bj,st.atZ,db,za⟩,pi.2,pj⟩

#print axioms Best.fixed
#print axioms Best.guarded
#print axioms Best.batch
#print axioms Best.batchShift

end
end LECC.Hole.Junction
