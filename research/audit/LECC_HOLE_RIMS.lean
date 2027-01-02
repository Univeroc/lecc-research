import LECC_LOCKED_PAIR

/-!
# The palettes at a hole with at most two singly blocked colours

No regularity, simplicity, or optimality of an ordinary colouring
is assumed. Count adjacent edges by their identities.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {e f : E} {u v : V}
  {L : E → Finset ℕ} {s c : E → ℕ} {k x : ℕ}

abbrev Near (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) : Prop :=
  Valid g (univ.erase e) L c

def Sol (g : E → Sym2 V) (L : E → Finset ℕ) : Prop :=
  ∃ c, Proper g c ∧ ∀ e, c e ∈ L e

theorem sol_iff : Sol g L ↔ Feasible g univ L := by
  constructor
  · rintro ⟨c,ok,mem⟩
    exact ⟨c,fun i _ => mem i,fun i _ j _ => ok i j⟩
  rintro ⟨c,mem,ok⟩
  exact ⟨c,fun i j => ok i (mem_univ _) j (mem_univ _),fun i => mem i (mem_univ _)⟩

def starAt (g : E → Sym2 V) (u : V) := univ.filter (fun i => u ∈ g i)
def rim (g : E → Sym2 V) (e : E) (c : E → ℕ) (u : V) :=
  ((starAt g u).erase e).image c
def blockers (g : E → Sym2 V) (e : E) (c : E → ℕ) (x : ℕ) :=
  (nbr g univ e).filter (fun i => c i = x)
def moves (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) :=
  (L e).filter (fun x => (blockers g e c x).card = 1)
def Rigid (g : E → Sym2 V) (L : E → Finset ℕ) : Prop :=
  ∀ e c, Near g L e c → (moves g L e c).card ≤ 2

theorem rimMem : x ∈ rim g e c u ↔ ∃ i, i ≠ e ∧ u ∈ g i ∧ c i = x := by
  simp [rim,starAt,and_assoc]

theorem blockerMem : f ∈ blockers g e c x ↔ Adj g e f ∧ c f = x := by
  simp [blockers]

theorem sizeStar (hr : Proper g s) (bd : ∀ i, s i < k) (u : V) :
    (starAt g u).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn s
  · intro i _
    exact mem_range.mpr (bd i)
  intro i hi j hj eq
  by_contra ne
  exact hr i j ⟨ne,u,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩ eq

theorem rimLt (hr : Proper g s) (bd : ∀ i, s i < k) (ue : u ∈ g e) (c : E → ℕ) :
    (rim g e c u).card < k := by
  have hu : e ∈ starAt g u := mem_filter.mpr ⟨mem_univ _,ue⟩
  exact card_image_le.trans_lt ((card_erase_lt_of_mem hu).trans_le (sizeStar hr bd u))

theorem occupied (bad : ¬ Sol g L) (h : Near g L e c) (hx : x ∈ L e) :
    (blockers g e c x).Nonempty := by
  by_contra no
  apply bad
  apply sol_iff.mpr
  refine ⟨_,h.add hx ?_⟩
  exact fun i hi eq => no ⟨i,blockerMem.mpr ⟨(nbrMem.mp hi).2,eq.symm⟩⟩

theorem otherEnd (endpts : g e = s(u,v)) (nx : x ∉ rim g e c u)
    (hf : f ∈ blockers g e c x) : v ∈ g f := by
  obtain ⟨⟨ne,w,we,wf⟩,eq⟩ := blockerMem.mp hf
  rw [endpts,Sym2.mem_iff] at we
  rcases we with rfl | rfl
  · exact (nx (rimMem.mpr ⟨f,ne.symm,wf,eq⟩)).elim
  exact wf

theorem missing (bad : ¬ Sol g L) (h : Near g L e c) (endpts : g e = s(u,v))
    (hx : x ∈ L e) (nx : x ∉ rim g e c u) :
    x ∈ moves g L e c ∧ x ∈ rim g e c v := by
  obtain ⟨f,hf⟩ := occupied bad h hx
  have vf := otherEnd endpts nx hf
  obtain ⟨af,cf⟩ := blockerMem.mp hf
  refine ⟨mem_filter.mpr ⟨hx,card_eq_one.mpr ⟨f,?_⟩⟩,rimMem.mpr ⟨f,af.1.symm,vf,cf⟩⟩
  ext i
  rw [mem_singleton]
  constructor
  · intro hi
    obtain ⟨ai,ci⟩ := blockerMem.mp hi
    by_contra ne
    exact h.2 i (by simp [ai.1.symm]) f (by simp [af.1.symm])
      ⟨ne,v,otherEnd endpts nx hi,vf⟩ (ci.trans cf.symm)
  rintro rfl
  exact hf

/-- Inputs record the ordinary row witness and edge-list sizes. -/
structure Instance (g : E → Sym2 V) (L : E → Finset ℕ) (k : ℕ) : Prop where
  rows : ∃ s, Proper g s ∧ ∀ i, s i < k
  size : ∀ i, (L i).card = k
  bad : ¬ Sol g L

theorem Instance.gap (H : Instance g L k) (ue : u ∈ g e) (c : E → ℕ) :
    ∃ x ∈ L e, x ∉ rim g e c u := by
  obtain ⟨s,hr,bd⟩ := H.rows
  exact exists_mem_notMem_of_card_lt_card (by rw [H.size]; exact rimLt hr bd ue c)

theorem Instance.rimEq (H : Instance g L k) (h : Near g L e c)
    (two : (moves g L e c).card ≤ 2) (ue : u ∈ g e)
    (hx : x ∈ L e) (nx : x ∉ rim g e c u) :
    rim g e c u = (L e).erase x := by
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp ue
  obtain ⟨y,hy,ny⟩ := H.gap (e := e) (u := v) (by simp [ends]) c
  have mx := missing H.bad h ends hx nx
  have my := missing H.bad h (ends.trans Sym2.eq_swap) hy ny
  have xy : x ≠ y := fun eq => ny (eq ▸ mx.2)
  have sub : (L e).erase x ⊆ rim g e c u := by
    intro z hz
    obtain ⟨zx,ze⟩ := mem_erase.mp hz
    by_contra nz
    have zy : z ≠ y := fun eq => nz (eq.symm ▸ my.2)
    have inc : ({z,x,y} : Finset ℕ) ⊆ moves g L e c := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact (missing H.bad h ends ze nz).1
      · exact mx.1
      · exact my.1
    have lt := (card_le_card inc).trans two
    rw [card_insert_of_notMem (by simp [zx,zy]),card_pair xy] at lt
    omega
  obtain ⟨s,hr,bd⟩ := H.rows
  have bound := rimLt hr bd ue c
  exact (eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hx,H.size]; omega)).symm

#print axioms missing
#print axioms Instance.rimEq

def core (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ) :=
  L e \ moves g L e c

theorem Instance.rimSub (H : Instance g L k) (h : Near g L e c)
    (two : (moves g L e c).card ≤ 2) (ue : u ∈ g e) :
    rim g e c u ⊆ L e := by
  obtain ⟨x,hx,nx⟩ := H.gap ue c
  rw [H.rimEq h two ue hx nx]
  exact erase_subset ..

theorem Instance.coreSub (H : Instance g L k) (h : Near g L e c) (ue : u ∈ g e) :
    core g L e c ⊆ rim g e c u := by
  obtain ⟨v,ends⟩ := Sym2.mem_iff_exists.mp ue
  intro z hz
  obtain ⟨hl,hm⟩ := mem_sdiff.mp hz
  by_contra n
  exact hm (missing H.bad h ends hl n).1

theorem Instance.moveCount (H : Instance g L k) (h : Near g L e c) :
    2 ≤ (moves g L e c).card := by
  obtain ⟨⟨u,v⟩,ends⟩ := Sym2.mk_surjective (g e)
  have he : g e = s(u,v) := ends.symm
  obtain ⟨x,hx,nx⟩ := H.gap (e := e) (u := u) (by simp [he]) c
  obtain ⟨y,hy,ny⟩ := H.gap (e := e) (u := v) (by simp [he]) c
  have mx := missing H.bad h he hx nx
  have my := missing H.bad h (he.trans Sym2.eq_swap) hy ny
  have xy : x ≠ y := fun eq => ny (eq ▸ mx.2)
  rw [← card_pair xy]
  exact card_le_card (insert_subset mx.1 (singleton_subset_iff.mpr my.1))

theorem Instance.coreCard (H : Instance g L k) (h : Near g L e c)
    (two : (moves g L e c).card ≤ 2) :
    (core g L e c).card + 2 = k := by
  have sub : moves g L e c ⊆ L e := filter_subset ..
  rw [← le_antisymm two (H.moveCount h)]
  exact (card_sdiff_add_card_eq_card sub).trans (H.size e)

theorem Instance.coreErase (H : Instance g L k) (h : Near g L e c)
    (two : (moves g L e c).card ≤ 2) (ue : u ∈ g e)
    (hm : x ∈ moves g L e c) (hu : x ∈ rim g e c u) :
    core g L e c = (rim g e c u).erase x := by
  apply eq_of_subset_of_card_le
  · intro z hz
    exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2 (eq.symm ▸ hm),H.coreSub h ue hz⟩
  rw [card_erase_of_mem hu]
  have csize := H.coreCard h two
  obtain ⟨s,pr,bd⟩ := H.rows
  have small := rimLt pr bd ue c
  omega

theorem oneBlock (hm : x ∈ moves g L e c) (hf : f ∈ blockers g e c x) :
    blockers g e c x = {f} := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (mem_filter.mp hm).2
  rw [hi,mem_singleton] at hf
  exact hf.symm ▸ hi

theorem slide (h : Near g L e c) (a : Adj g e f)
    (hm : c f ∈ moves g L e c) :
    Near g L f (Function.update c e (c f)) := by
  have eq := oneBlock hm (blockerMem.mpr ⟨a,rfl⟩)
  have inc : (univ.erase f).erase e ⊆ univ.erase e :=
    erase_subset_erase e (erase_subset ..)
  have old : Valid g ((univ.erase f).erase e) L c :=
    ⟨fun i hi => h.1 i (inc hi),fun i hi j hj => h.2 i (inc hi) j (inc hj)⟩
  apply old.add (mem_filter.mp hm).1
  intro i hi ec
  have hb : i ∈ blockers g e c (c f) := blockerMem.mpr ⟨(nbrMem.mp hi).2,ec.symm⟩
  rw [eq,mem_singleton] at hb
  exact (mem_erase.mp (nbrMem.mp hi).1).1 hb

theorem slideBack (h : Near g L e c) (a : Adj g e f) :
    c f ∈ moves g L f (Function.update c e (c f)) := by
  refine mem_filter.mpr ⟨h.1 f (by simp [a.1.symm]),card_eq_one.mpr ⟨e,?_⟩⟩
  ext i
  rw [blockerMem,mem_singleton]
  constructor
  · rintro ⟨ai,eq⟩
    by_contra ne
    rw [Function.update_of_ne ne] at eq
    exact h.2 f (by simp [a.1.symm]) i (by simp [ne]) ai eq.symm
  rintro rfl
  exact ⟨flip a,Function.update_self ..⟩

theorem rimSlide (ue : u ∈ g e) (uf : u ∈ g f) (ne : e ≠ f) :
    rim g f (Function.update c e (c f)) u = rim g e c u := by
  ext z
  rw [rimMem,rimMem]
  constructor
  · rintro ⟨i,ni,ui,rfl⟩
    by_cases ie : i = e
    · subst i
      exact ⟨f,ne.symm,uf,by simp⟩
    exact ⟨i,ie,ui,(Function.update_of_ne ie ..).symm⟩
  rintro ⟨i,ni,ui,rfl⟩
  by_cases ie : i = f
  · subst i
    exact ⟨e,ne,ue,Function.update_self ..⟩
  exact ⟨i,ie,ui,Function.update_of_ne ni ..⟩

theorem Instance.coreSlide (H : Instance g L k) (h : Near g L e c)
    (a : Adj g e f) (hm : c f ∈ moves g L e c)
    (two : (moves g L e c).card ≤ 2)
    (two' : (moves g L f (Function.update c e (c f))).card ≤ 2) :
    core g L f (Function.update c e (c f)) = core g L e c := by
  obtain ⟨ne,u,ue,uf⟩ := a
  have r : c f ∈ rim g e c u := rimMem.mpr ⟨f,ne.symm,uf,rfl⟩
  have eq := rimSlide (c := c) ue uf ne
  have a : Adj g e f := ⟨ne,u,ue,uf⟩
  rw [H.coreErase (slide h a hm) two' uf (slideBack h a) (eq.symm ▸ r),
    H.coreErase h two ue hm r,eq]

#print axioms slide
#print axioms Instance.coreSlide

end
end LECC.Hole
