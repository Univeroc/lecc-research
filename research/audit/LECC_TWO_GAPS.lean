import LECC_HOLE_BANK

/-! Only the two colours a,b may move. The terminal edges missing b
belong to ONE original matching, even with parallel edges. -/

open LECC.General Finset
open scoped Classical
namespace LECC.Hole.TwoGaps
noncomputable section

variable {V E : Type} [Fintype E] {g : E → Sym2 V} {L : E → Finset ℕ}
  {e i j f h : E} {u v w : V} {c d s : E → ℕ}
  {k a b : ℕ} {P : V → Prop}

def Ends (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (a b : ℕ) (P : V → Prop) (i : E) (d : E → ℕ) : Prop :=
  ∃ u v, g i = s(u,v) ∧ P u ∧ ¬ Hit g (region g L e c) i d a u ∧ b ∉ rim g i d v

inductive Walk (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ) (i : E) (d : E → ℕ) :
    E → (E → ℕ) → Prop
  | start : Walk g L a b i d i d
  | step {j f : E} {s : E → ℕ} (prev : Walk g L a b i d j s)
      (adj : Adj g j f) (mv : s f ∈ moves g L j s) (ab : s f = a ∨ s f = b) :
      Walk g L a b i d f (Function.update s j (s f))

def zone (g : E → Sym2 V) (L : E → Finset ℕ) (a b : ℕ) (i : E) (d : E → ℕ) :=
  univ.filter (fun f => ∃ s, Walk g L a b i d f s)

@[simp] theorem zoneMem : f ∈ zone g L a b i d ↔ ∃ s, Walk g L a b i d f s := by
  simp [zone]

theorem Walk.run (r : Walk g L a b i d j s) (tr : Travel g L e c i d) :
    Travel g L e c j s := by
  induction r with
  | start => exact tr
  | step _ adj mv _ ih => exact ih.step adj mv

theorem stepEnds (A : Shortage g L k e c a P)
    (tr : Travel g L e c i d) (st : Ends g L e c a b P i d)
    (adj : Adj g i j) (mv : d j ∈ moves g L i d) (ab : d j = a ∨ d j = b) :
    Ends g L e c a b P j (Function.update d i (d j)) := by
  obtain ⟨u,v,ends,pu,miss,absent⟩ := st
  have ui : u ∈ g i := by simp [ends]
  have vi : v ∈ g i := by simp [ends]
  have na := (A.req.witness A.ins A.base tr ends pu miss).2.1
  obtain ⟨x,xi,xj⟩ := adj.2
  rw [ends,Sym2.mem_iff] at xi
  rcases ab with ha|hb
  · have vj : v ∈ g j := by
      rcases xi with rfl | rfl
      · exact (na (rimMem.mpr ⟨j,adj.1.symm,xj,ha⟩)).elim
      exact xj
    obtain ⟨z,zj,pz,mz⟩ := A.lacks (tr.step adj mv)
    obtain ⟨y,ej⟩ := Sym2.mem_iff_exists.mp zj
    have vz : v ≠ z := by
      intro eq
      apply mz
      exact ⟨i,regionMem.mpr ⟨d,tr⟩,adj.1,eq ▸ vi,by simpa using ha⟩
    have vy : v = y := ((Sym2.mem_iff.mp (ej ▸ vj))).resolve_left vz
    subst y
    exact ⟨z,v,ej,pz,mz,by rwa [rimSlide vi vj adj.1]⟩
  · have nv : v ∉ g j := fun h => absent (rimMem.mpr ⟨j,adj.1.symm,h,hb⟩)
    have uj : u ∈ g j := by
      rcases xi with rfl | rfl
      · exact xj
      exact (nv xj).elim
    have ne : d j ≠ a := fun h => na (rimMem.mpr ⟨j,adj.1.symm,uj,h⟩)
    obtain ⟨w,ej⟩ := Sym2.mem_iff_exists.mp uj
    have wj : w ∈ g j := by simp [ej]
    have nw : w ≠ u := by
      intro wu
      obtain ⟨y,yj,py,my⟩ := A.lacks (tr.step adj mv)
      have yn : y ≠ u := by
        intro eq
        subst y
        have h := (A.req.witness A.ins A.base (tr.step adj mv) ej py my).2.2
        exact noHitSlide miss ne (wu ▸ h)
      rw [ej,Sym2.mem_iff] at yj
      exact yn ((yj.resolve_left yn).trans wu)
    have wi : w ∉ g i := by
      rw [ends,Sym2.mem_iff]
      exact fun h => nv ((h.resolve_left nw) ▸ wj)
    refine ⟨u,w,ej,pu,noHitSlide miss ne,?_⟩
    intro hw
    obtain ⟨f,fj,wf,eq⟩ := rimMem.mp hw
    have fi : f ≠ i := fun h => wi (h ▸ wf)
    rw [Function.update_of_ne fi] at eq
    exact (tr.near A.base).2 f (by simp [fi]) j (by simp [adj.1.symm])
      ⟨fj,w,wf,wj⟩ (eq.trans hb.symm)

theorem Walk.ends (r : Walk g L a b i d j s) (A : Shortage g L k e c a P)
    (tr : Travel g L e c i d) (st : Ends g L e c a b P i d) :
    Ends g L e c a b P j s := by
  induction r with
  | start => exact st
  | step prev adj mv ab ih => exact stepEnds A (prev.run tr) ih adj mv ab

theorem Walk.mask (r : Walk g L a b i d j s) (f : E) :
    (f = j ∨ s f = a ∨ s f = b) ↔ (f = i ∨ d f = a ∨ d f = b) := by
  induction r with
  | start => rfl
  | @step m n q _ adj mv ab ih =>
    rw [← ih]
    by_cases fm : f = m
    · subst f
      simp [ab]
    rw [Function.update_of_ne fm]
    by_cases fn : f = n
    · subst f
      simp [ab]
    simp [fm,fn]

theorem Walk.maskOfMem (r : Walk g L a b i d j s)
    (hf : f ∈ zone g L a b i d) : f = j ∨ s f = a ∨ s f = b := by
  obtain ⟨q,rq⟩ := zoneMem.mp hf
  exact (r.mask f).mpr ((rq.mask f).mp (.inl rfl))

theorem bMoves (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (hb : b ∈ L i) : b ∈ moves g L i d := by
  obtain ⟨u,v,ends,_,_,absent⟩ := st
  exact (missing A.ins.bad (tr.near A.base) (ends.trans Sym2.eq_swap) hb absent).1

theorem noBlock (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (hb : b ∉ L i) :
    blockers g i d b = ∅ := by
  obtain ⟨u,v,ends,pu,miss,absent⟩ := st
  have sub : rim g i d u ⊆ L i := by
    rw [A.req.fullRim A.ins A.base tr (by simp [ends]) pu miss]
    exact subset_insert ..
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨⟨ij,x,xi,xj⟩,jb⟩ := blockerMem.mp hj
  rw [ends,Sym2.mem_iff] at xi
  rcases xi with rfl|rfl
  · exact hb (sub (rimMem.mpr ⟨j,ij.symm,xj,jb⟩))
  exact absent (rimMem.mpr ⟨j,ij.symm,xj,jb⟩)

theorem neighbours (r : Walk g L a b i d j s) (A : Shortage g L k e c a P)
    (tr : Travel g L e c i d) (st : Ends g L e c a b P i d) :
    nbr g (zone g L a b i d) j = blockers g j s a ∪ blockers g j s b := by
  have tj := r.run tr
  have sj := r.ends A tr st
  ext f
  rw [nbrMem,mem_union,blockerMem,blockerMem]
  constructor
  · rintro ⟨hf,adj⟩
    exact ((r.maskOfMem hf).resolve_left adj.1.symm).imp
      (fun h => ⟨adj,h⟩) (fun h => ⟨adj,h⟩)
  rintro (⟨adj,ha⟩|⟨adj,hb⟩)
  · have mv : s f ∈ moves g L j s := ha.symm ▸ A.free tj
    exact ⟨zoneMem.mpr ⟨_,r.step adj mv (.inl ha)⟩,adj⟩
  · have ok : b ∈ L j := by
      by_contra h
      have bb : f ∈ blockers g j s b := blockerMem.mpr ⟨adj,hb⟩
      rw [noBlock A tj sj h] at bb
      exact notMem_empty _ bb
    have mv : s f ∈ moves g L j s := hb.symm ▸ bMoves A tj sj ok
    exact ⟨zoneMem.mpr ⟨_,r.step adj mv (.inr hb)⟩,adj⟩

theorem degree (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (ne : a ≠ b) (hj : j ∈ zone g L a b i d) :
    (nbr g (zone g L a b i d) j).card = if b ∈ L j then 2 else 1 := by
  obtain ⟨s,r⟩ := zoneMem.mp hj
  have tj := r.run tr
  have sj := r.ends A tr st
  have dis : Disjoint (blockers g j s a) (blockers g j s b) := by
    apply disjoint_left.mpr
    intro f hf h
    exact ne ((blockerMem.mp hf).2.symm.trans (blockerMem.mp h).2)
  rw [neighbours r A tr st,card_union_of_disjoint dis,(mem_filter.mp (A.free tj)).2]
  by_cases h : b ∈ L j
  · rw [ite_eq_left h,(mem_filter.mp (bMoves A tj sj h)).2]
  rw [ite_eq_right h,noBlock A tj sj h,card_empty]

theorem another (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (ne : a ≠ b)
    (hf : f ∈ zone g L a b i d) (nf : b ∉ L f) :
    ∃ h ∈ zone g L a b i d, h ≠ f ∧ b ∉ L h := by
  let T := zone g L a b i d
  by_contra none
  have rest : ∀ h ∈ T.erase f, (nbr g T h).card = 2 := by
    intro h hh
    obtain ⟨hn,hm⟩ := mem_erase.mp hh
    have hb : b ∈ L h := by
      by_contra no
      exact none ⟨h,hm,hn,no⟩
    exact (degree A tr st ne hm).trans (ite_eq_left hb)
  have odd : (nbr g T f).card = 1 := (degree A tr st ne hf).trans (ite_eq_right nf)
  obtain ⟨m,hm⟩ := hand g T
  have part : ∑ h ∈ T.erase f, (nbr g T h).card = (T.erase f).card * 2 := by
    rw [sum_congr rfl rest]
    simp
  have total := add_sum_erase T (fun h => (nbr g T h).card) hf
  change (nbr g T f).card + ∑ h ∈ T.erase f, (nbr g T h).card =
    ∑ h ∈ T, (nbr g T h).card at total
  rw [odd,part,hm] at total
  omega

theorem original (tr : Travel g L e c i d) (A : Shortage g L k e c a P)
    (hb : b ∈ L i) (hf : f ∈ zone g L a b i d) (nf : b ∉ L f) :
    f ∈ region g L e c ∧ f ≠ i ∧ d f = a := by
  obtain ⟨q,r⟩ := zoneMem.mp hf
  have fi : f ≠ i := fun eq => nf (eq.symm ▸ hb)
  have no : d f ≠ b := by
    intro h
    exact nf (h ▸ (tr.near A.base).1 f (by simp [fi]))
  exact ⟨regionMem.mpr ⟨_,r.run tr⟩,fi,
    (((r.mask f).mp (.inl rfl)).resolve_left fi).resolve_right no⟩

def omissions (g : E → Sym2 V) (L : E → Finset ℕ) (e : E) (c : E → ℕ)
    (i : E) (d : E → ℕ) (a b : ℕ) :=
  ((region g L e c).erase i).filter (fun f => d f = a ∧ b ∉ L f)

theorem twoOrAll (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (ne : a ≠ b) (hb : b ∈ L i) :
    (∀ f ∈ zone g L a b i d, b ∈ L f) ∨
    2 ≤ (omissions g L e c i d a b).card := by
  by_cases all : ∀ f ∈ zone g L a b i d, b ∈ L f
  · exact .inl all
  push Not at all
  obtain ⟨f,hf,nf⟩ := all
  obtain ⟨h,hh,hn,nh⟩ := another A tr st ne hf nf
  have lift (z : E) (m : z ∈ zone g L a b i d) (n : b ∉ L z) :
      z ∈ omissions g L e c i d a b := by
    obtain ⟨hr,hi,ha⟩ := original tr A hb m n
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hi,hr⟩,ha,n⟩
  exact .inr (one_lt_card.mpr ⟨h,lift h hh nh,f,lift f hf nf,hn⟩)



variable {T : Finset E} {B : V → Prop}

def NoEnd (g : E → Sym2 V) (T : Finset E) : Prop :=
  ∀ j ∈ T, ∀ x ∈ g j, ∃ f ∈ T, f ≠ j ∧ x ∈ g f

theorem allNoEnd (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (all : ∀ f ∈ zone g L a b i d, b ∈ L f) :
    NoEnd g (zone g L a b i d) := by
  intro j hj x xj
  obtain ⟨q,r⟩ := zoneMem.mp hj
  have tj := r.run tr
  obtain ⟨y,z,ej,py,my,nz⟩ := r.ends A tr st
  rw [ej,Sym2.mem_iff] at xj
  rcases xj with rfl | rfl
  · obtain ⟨mv,hb⟩ := missing A.ins.bad (tj.near A.base) (ej.trans Sym2.eq_swap) (all j hj) nz
    obtain ⟨f,fn,xf,fb⟩ := rimMem.mp hb
    have adj : Adj g j f := ⟨fn.symm,x,by simp [ej],xf⟩
    have move : q f ∈ moves g L j q := fb.symm ▸ mv
    exact ⟨f,zoneMem.mpr ⟨_,r.step adj move (.inr fb)⟩,fn,xf⟩
  · obtain ⟨mv,_,f,_,fn,xf,fa⟩ := A.req.witness A.ins A.base tj ej py my
    have adj : Adj g j f := ⟨fn.symm,x,by simp [ej],xf⟩
    have move : q f ∈ moves g L j q := fa.symm ▸ mv
    exact ⟨f,zoneMem.mpr ⟨_,r.step adj move (.inl fa)⟩,fn,xf⟩

theorem noEndLarger (cut : Bipartition g T B) (reg : NoEnd g T) (base : Near g L i d)
    (mask : ∀ j ∈ T, j = i ∨ d j = a ∨ d j = b) (hi : i ∈ T)
    (ends : g i = s(u,v)) (na : a ∉ rim g i d u) (nb : b ∉ rim g i d v) (bu : B u) :
    Larger g T B := by
  let M := mono T i d a
  have ns : u ∉ verticesOf g M := by
    intro hv
    obtain ⟨f,_,fi,uf,fa⟩ := hitMono.mp hv
    exact na (rimMem.mpr ⟨f,fi,uf,fa⟩)
  have vertex (x : V) : x ∈ verticesOf g T ↔ x = u ∨ x ∈ verticesOf g M := by
    constructor
    · intro hx
      by_cases xu : x = u
      · exact .inl xu
      right
      apply hitMono.mpr
      by_cases xi : x ∈ g i
      · obtain ⟨f,hf,fi,xf⟩ := reg i hi x xi
        have xv : x = v := by
          rw [ends,Sym2.mem_iff] at xi
          exact xi.resolve_left xu
        exact ⟨f,hf,fi,xf,((mask f hf).resolve_left fi).resolve_right
          (fun h => nb (rimMem.mpr ⟨f,fi,xv ▸ xf,h⟩))⟩
      obtain ⟨j,hj,xj⟩ := atVertex.mp hx
      obtain ⟨f,hf,fj,xf⟩ := reg j hj x xj
      have ji : j ≠ i := fun h => xi (h ▸ xj)
      have fi : f ≠ i := fun h => xi (h ▸ xf)
      rcases (mask j hj).resolve_left ji with ja|jb
      · exact ⟨j,hj,ji,xj,ja⟩
      have neq := base.2 f (by simp [fi]) j (by simp [ji]) ⟨fj,x,xf,xj⟩
      exact ⟨f,hf,fi,xf,((mask f hf).resolve_left fi).resolve_right
        (fun h => neq (h.trans jb.symm))⟩
    rintro (rfl|hm)
    · exact atVertex.mpr ⟨i,hi,by simp [ends]⟩
    obtain ⟨f,hf,_,xf,_⟩ := hitMono.mp hm
    exact atVertex.mpr ⟨f,hf,xf⟩
  have sub : M ⊆ T := fun _ h => (inMono.mp h).1
  have mat : Matching g M := Near.matching base
  have h₁ : bank g T B = insert u (bank g M B) := by
    ext x
    simp only [bank,mem_filter,vertex,mem_insert]
    by_cases h : x = u <;> simp [h,bu]
  have h₂ : bank g T (fun x => ¬ B x) = bank g M (fun x => ¬ B x) := by
    ext x
    simp only [bank,mem_filter,vertex]
    by_cases h : x = u <;> simp [h,bu]
  have out : u ∉ bank g M B := fun h => ns (mem_filter.mp h).1
  unfold Larger
  rw [h₁,h₂,card_insert_of_notMem out,(cut.restrict sub).count mat,
    (cut.swap.restrict sub).count mat]

theorem bipartiteTwo (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (st : Ends g L e c a b P i d) (ne : a ≠ b) (hb : b ∈ L i)
    (cut : Bipartition g (zone g L a b i d) B) :
    2 ≤ (omissions g L e c i d a b).card := by
  refine (twoOrAll A tr st ne hb).resolve_left ?_
  intro all
  have reg := allNoEnd A tr st all
  have hi : i ∈ zone g L a b i d := zoneMem.mpr ⟨d,.start⟩
  have mk : ∀ j ∈ zone g L a b i d, j = i ∨ d j = a ∨ d j = b :=
    fun _ hj => Walk.maskOfMem .start hj
  have km : ∀ j ∈ zone g L a b i d, j = i ∨ d j = b ∨ d j = a :=
    fun j hj => (mk j hj).imp id Or.symm
  obtain ⟨x,y,ends,px,mx,ny⟩ := st
  have nx := (A.req.witness A.ins A.base tr ends px mx).2.1
  have base := tr.near A.base
  have deny {D : V → Prop} (part : Bipartition g (zone g L a b i d) D) (dx : D x) : False := by
    have dy : ¬ D y := by
      intro yes
      have xy := part.unique hi (by simp [ends] : x ∈ g i) (by simp [ends] : y ∈ g i) dx yes
      obtain ⟨f,_,fn,yf,eq⟩ := (A.req.witness A.ins A.base tr ends px mx).2.2
      exact nx (rimMem.mpr ⟨f,fn,xy.symm ▸ yf,eq⟩)
    exact (noEndLarger part reg base mk hi ends nx ny dx).notSwap
      (noEndLarger part.swap reg base km hi (ends.trans Sym2.eq_swap) ny nx dy)
  by_cases bx : B x
  · exact deny cut bx
  exact deny cut.swap bx

theorem simultaneous (A : Shortage g L k e c a P) (tr : Travel g L e c i d)
    (ends : g i = s(u,v)) (na : a ∉ rim g i d u)
    (cut : Bipartition g (region g L e c) B) :
    ∀ b ∈ L i, b ∉ rim g i d v → 2 ≤ (omissions g L e c i d a b).card := by
  have ui : u ∈ g i := by simp [ends]
  obtain ⟨x,xi,px,mx,all⟩ := A.allButOne tr
  have ux : u = x := by
    by_contra h
    obtain ⟨f,_,fi,uf,fa⟩ := all u ⟨i,tr.here,ui⟩ h
    exact na (rimMem.mpr ⟨f,fi,uf,fa⟩)
  subst x
  obtain ⟨j,_,ji,vj,ja⟩ := (A.req.witness A.ins A.base tr ends px mx).2.2
  intro b hb nb
  have ne : a ≠ b := fun eq => nb (rimMem.mpr ⟨j,ji,vj,ja.trans eq⟩)
  have sub : zone g L a b i d ⊆ region g L e c := by
    intro f hf
    obtain ⟨q,r⟩ := zoneMem.mp hf
    exact regionMem.mpr ⟨q,r.run tr⟩
  exact bipartiteTwo A tr ⟨u,v,ends,px,mx,nb⟩ ne hb (cut.restrict sub)

theorem servedOfSparse (H : Instance g L k) (base : Near g L e c)
    (req : Request g L e c a P) (tr : Travel g L e c i d)
    (ends : g i = s(u,v)) (na : a ∉ rim g i d u)
    (cut : Bipartition g (region g L e c) B)
    (hb : b ∈ L i) (nb : b ∉ rim g i d v)
    (small : (omissions g L e c i d a b).card ≤ 1) :
    Served g L e c a P := by
  by_contra no
  have two := simultaneous ⟨H,base,req,no⟩ tr ends na cut b hb nb
  omega

#print axioms stepEnds
#print axioms degree
#print axioms twoOrAll
#print axioms bipartiteTwo
#print axioms simultaneous
#print axioms servedOfSparse

end
end LECC.Hole.TwoGaps
