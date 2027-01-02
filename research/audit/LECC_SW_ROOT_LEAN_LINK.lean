import LECC_SW_ROOT_LEAN_PORT
import LECC_U3_TWIN

/-! # Converting the bounded induction hypothesis to the two-port interface -/

open LECC.General LECC.Hole Finset
open scoped Classical
namespace LECC.SWRoot

theorem linked_of_connectedAt {V E : Type} {g : E → Sym2 V} {p : V}
    (h : LECC.Twin.ConnectedAt g p) : Linked g := by
  intro P ha hb
  by_contra cut
  let R (v : V) := ∃ i, P i ∧ v ∈ g i
  have step (i u v) (hu : u ∈ g i) (hv : v ∈ g i) (x : R u) : R v := by
    obtain ⟨j,pj,uj⟩ := x
    have pi : P i := by
      by_contra no
      exact cut ⟨j,i,pj,no,fun eq => no (eq ▸ pj),u,uj,hu⟩
    exact ⟨i,pi,hv⟩
  have base : R p := by
    by_contra np
    obtain ⟨i,pi⟩ := ha
    exact h (fun t => ¬ R t) np (fun j u v hu hv nu rv => nu (step j v u hv hu rv))
      (g i).out.1 ⟨i,pi,Sym2.out_fst_mem _⟩
  obtain ⟨j,nj⟩ := hb
  obtain ⟨i,pi,vi⟩ := h R base step (g j).out.1
  exact cut ⟨i,j,pi,nj,fun eq => nj (eq ▸ pi),_,vi,Sym2.out_fst_mem _⟩

theorem Below.twin {k n : ℕ} (h : Below k n) : LECC.Twin.Small k n := by
  intro V E fv fe lt g nl p conn touch s ok bd free L sh lo
  exact h.solve lt nl ok bd (linked_of_connectedAt conn) touch free
    (fun i hi => (sh i hi).ge) (fun i hi => (lo i hi).ge)

#print axioms linked_of_connectedAt
#print axioms Below.twin

/- Remove unused labels before applying the finite-vertex hypothesis. -/

theorem connected_of_linked {V E : Type} {g : E → Sym2 V} {p : V}
    (h : Linked g) (active : ∀ v, ∃ i, v ∈ g i) : LECC.Twin.ConnectedAt g p := by
  intro P hp step v
  by_contra nv
  obtain ⟨i,pi⟩ := active p
  obtain ⟨j,vj⟩ := active v
  let R (a : E) := ∀ u ∈ g a, P u
  have ri : R i := fun u hu => step i p u pi hu hp
  have nj : ¬ R j := fun r => nv (r v vj)
  obtain ⟨a,b,ra,nb,_,w,wa,wb⟩ := h R ⟨i,ri⟩ ⟨j,nj⟩
  exact nb (fun u hu => step b w u wb hu (ra w wa))

theorem Short.finite {V E : Type} [Fintype E] {k : ℕ} {g : E → Sym2 V} {p : V}
    {L : E → Finset ℕ} (H : Short k g p L) :
    ∃ (W : Type) (_ : Fintype W) (a : E → Sym2 W) (q : W),
      LECC.Twin.ConnectedAt a q ∧ Short k a q L ∧ (∀ c, Proper g c ↔ Proper a c) := by
  let S := univ.biUnion fun i => (g i).toFinset
  have supp (i : E) (v : V) (h : v ∈ g i) : v ∈ S :=
    mem_biUnion.mpr ⟨i,mem_univ _,Sym2.mem_toFinset.mpr h⟩
  let a (i : E) := (g i).attachWith (supp i)
  have proj (i : E) : (a i).map Subtype.val = g i := Sym2.attachWith_map_subtypeVal _
  have mem (i) (v : ↥S) : v ∈ a i ↔ v.val ∈ g i := by
    rw [← proj i]
    constructor
    · exact fun h => Sym2.mem_map.mpr ⟨v,h,rfl⟩
    intro h
    obtain ⟨u,hu,eq⟩ := Sym2.mem_map.mp h
    exact (Subtype.ext eq : u = v) ▸ hu
  have active (v : ↥S) : ∃ i, v ∈ a i := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp v.property
    exact ⟨i,(mem i v).mpr (Sym2.mem_toFinset.mp h)⟩
  have conn : Linked a := by
    intro P yes no
    obtain ⟨i,j,pi,nj,ne,v,vi,vj⟩ := H.linked P yes no
    let u : ↥S := ⟨v,supp i v vi⟩
    exact ⟨i,j,pi,nj,ne,u,(mem i u).mpr vi,(mem j u).mpr vj⟩
  have nl (i) : ¬(a i).IsDiag := by
    intro bad
    apply H.loopless i
    rw [← proj i]
    exact (Sym2.isDiag_map Subtype.val_injective).mpr bad
  have transfer (c : E → ℕ) : Proper g c ↔ Proper a c := by
    have eq : (fun i => (a i).map Subtype.val) = g := funext proj
    exact eq ▸ (LECC.Ports.mapProper (g := a) (c := c) Subtype.val_injective)
  obtain ⟨i,hi⟩ := card_pos.mp H.positive
  have pi := (mem_filter.mp hi).2
  let q : ↥S := ⟨p,supp i p pi⟩
  obtain ⟨s,ok,bd⟩ := H.rows
  have same : starAt a q = starAt g p := by
    ext j
    simp only [starAt,mem_filter,mem_univ,true_and]
    exact mem j q
  refine ⟨↥S,inferInstance,a,q,connected_of_linked conn active,
    ⟨nl,⟨s,(transfer s).mp ok,bd⟩,conn,by rw [same]; exact H.positive,
      by rw [same]; exact H.defect,?_⟩,transfer⟩
  intro j
  by_cases hj : p ∈ g j
  · rw [H.sizes,ite_eq_left hj,ite_eq_left ((mem j q).mpr hj)]
  rw [H.sizes,ite_eq_right hj,ite_eq_right (mt (mem j q).mp hj)]

theorem Least.finite {V E : Type} [Fintype E] {k : ℕ} {g : E → Sym2 V} {p : V}
    {L : E → Finset ℕ} (H : Least k g p L) :
    ∃ (W : Type) (_ : Fintype W) (a : E → Sym2 W) (q : W),
      LECC.Twin.ConnectedAt a q ∧ Least k a q L ∧ (∀ c, Proper g c ↔ Proper a c) := by
  obtain ⟨W,fw,a,q,conn,H',eq⟩ := H.toShort.finite
  refine ⟨W,fw,a,q,conn,⟨H',?_,H.smaller⟩,eq⟩
  rintro ⟨c,ok,fit⟩
  exact H.bad ⟨c,(eq c).mpr ok,fit⟩

theorem below_of_twin {k n : ℕ} (sm : LECC.Twin.Small k n) : Below k n := by
  intro V E ft lt g p L H
  obtain ⟨W,fw,a,q,conn,X,transfer⟩ := H.finite
  obtain ⟨s,ok,bd⟩ := X.rows
  obtain ⟨i,hi⟩ := card_pos.mp X.positive
  obtain ⟨c,pr,fit⟩ := sm W E lt a X.loopless q conn ⟨i,(mem_filter.mp hi).2⟩
    s ok bd ((degree_iff ok bd q).mp X.defect) L
    (fun j hj => by rw [X.sizes,ite_eq_left hj])
    (fun j hj => by rw [X.sizes,ite_eq_right hj])
  exact ⟨c,(transfer c).mpr pr,fit⟩

theorem below_iff_twin (k n : ℕ) : Below k n ↔ LECC.Twin.Small k n :=
  ⟨Below.twin,below_of_twin⟩

theorem target_iff_twin : Target ↔ ∀ k n, LECC.Twin.Small k n := by
  rw [target_iff_targetWithWitness,Port.target_iff_below]
  exact ⟨fun h k n => (h k n).twin,fun h k n => below_of_twin (h k n)⟩

#print axioms connected_of_linked
#print axioms Short.finite
#print axioms Least.finite
#print axioms below_of_twin
#print axioms below_iff_twin
#print axioms target_iff_twin

end LECC.SWRoot
