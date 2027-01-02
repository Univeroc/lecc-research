import LECC_OMIT_ORDER

/-! # Distinct path starts, jointly ordered before choosing any list colours -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

structure Starts (g : E → Sym2 V) (H R : Finset E) : Prop where
  inside : R ⊆ H
  leaf : ∀ r ∈ R, (nb g H r).card ≤ 1
  separate : ∀ P, Part g H P → ∀ i ∈ R, i ∈ P → ∀ j ∈ R, j ∈ P → i = j

structure Run (g : E → Sym2 V) (H R S : Finset E) (h : E → ℕ) : Prop
    extends Order g S h where
  sub : S ⊆ H
  closed : Closed g H S
  begins : ∀ r ∈ R, r ∈ S → h r = 0
  reach : ∀ X, R ⊆ X → Closed g H X → S ⊆ X

theorem Order.combine (x : Order g S h) (y : Order g P d)
    (sub : S ⊆ H) (inP : P ⊆ H) (cl : Closed g H S) (cp : Closed g H P)
    (dis : Disjoint S P) :
    Order g (S ∪ P) (fun i => if i ∈ S then h i else d i) := by
  have left (i) (hi : i ∈ S) : (if i ∈ S then h i else d i) = h i :=
    ite_eq_left hi
  have right (i) (hi : i ∈ P) : (if i ∈ S then h i else d i) = d i :=
    ite_eq_right (disjoint_left.mp dis.symm hi)
  have all := union_subset sub inP
  constructor
  · intro i hi j hj ij
    rcases mem_union.mp hi with s | p
    · have js := cl _ s _ (all hj) ij
      rw [left _ s,left _ js]
      exact x.diff _ s _ js ij
    have jp := cp _ p _ (all hj) ij
    rw [right _ p,right _ jp]
    exact y.diff _ p _ jp ij
  intro i hi
  rcases mem_union.mp hi with s | p
  · refine (card_le_card ?_).trans (x.one _ s)
    intro j hj
    obtain ⟨n,lt⟩ := mem_filter.mp hj
    obtain ⟨u,ij⟩ := mem_nb.mp n
    have js := cl _ s _ (all u) ij
    rw [left _ js,left _ s] at lt
    exact mem_filter.mpr ⟨mem_nb.mpr ⟨js,ij⟩,lt⟩
  refine (card_le_card ?_).trans (y.one _ p)
  intro j hj
  obtain ⟨n,lt⟩ := mem_filter.mp hj
  obtain ⟨u,ij⟩ := mem_nb.mp n
  have jp := cp _ p _ (all u) ij
  rw [right _ jp,right _ p] at lt
  exact mem_filter.mpr ⟨mem_nb.mpr ⟨jp,ij⟩,lt⟩

theorem Part.cover (part : Part g H P) (ir : i ∈ P) (ix : i ∈ X) (cl : Closed g H X) :
    P ⊆ X := by
  have t : P ⊆ P ∩ X := part.linked _ inter_subset_left ⟨i,mem_inter.mpr ⟨ir,ix⟩⟩
    fun x hx y hy xy => mem_inter.mpr ⟨hy,cl _ (mem_inter.mp hx).2 _ (part.sub hy) xy⟩
  exact t.trans inter_subset_right

theorem Starts.run (st : Starts g H R) (bd : ∀ i ∈ H, (nb g H i).card ≤ 2) :
    ∃ S h, Run g H R S h ∧ R ⊆ S := by
  let V := H.powerset.filter fun S => ∃ h, Run g H R S h
  have emp : ∅ ∈ V := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => 0,
      ⟨by simp,by simp⟩,empty_subset _,?_,by simp,fun _ _ _ => empty_subset _⟩
    simp [Closed]
  obtain ⟨S,hs,max⟩ := exists_max_image V Finset.card ⟨_,emp⟩
  obtain ⟨h,go⟩ := (mem_filter.mp hs).2
  refine ⟨S,h,go,?_⟩
  intro i hi
  by_contra ni
  obtain ⟨P,ip,part⟩ := partAt (g := g) (st.inside hi)
  obtain ⟨d,y,zero⟩ := part.order ip (st.leaf _ hi) bd
  have dis : Disjoint S P := disjoint_left.mpr fun _ js jp =>
    ni (part.cover jp js go.closed ip)
  have ord := go.toOrder.combine y go.sub part.sub go.closed part.closed dis
  have sub := union_subset go.sub part.sub
  have pair : S ∪ P ∈ V := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sub,_,ord,sub,?_,?_,?_⟩
    · intro x hx z hz xz
      exact mem_union.mpr ((mem_union.mp hx).imp
        (fun xs => go.closed _ xs _ hz xz) (fun xp => part.closed _ xp _ hz xz))
    · intro j hj u
      split
      next js => exact go.begins j hj js
      next ns =>
        have jp := (mem_union.mp u).resolve_left ns
        exact (st.separate P part i hi ip j hj jp) ▸ zero
    intro X rx cl
    exact union_subset (go.reach X rx cl) (part.cover ip (rx hi) cl)
  exact (card_lt_card (show S ⊂ S ∪ P from
    ⟨subset_union_left,fun t => ni (t (mem_union_right _ ip))⟩)).not_ge (max _ pair)

#print axioms Starts.run

end
end LECC.OmitRows
