import LECC_OMIT_GATE

/-! # List colouring with separate single-end requests -/

open LECC.General LECC.PaletteBlocks Finset
open scoped Classical
namespace LECC.OmitRows
noncomputable section

variable {V E : Type} {g : E → Sym2 V} {L K : E → Finset ℕ}
  {s c h d : E → ℕ} {a b k t : ℕ} {u v : V} {i j x y z e f r q : E}
  {A B C D F H M P Q R S T U W X Y Z : Finset E}

variable {ρ ξ η : E → E} {p : E → ℕ}

def Available (g : E → Sym2 V) (L : E → Finset ℕ) (H : Finset E)
    (c : E → ℕ) (e : E) : Prop :=
  ∃ t ∈ L e, ∀ i ∈ nb g H e, t ≠ c i

def Separate (g : E → Sym2 V) (H D : Finset E) (ρ : E → E) : Prop :=
  ∀ P, Part g H P → ∀ e ∈ D, ρ e ∈ P → ∀ f ∈ D, ρ f ∈ P → e = f

theorem Gate.spare (G : Gate g H e r x y)
    (left : Leftover (L e) (c r) (c x) (c y)) : Available g L H c e := by
  obtain ⟨t,lt,tr,tx,ty⟩ := left
  refine ⟨t,lt,?_⟩
  intro i hi
  have cases := G.cover hi
  simp only [mem_insert,mem_singleton] at cases
  rcases cases with rfl | rfl | rfl <;> assumption

theorem Separate.inject (sep : Separate g H D ρ) (gate : ∀ e ∈ D, Gate g H e (ρ e) (ξ e) (η e)) :
    Set.InjOn ρ ↑D := by
  intro e he f hf eq
  obtain ⟨P,rp,part⟩ := partAt (g := g) (gate e he).root
  exact sep P part e he rp f hf (eq ▸ rp)

theorem Separate.fill [Fintype E] (sep : Separate g H D ρ)
    (gate : ∀ e ∈ D, Gate g H e (ρ e) (ξ e) (η e))
    (m : Matching g A) (n : Matching g B) (eq : H = A ∪ B)
    (dis : Matching g D) (two : ∀ i ∈ H, (K i).card = 2)
    (sz : ∀ e ∈ D, (L e).card = 3) :
    ∃ c, Good g K H c ∧ ∀ e ∈ D, Available g L H c e := by
  have sub : H ⊆ A ∪ B := eq.le
  let R := D.image ρ
  have sol (i) (hi : i ∈ R) : i ∈ H ∧ ∃ v, Solo g H i v := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,solo⟩ := (gate _ he).low
    exact ⟨(gate _ he).root,v,solo⟩
  have st : Starts g H R := by
    refine ⟨fun i hi => (sol i hi).1,?_,?_⟩
    · intro i hi
      obtain ⟨mem,_,one⟩ := sol _ hi
      exact one.leaf m n sub mem
    intro P part i hi ip j hj jp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    exact congrArg ρ (sep P part e he ip f hf jp)
  obtain ⟨S,h,go,rs⟩ := st.run (by rw [eq]; exact m.pair n)
  have sort (e) : ∃ u v, e ∈ D → Gate g H e (ρ e) u v ∧
      ((u ∉ S ∧ v ∉ S) ∨ (u ∈ S ∧ v ∈ S ∧ h u < h v)) := by
    by_cases he : e ∈ D
    · have data := gate _ he
      by_cases inS : ξ e ∈ S
      · have ys := go.closed _ inS _ data.right data.link
        rcases lt_or_gt_of_ne (go.diff _ inS _ ys data.link) with lt | gt
        · exact ⟨_,_,fun _ => ⟨data,.inr ⟨inS,ys,lt⟩⟩⟩
        exact ⟨_,_,fun _ => ⟨data.rev,.inr ⟨ys,inS,gt⟩⟩⟩
      exact ⟨_,_,fun _ => ⟨data,.inl ⟨inS,fun t =>
        inS (go.closed _ t _ data.left (rev data.link))⟩⟩⟩
    exact ⟨e,e,fun t => False.elim (he t)⟩
  choose u v sorted using sort
  have tasks : Tasks g L H D S h ρ u v := by
    refine ⟨sz,?_,sep.inject gate,?_,fun e he => (sorted _ he).2,?_⟩
    · intro e he
      have ri : ρ e ∈ R := mem_image.mpr ⟨e,he,rfl⟩
      exact ⟨rs ri,go.begins _ ri (rs ri)⟩
    · intro e he
      have G := (sorted e he).1
      exact ⟨G.left,G.right,G.link⟩
    intro e he f hf vs eu ev
    have ge := (sorted e he).1
    have gf := (sorted f hf).1.high
    rw [← eu,← ev] at gf
    exact ge.high.unique gf dis he hf
      (go.noParallel m n sub sol vs ge.left (rev ge.link)).symm
  obtain ⟨b,ok,save⟩ := tasks.paint go m n sub two
  exact ⟨b,ok,fun e he => (sorted e he).1.spare (save e he)⟩

theorem atMostTwo (le : (nb g H e).card ≤ 2) (sz : (L e).card = 3) (c : E → ℕ) :
    Available g L H c e := by
  obtain ⟨t,ht,not⟩ := exists_mem_notMem_of_card_lt_card
    (show ((nb g H e).image c).card < (L e).card by
      exact (card_image_le.trans le).trans_lt (by omega))
  exact ⟨t,ht,fun j hj eq => not (mem_image.mpr ⟨j,hj,eq.symm⟩)⟩

#print axioms Separate.fill
#print axioms atMostTwo

end
end LECC.OmitRows
