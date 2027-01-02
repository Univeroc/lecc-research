import LECC_HOLE_PADEXTEND

/-! # The boundary theorem on arbitrary external colours -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {x v w : U} {L₀ J₀ : U → Finset ℕ} {α : U → ℕ}
  {x₀ y₀ : tips l G → ℕ}


theorem twoAvailable (h : C.card = 3) (x y : ℕ) (rule : x ∈ C → y ∈ C → x = y) :
    ∃ D : Finset ℕ, D.card = 2 ∧ D ⊆ C ∧ x ∉ D ∧ y ∉ D := by
  by_cases hx : x ∈ C
  · refine ⟨C.erase x,by rw [card_erase_of_mem hx,h],erase_subset ..,notMem_erase _ _,?_⟩
    intro he
    obtain ⟨ne,hy⟩ := mem_erase.mp he
    exact ne (rule hx hy).symm
  by_cases hy : y ∈ C
  · exact ⟨C.erase y,by rw [card_erase_of_mem hy,h],erase_subset ..,
      fun t => hx (mem_erase.mp t).2,notMem_erase _ _⟩
  obtain ⟨D,sub,eq⟩ := exists_subset_card_eq (show 2 ≤ C.card by omega)
  exact ⟨D,eq,sub,fun t => hx (sub t),fun t => hy (sub t)⟩

def Signal (l : E → U) (G : Finset E) (L : U → Finset ℕ) (u : U)
    (x y : tips l G → ℕ) :=
  Function.Injective y ∧ (∀ i, y i ∈ L u) ∧
  (∀ i, x i ∈ L i.val → y i ∈ L i.val → x i = y i)

def Avoid (l : E → U) (r : E → V) (G : Finset E) (L : U → Finset ℕ)
    (x : tips l G → ℕ) (c : E → ℕ) :=
  Ink l r (fun e => L (l e)) G ∅ c ∧ ∀ i : tips l G, ∀ e ∈ G, l e = i.val → x i ≠ c e

theorem Universal.avoid (z : Shape l r G) (h : Universal l r G u)
    (hu : u ∈ G.image l) (three : ∀ v ∈ G.image l, a ∈ L₀ v ∧ (L₀ v).card = 3)
    (sig : Signal l G L₀ u x₀ y₀) : ∃ c, Avoid l r G L₀ x₀ c := by
  have pick (i : tips l G) := twoAvailable (three _ (tipMem.mp i.property).1).2
    (x₀ i) (y₀ i) (sig.2.2 i)
  choose J two sub nx ny using pick
  let A v := if hv : v ∈ tips l G then J ⟨v,hv⟩ else L₀ v
  have hit (i : tips l G) : A i.val = J i := dite_eq_left i.property
  have opt (v) (hv : v ∈ tips l G) : (A v).card = 2 ∧ A v ⊆ L₀ v := by
    rw [hit ⟨v,hv⟩]
    exact ⟨two _,sub _⟩
  have image : univ.image y₀ = L₀ u := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact sig.2.1 i
    rw [card_image_of_injective _ sig.1,card_univ,Fintype.card_coe,z.three,(three _ hu).2]
  obtain ⟨i,_,ia⟩ := mem_image.mp (show a ∈ univ.image y₀ by rw [image]; exact (three _ hu).1)
  obtain ⟨v,w,t⟩ := Trio.around z.three i.property
  let j : tips l G := ⟨v,t.second⟩
  let k : tips l G := ⟨w,t.third⟩
  have sep : Sep a (y₀ j) (y₀ k) := by
    rw [← ia]
    exact ⟨fun e => t.ij (congrArg Subtype.val (sig.1 e)),
      fun e => t.ik (congrArg Subtype.val (sig.1 e)),
      fun e => t.jk (congrArg Subtype.val (sig.1 e))⟩
  have root : L₀ u = {a,y₀ j,y₀ k} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨(three _ hu).1,insert_subset_iff.mpr ⟨sig.2.1 j,singleton_subset_iff.mpr (sig.2.1 k)⟩⟩
    rw [card_insert_of_notMem (by simp [sep.1,sep.2.1]),card_pair sep.2.2,(three _ hu).2]
  obtain ⟨c,ok⟩ := h L₀ A a _ _ i.val v w three opt t sep root (by rw [hit i,← ia]; exact ny i)
    (by rw [hit j]; exact ny j) (by rw [hit k]; exact ny k)
  refine ⟨c,⟨?_,ok.left,ok.right⟩,?_⟩
  · intro e he
    have m := ok.listed he
    split at m
    · exact (opt _ (by assumption)).2 m
    exact m
  intro s e he eq cc
  have m := ok.listed he
  rw [eq,ite_eq_left s.property,hit s,← cc] at m
  exact nx s m

theorem Shape.boundary (z : Shape l r G) :
    ∃ u ∈ G.image l, ∀ (L : U → Finset ℕ) (a : ℕ),
      (∀ v ∈ G.image l, a ∈ L v ∧ (L v).card = 3) →
      ∀ x y, Signal l G L u x y → ∃ c, Avoid l r G L x c := by
  obtain ⟨u,hu,h⟩ := z.universal
  exact ⟨u,hu,fun _ _ three _ _ => h.avoid z hu three⟩

#print axioms Shape.boundary

end
end LECC.Splice

