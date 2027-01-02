import LECC_HOLE_JOINTREE

/-! # Reading the signal and the true port colours from the same solution -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

open LECC.General
variable {V E U W D I : Type} {l : E → U} {r : E → V} {g : D → Sym2 W} {o : I → W}
  {c s : E → ℕ} {x y : I → ℕ} {w : I → U} {P : U → Finset ℕ} {u : U}
  {a p q : ℕ} {G : Finset E}


namespace Tree

variable {L : I → Finset ℕ} {Q : Finset ℕ} {d : Edge I → ℕ}

theorem read [Fintype I] (ok : LECC.Ports.Fits (net I) (spoke I) x d)
    (listed : ∀ e, d e ∈ list L Q e) (length : ∀ i, (L i).card = 3) :
    Function.Injective (fun i => d (i,0)) ∧ (∀ i, d (i,0) ∈ Q) ∧
      ∀ i, x i ∈ L i → d (i,0) ∈ L i → x i = d (i,0) := by
  obtain ⟨al,ar⟩ := bipProper.mp ok.1
  constructor
  · intro i j eq
    exact congrArg Prod.fst (al (mem_univ (i,0)) (mem_univ (j,0)) rfl eq)
  refine ⟨fun i => listed (i,0),?_⟩
  intro i hx hy
  have sep (j k : Fin 3) (ne : j ≠ k) : d (i,j) ≠ d (i,k) :=
    fun eq => ne (congrArg Prod.snd (ar (mem_univ (i,j)) (mem_univ (i,k)) rfl eq))
  have a : d (i,1) ∈ L i := listed (i,1)
  have b : d (i,2) ∈ L i := listed (i,2)
  have dl : L i = {d (i,0),d (i,1),d (i,2)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨hy,insert_subset_iff.mpr ⟨a,singleton_subset_iff.mpr b⟩⟩) ?_
    rw [length,card_insert_of_notMem (by simp [sep 0 1 (by decide),sep 0 2 (by decide)]),
      card_pair (sep 1 2 (by decide))]
  have x1 := ok.2.2 i (i,1) (by simp [spoke,boundary,net,bip,left])
  have x2 := ok.2.2 i (i,2) (by simp [spoke,boundary,net,bip,left])
  rw [dl,mem_insert,mem_insert,mem_singleton] at hx
  exact hx.resolve_right (not_or.mpr ⟨x1,x2⟩)

theorem lift [Fintype E] (z : Shape l r univ) (h : Universal l r univ u)
    (hu : u ∈ univ.image l) (three : ∀ v ∈ univ.image l, a ∈ P v ∧ (P v).card = 3)
    {x : tips l univ → ℕ} {d : Edge (tips l univ) → ℕ}
    (ok : LECC.Ports.Fits (net (tips l univ)) (spoke (tips l univ)) x d)
    (listed : ∀ e, d e ∈ list (fun i => P i.val) (P u) e) :
    ∃ c, LECC.Ports.Fits (bip l r) (boundary (fun i : tips l univ => i.val)) x c ∧
      ∀ e, c e ∈ P (l e) := by
  have sig : Signal l univ P u x (fun i => d (i,0)) :=
    read ok listed (fun i => (three _ (tipMem.mp i.property).1).2)
  obtain ⟨c,hc,hx⟩ := h.avoid z hu three sig
  exact ⟨c,fit Subtype.val_injective hc.left hc.plain (fun i e => hx i e (mem_univ e)),
    fun e => hc.listed (mem_univ e)⟩

end Tree

#print axioms Tree.read
#print axioms Tree.lift

end
end LECC.Splice

