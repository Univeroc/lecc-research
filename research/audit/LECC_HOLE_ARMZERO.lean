import LECC_HOLE_ARMRESERVE

/-! # The path from one held edge to the other visits the centre -/

open Finset
open scoped Classical
namespace LECC.Splice
noncomputable section

variable {E U V : Type} {l : E → U} {r : E → V} {T D S H J O G F N M : Finset E}
  {i j k m n e f g h : E} {P : E → Finset ℕ} {c : E → ℕ} {p q s a b t : ℕ}
  {X Y Z W : V} {u : U} {C C' : Finset ℕ}
variable {A B L : Finset U} {x y v : U}
variable {K I J' : Finset E} {w : U} {α β γ : ℕ}
variable {H₁ H₂ : Finset V} {R R' : Prop}
variable {H₀ : Finset V} {Q : U → Prop}
variable {J₀ : U → Finset ℕ} {c' : E → ℕ}


theorem Reserve.lowRight (a' : Reserve l r G N Q H₀)
    (hv : X ∈ G.image r) (n : X ∉ H₀) :
    (pile r (G \ N) X).card = 2 := by
  have eq := pileSubCount r X a'.sub
  rw [a'.right _ hv,ite_eq_right n,a'.shape.right _ hv] at eq
  omega

theorem Reserve.highRight (a' : Reserve l r G N Q H₀) (n : X ∈ H₀) :
    pile r (G \ N) X = pile r G X := by
  ext e
  simp only [atPile,mem_sdiff]
  exact ⟨fun ⟨⟨h,_⟩,eq⟩ => ⟨h,eq⟩,
    fun ⟨h,eq⟩ => ⟨⟨h,fun ne => a'.off ne (eq.symm ▸ n)⟩,eq⟩⟩

theorem Reserve.zero (a' : Reserve l r G N Q ∅) :
    Mesh l r (spare l G N) (held l G N) := by
  refine ⟨a'.holdSub,a'.twice,?_⟩
  rw [freeRest]
  exact fun _ h => a'.lowRight (inImage r (mem_sdiff.mp h).1) (notMem_empty _)

theorem Reserve.yes (a' : Reserve l r G N Q H₀) (hi : i ∈ held l G N) :
    Q (l i) := by
  obtain ⟨ni,ti⟩ := heldMem.mp hi
  exact (a'.asked ni).resolve_left (fun t => coreNotTip t ti)

theorem Plan.crosses (a' : Plan l r G N u Q ∅)
    (path : Part l r (spare l G N) (held l G N) S i j) : ∃ e ∈ S, l e = u := by
  obtain ⟨I,sub,il,ir⟩ := a'.stripe
  by_contra no
  have off (i) (hi : i ∈ S) : l i ≠ u := fun iu => no ⟨i,hi,iu⟩
  have is : I ⊆ spare l G N := fun _ h =>
    spareMem.mpr ⟨(mem_sdiff.mp (sub h)).1,.inl (mem_sdiff.mp (sub h)).2⟩
  have left : Alternates l S I := by
    intro e f he hf ne eq
    have eh := path.sub he
    exact splitTwo l is eh (path.sub hf) ne eq (a'.reserve.twice eh)
      (by rw [il _ (inImage l (spareMem.mp eh).1),ite_eq_right (off e he)])
  have right : Alternates r (S \ {i,j}) I := by
    intro e f he hf ne eq
    have mem := path.inner
    rw [freeRest] at mem
    have gv := inImage r (mem_sdiff.mp (mem he)).1
    exact splitTwo r sub (mem he) (mem hf) ne eq (a'.reserve.lowRight gv (notMem_empty _)) (ir _ gv)
  have out (e) (he : e ∈ held l G N) : e ∉ I :=
    fun m => (mem_sdiff.mp (sub m)).2 (heldMem.mp he).1
  exact out i path.first ((path.line.opposite left right).mpr (out j path.last))

theorem Plan.noneHigh (a' : Plan l r G N u Q ∅)
    (w : Labels l G P) (eq : held l G N = {i,j}) (ha : a ∈ P i) (hb : a ∈ P j)
    (test : ∀ t ∈ P i, t ∈ P j → t ≠ a → ∀ e ∈ G, l e = u → t ∉ P e) :
    Realize l r P (spare l G N) i j a a := by
  have z := a'.reserve.zero
  rw [eq] at z
  have lab := w.sub (show spare l G N ⊆ G from filter_subset ..)
  obtain ⟨S,p,join⟩ := z.two lab
  apply join
  apply p.paint lab ha hb
  intro t ht
  by_contra n
  have ta := (not_or.mp n).1
  have ti : t ∈ P i := (p.link lab).ma ht
  have tj : t ∈ P j := (p.link lab).mb ht
  obtain ⟨e,he,eu⟩ := a'.crosses (S := S) (i := i) (j := j) (by rwa [eq])
  have te := (passes.mp ht).2 e he
  exact test t ti tj ta e (spareMem.mp (p.sub he)).1 eu te

#print axioms Plan.crosses
#print axioms Plan.noneHigh

end
end LECC.Splice

