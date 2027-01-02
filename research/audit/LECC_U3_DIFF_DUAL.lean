import LECC_U3_DIFF_PROFILE
import Mathlib.Data.Finset.Sum

/-!
# Closed subsets for counting labels, and a matching with required targets
-/
noncomputable section
namespace U3DiffPrivate

open Finset
open scoped Classical
namespace Profile
namespace Dual

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {U : Finset α} {F : Finset β} {g : α → γ} {Z : α → Finset γ} {M : α → Finset β}

def Closed (g : α → γ) (Z : α → Finset γ) (S : Finset α) :=
  S.Nonempty ∧ ∀ b ∈ S, Z b ⊆ S.image g

theorem intersection {S T : Finset α}
    (inj : Set.InjOn g ↑U) (subS : S ⊆ U) (subT : T ⊆ U)
    (s : Closed g Z S) (t : Closed g Z T) (ne : (S ∩ T).Nonempty) :
    Closed g Z (S ∩ T) := by
  refine ⟨ne,?_⟩
  intro b mb z mz
  obtain ⟨ms,mt⟩ := mem_inter.mp mb
  obtain ⟨v,mv,ev⟩ := mem_image.mp (s.2 b ms mz)
  obtain ⟨w,mw,ew⟩ := mem_image.mp (t.2 b mt mz)
  have eq : v = w := inj (subS mv) (subT mw) (ev.trans ew.symm)
  subst w
  exact mem_image.mpr ⟨v,mem_inter.mpr ⟨mv,mw⟩,ev⟩

theorem label_count (inj : Set.InjOn g ↑U)
    (size : ∀ b ∈ U, (M b).card ≤ (Z b).card)
    (supply : ∀ a ∈ F, ∃ S ⊆ U, Closed g Z S ∧ ∀ b ∈ S, a ∈ M b) :
    F.card ≤ U.card := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    rcases F.eq_empty_or_nonempty with rfl|⟨a,ma⟩
    · simp
    let H := U.powerset.filter (Closed g Z)
    obtain ⟨S,sub,good,_⟩ := supply a ma
    have ne : H.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sub,good⟩⟩
    obtain ⟨C,mc,least⟩ := exists_min_image H card ne
    obtain ⟨incl,closed⟩ := mem_filter.mp mc
    have inc := mem_powerset.mp incl
    obtain ⟨b,mb⟩ := closed.1
    have cap := (size b (inc mb)).trans ((card_le_card (closed.2 b mb)).trans card_image_le)
    have down : U \ C ⊂ U :=
      ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (inc mb))).2 mb⟩
    have less : (F \ M b).card ≤ (U \ C).card := by
      apply ih _ down (F := F \ M b) (fun _ mv _ mw => inj
        (mem_sdiff.mp mv).1 (mem_sdiff.mp mw).1)
        (fun r mr => size r (mem_sdiff.mp mr).1)
      intro z mz
      obtain ⟨hit,out⟩ := mem_sdiff.mp mz
      obtain ⟨T,ss,ok,gives⟩ := supply z hit
      refine ⟨T,?_,ok,gives⟩
      intro r mr
      refine mem_sdiff.mpr ⟨ss mr,?_⟩
      intro inside
      have both := intersection inj inc ss closed ok ⟨r,mem_inter.mpr ⟨inside,mr⟩⟩
      have fit : C ∩ T ∈ H := mem_filter.mpr
        ⟨mem_powerset.mpr (Subset.trans inter_subset_left inc),both⟩
      have eq := eq_of_subset_of_card_le inter_subset_left (least _ fit)
      have m : b ∈ C ∩ T := by rwa [eq]
      exact out (gives b (mem_inter.mp m).2)
    have bound := card_le_card_sdiff_add_card (s := F) (t := M b)
    have eql := card_sdiff_add_card_eq_card inc
    omega

#print axioms label_count


/-- A family of required right vertices satisfies the dual Hall inequality. -/
def Scarce (Q : α → Finset γ) (U : Finset α) :=
  ∀ S ⊆ U, (U.biUnion Q \ S.biUnion Q).card ≤ (U \ S).card

variable {Q : α → Finset γ}

theorem Scarce.grow {S : Finset α} (h : Scarce Q U) :
    ((U ∪ S).biUnion Q).card + S.card ≤ (S.biUnion Q).card + (U ∪ S).card := by
  have le := h (U ∩ S) inter_subset_left
  have inc : (U ∪ S).biUnion Q \ S.biUnion Q ⊆ U.biUnion Q \ (U ∩ S).biUnion Q := by
    intro z mz
    obtain ⟨old,out⟩ := mem_sdiff.mp mz
    obtain ⟨b,mb,hit⟩ := mem_biUnion.mp old
    have mu := (mem_union.mp mb).resolve_right (fun ms => out (mem_biUnion.mpr ⟨b,ms,hit⟩))
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,mu,hit⟩,fun inside =>
      out (biUnion_subset_biUnion_of_subset_left Q inter_subset_right inside)⟩
  have step := (card_le_card inc).trans le
  have eq := card_sdiff_add_card_eq_card
    (biUnion_subset_biUnion_of_subset_left Q (show S ⊆ U ∪ S from subset_union_right))
  have eq2 := card_sdiff_add_card_eq_card (show U ∩ S ⊆ U from inter_subset_left)
  have eq3 := card_union_add_card_inter U S
  omega

theorem Scarce.merge {V : Finset α} (l : Scarce Q U) (r : Scarce Q V) : Scarce Q (U ∪ V) := by
  intro S sub
  have h1 := l.grow (S := S)
  have h2 := r.grow (S := U ∪ S)
  have same : V ∪ (U ∪ S) = U ∪ V := by
    rw [← union_assoc,union_comm V U,union_eq_left.mpr sub]
  rw [same] at h2
  have e1 := card_sdiff_add_card_eq_card sub
  have e2 := card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left Q sub)
  omega

theorem Scarce.unions (D : Finset (Finset α)) (h : ∀ B ∈ D, Scarce Q B) : Scarce Q (D.biUnion id) := by
  induction D using Finset.induction_on with
  | empty => simp [Scarce]
  | @insert B D fresh ih =>
    have a := h B (mem_insert_self _ _)
    have b := ih (fun J inJ => h J (mem_insert_of_mem inJ))
    rw [biUnion_insert]
    exact a.merge b

theorem Scarce.dual (h : Scarce Q U) (inc : ∀ b ∈ U, Q b ⊆ Z b)
    {S : Finset α} (sub : S ⊆ U) :
    (U.biUnion Z).card + S.card ≤
      U.card + (S.biUnion Z ∪ (U.biUnion Z \ U.biUnion Q)).card := by
  have bound : U.biUnion Z \ (S.biUnion Z ∪ (U.biUnion Z \ U.biUnion Q)) ⊆
      U.biUnion Q \ S.biUnion Q := by
    intro z mz
    obtain ⟨inside,out⟩ := mem_sdiff.mp mz
    have req : z ∈ U.biUnion Q := by
      by_contra missing
      exact out (mem_union.mpr (.inr (mem_sdiff.mpr ⟨inside,missing⟩)))
    refine mem_sdiff.mpr ⟨req,?_⟩
    intro hit
    obtain ⟨b,mb,there⟩ := mem_biUnion.mp hit
    exact out (mem_union.mpr (.inl (mem_biUnion.mpr ⟨b,mb,inc b (sub mb) there⟩)))
  have le := (card_le_card bound).trans (h S sub)
  have cap := card_le_card_sdiff_add_card (s := U.biUnion Z)
    (t := S.biUnion Z ∪ (U.biUnion Z \ U.biUnion Q))
  have eql := card_sdiff_add_card_eq_card sub
  omega

#print axioms Scarce.unions
#print axioms Scarce.dual


theorem realize [Inhabited γ] (h : Scarce Q U)
    (inc : ∀ b ∈ U, Q b ⊆ Z b)
    (hall : ∀ S ⊆ U, S.card ≤ (S.biUnion Z).card) :
    ∃ g : α → γ, Set.InjOn g ↑U ∧ (∀ b ∈ U, g b ∈ Z b) ∧ U.biUnion Q ⊆ U.image g := by
  let d := (U.biUnion Z).card - U.card
  let D := U.biUnion Z \ U.biUnion Q
  let T : (↥U ⊕ Fin d) → Finset γ := Sum.elim (fun b => Z b.val) (fun _ => D)
  have full : U.card + d = (U.biUnion Z).card := by
    have := hall U Subset.rfl
    unfold d
    omega
  have cover : ∀ X : Finset (↥U ⊕ Fin d), X.card ≤ (X.biUnion T).card := by
    intro X
    let S := X.toLeft.image Subtype.val
    have sub : S ⊆ U := by
      intro b mb
      obtain ⟨c,_,rfl⟩ := mem_image.mp mb
      exact c.property
    have count : S.card + X.toRight.card = X.card := by
      rw [show S.card = X.toLeft.card from card_image_of_injective _ Subtype.val_injective]
      exact card_toLeft_add_card_toRight
    have left : S.biUnion Z ⊆ X.biUnion T := by
      intro z hit
      obtain ⟨b,mb,there⟩ := mem_biUnion.mp hit
      obtain ⟨c,mc,rfl⟩ := mem_image.mp mb
      exact mem_biUnion.mpr ⟨.inl c,mem_toLeft.mp mc,there⟩
    rcases X.toRight.eq_empty_or_nonempty with none|⟨r,mr⟩
    · have := (hall S sub).trans (card_le_card left)
      rw [none,card_empty] at count
      omega
    have right : D ⊆ X.biUnion T := fun _ hit =>
      mem_biUnion.mpr ⟨.inr r,mem_toRight.mp mr,hit⟩
    have le := h.dual inc sub
    have cap := card_le_card (union_subset left right)
    have lim : X.toRight.card ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin _)
    unfold D at cap
    omega
  obtain ⟨f,inj,fit⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp cover
  have onto : univ.image f = U.biUnion Z := by
    apply eq_of_subset_of_card_le
    · intro z mz
      obtain ⟨r,_,rfl⟩ := mem_image.mp mz
      cases r with
      | inl b => exact mem_biUnion.mpr ⟨b,b.property,fit (.inl b)⟩
      | inr j => exact (mem_sdiff.mp (show f (.inr j) ∈ D from fit _)).1
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
    exact full.ge
  let g : α → γ := fun b => if m : b ∈ U then f (.inl ⟨b,m⟩) else default
  have onU (b) (mb : b ∈ U) : g b = f (.inl ⟨b,mb⟩) := by simp [g,mb]
  refine ⟨g,?_,?_,?_⟩
  · intro b mb r mr eq
    rw [onU b mb,onU r mr] at eq
    exact congrArg Subtype.val (Sum.inl.inj (inj eq))
  · intro b mb
    rw [onU b mb]
    exact fit (.inl ⟨b,mb⟩)
  intro z mz
  have haveZ : z ∈ U.biUnion Z := by
    obtain ⟨b,mb,hit⟩ := mem_biUnion.mp mz
    exact mem_biUnion.mpr ⟨b,mb,inc b mb hit⟩
  rw [← onto] at haveZ
  obtain ⟨r,_,rfl⟩ := mem_image.mp haveZ
  cases r with
  | inl b => exact mem_image.mpr ⟨b,b.property,onU b b.property⟩
  | inr j => exact ((mem_sdiff.mp (show f (.inr j) ∈ D from fit _)).2 mz).elim

#print axioms realize

end Dual
end Profile
end U3DiffPrivate
end
