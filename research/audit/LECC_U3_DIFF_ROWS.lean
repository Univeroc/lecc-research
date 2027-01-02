import LECC_U3_DIFF_FILL

/-!
# Characterization of the obstruction on a rectangle of near-full lists
-/
noncomputable section
namespace U3DiffPrivate
open Finset
open scoped Classical
namespace Profile
namespace Demand

variable {n d : ℕ} {D L : Lists n} {B N : Finset (Row n)}
    {b r : Row n} {i : Col n} {a : ℕ} {W : Row n → Finset ℕ} {x : Word n}

def palette (D : Lists n) (d : ℕ) (b : Row n) := high (row D b) d

def tiles (D : Lists n) (W : Row n → Finset ℕ) (b : Row n) :=
  (univ : Finset (Col n)).biUnion (fun i => (D (b,i) \ W b).image (Prod.mk i))

theorem tile (t : Col n × ℕ) : t ∈ tiles D W b ↔ t.2 ∈ D (b,t.1) \ W b := by
  rcases t with ⟨i,a⟩
  simp [tiles]

theorem tile_count (D : Lists n) (W : Row n → Finset ℕ) (B : Finset (Row n)) :
    (B.biUnion (tiles D W)).card = total D W B := by
  rcases B.eq_empty_or_nonempty with rfl|ne
  · simp [total,extra]
  have eq : B.biUnion (Tags.all D W 0) =
      (∅ : Finset ℕ).disjSum (B.biUnion (tiles D W)) := by
    ext t
    rcases t with u|⟨j,z⟩
    · simp [Tags.all,Tags.offer]
    change Tags.pair j z ∈ _ ↔ Sum.inr (j,z) ∈ _
    simp [Tags.all,Tags.offer,Tags.newNames,tiles]
  have count := Tags.size_all (L := D) (P := W) (p := 0) ne
  rw [eq,card_disjSum,card_empty,zero_add,zero_add] at count
  exact count

def Enough (D : Lists n) (N : Finset (Row n)) :=
  ∀ B ⊆ N, ∀ W : Row n → Finset ℕ,
    (∀ b ∈ B, (W b).card = n) → B.card ≤ total D W B

def one (D : Lists n) (d : ℕ) (N : Finset (Row n)) :=
  N.filter (fun b => target (row D b) d = 1)

theorem initial (h : Enough D N) (d : ℕ) :
    ∃ f : Row n → Col n × ℕ, Set.InjOn f ↑(one D d N) ∧
    ∀ b ∈ one D d N, (f b).2 ∈ low (row D b) d (f b).1 := by
  let W := palette D d
  have hall (B) (sub : B ⊆ one D d N) : B.card ≤ (B.biUnion (tiles D W)).card := by
    rw [tile_count]
    apply h B (Subset.trans sub (filter_subset _ _)) W
    intro b mb
    have card := (mem_filter.mp (sub mb)).2
    unfold target at card
    split at card
    · unfold gap at card
      change (high (row D b) d).card = n
      omega
    omega
  obtain ⟨f,inj,fit⟩ := sdr _ _ hall
  exact ⟨f,inj,fun b mb => (tile _).mp (fit b mb)⟩

theorem base (h : Enough D N) (maximal : ∀ b ∈ N, target (row D b) d ≤ 1) :
    ∃ p, Family D N p ∧ ∀ b ∈ N, Hold (row D b) d (p b) := by
  obtain ⟨f,inj,fit⟩ := initial h d
  let p : Row n → Paint n := fun b =>
    ⟨if b ∈ one D d N then {(f b).1} else ∅,fun _ => (f b).2⟩
  have dom (b) (i) : i ∈ (p b).dom ↔ b ∈ one D d N ∧ i = (f b).1 := by
    by_cases live : b ∈ one D d N <;> simp [p,live]
  have hold (b) (mb : b ∈ N) : Hold (row D b) d (p b) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i mi j mj _
      exact ((dom b i).mp mi).2.trans ((dom b j).mp mj).2.symm
    · intro i mi
      obtain ⟨live,rfl⟩ := (dom b i).mp mi
      exact fit b live
    by_cases live : b ∈ one D d N
    · simp [p,live,(mem_filter.mp live).2]
    have bound := maximal b mb
    have out : target (row D b) d ≠ 1 := fun eq => live (mem_filter.mpr ⟨mb,eq⟩)
    have eq : target (row D b) d = 0 := by omega
    simp [p,live,eq]
  refine ⟨p,⟨fun b mb => (hold b mb).valid,?_⟩,hold⟩
  intro b _ r _ ne i mi mj same
  obtain ⟨hb,left⟩ := (dom b i).mp mi
  obtain ⟨hr,right⟩ := (dom r i).mp mj
  exact ne (inj hb hr (Prod.ext (left.symm.trans right) same))

#print axioms tile_count
#print axioms initial
#print axioms base


theorem prepaint (wide : 15*d < 2*(n+1)) (small : N.card ≤ d+1)
    (size : ∀ b ∈ N, large (row D b)) (h : Enough D N) :
    ∃ p, Family D N p ∧ ∀ b ∈ N, Hold (row D b) d (p b) := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases done : ∀ b ∈ N, target (row D b) d ≤ 1
    · exact base h done
    push Not at done
    obtain ⟨r,mr,big⟩ := done
    obtain ⟨b,mb,best⟩ := exists_max_image N (fun b => target (row D b) d) ⟨r,mr⟩
    have pos := big.trans_le (best r mr)
    have cap : gap (row D b) d ≤ 3*d := by
      unfold target at pos
      split at pos
      next ok => exact ok
      omega
    have eq : target (row D b) d = gap (row D b) d := ite_eq_left cap
    rw [eq] at pos
    have less : (N.erase b).card ≤ d := by rw [card_erase_of_mem mb]; omega
    have sub := erase_subset b N
    have left : Enough D (N.erase b) := fun B inc => h B (Subset.trans inc sub)
    obtain ⟨p,fam,hold⟩ := ih _ (erase_ssubset mb) (by omega)
      (fun j mj => size j (sub mj)) left
    have cost := total_ban (p := p) less (t := gap (row D b) d) (by
      intro j mj
      rw [(hold j mj).2,← eq]
      exact best j (sub mj))
    obtain ⟨w,ok,count⟩ := reserve wide (size b mb) pos cap cost
    have here : Hold (row D b) d w :=
      ⟨⟨ok.1,fun i mi => (mem_sdiff.mp (ok.2 i mi)).1⟩,count.trans eq.symm⟩
    have next := fam.add (notMem_erase b N) here.valid (fun i mi => (mem_sdiff.mp (ok.2 i mi)).2)
    rw [insert_erase mb] at next
    refine ⟨_,next,?_⟩
    intro j mj
    by_cases same : j = b
    · subst j
      simpa [update] using here
    simp only [update,ite_eq_right same]
    exact hold j (mem_erase.mpr ⟨same,mj⟩)

def Solved (D : Lists n) (N : Finset (Row n)) :=
  ∃ p, Family D N p ∧ ∀ b ∈ N, (p b).dom = univ

theorem solve (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : N.card ≤ d+1) (size : ∀ b ∈ N, large (row D b)) (h : Enough D N) :
    Solved D N := by
  obtain ⟨p,fam,hold⟩ := prepaint wide small size h
  exact complete wide positive small size N Subset.rfl fam hold
    (fun _ m out => (out m).elim)

theorem necessary (h : Solved D N) : Enough D N := by
  obtain ⟨p,fam,full⟩ := h
  intro B sub W size
  have each (b : B) : ∃ i ∈ (p b).dom, (p b).val i ∉ W b := by
    by_contra! no
    have cap : ink (p b) ⊆ W b := by
      intro z mz
      obtain ⟨i,mi,rfl⟩ := mem_image.mp mz
      exact no i mi
    have le := card_le_card cap
    unfold ink at le
    rw [card_image_of_injOn (fam.valid _ (sub b.property)).1,full _ (sub b.property),
      card_univ,Fintype.card_fin,size _ b.property] at le
    omega
  choose pos defined out using each
  let g : ↥B → Col n × ℕ := fun b => (pos b,(p b).val (pos b))
  have inj : Function.Injective g := by
    intro b r same
    obtain ⟨eq,agree⟩ := Prod.mk.inj same
    apply Subtype.ext
    by_contra ne
    have mr := defined r
    rw [← eq] at mr agree
    exact fam.apart b (sub b.property) r (sub r.property) ne _ (defined b) mr agree
  have hit : univ.image g ⊆ B.biUnion (tiles D W) := by
    intro t mt
    obtain ⟨b,_,rfl⟩ := mem_image.mp mt
    exact mem_biUnion.mpr ⟨b,b.property,(tile _).mpr (mem_sdiff.mpr
      ⟨(fam.valid _ (sub b.property)).2 _ (defined b),out b⟩)⟩
  have le := card_le_card hit
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,tile_count] at le
  exact le

theorem characterization (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : N.card ≤ d+1) (size : ∀ b ∈ N, large (row D b)) :
    Solved D N ↔ Enough D N := ⟨necessary,solve wide positive small size⟩

#print axioms prepaint
#print axioms solve
#print axioms necessary
#print axioms characterization


theorem as_accept (h : Solved (Residue L x) N) : Frequency.Accept L x N := by
  obtain ⟨p,fam,full⟩ := h
  have all (b) (mb : b ∈ N) (i : Col n) : i ∈ (p b).dom := by rw [full b mb]; simp
  refine ⟨fun e => (p e.1).val e.2,?_,?_,?_⟩
  · intro b mb i
    exact (fam.valid b mb).2 i (all b mb i)
  · intro b mb i j eq
    exact (fam.valid b mb).1 (all b mb i) (all b mb j) eq
  intro i b mb r mr eq
  by_contra ne
  exact fam.apart b mb r mr ne i (all b mb i) (all r mr i) eq

theorem cost_eq (L : Lists n) (x : Word n) (B : Finset (Row n)) (W : Row n → Finset ℕ) :
    Normalize.fee L B W x = total (Residue L x) W B := by
  apply sum_congr rfl
  intro i _
  congr 1
  ext a
  simp [Normalize.sets,extra,Residue]
  grind

theorem raw (size : Normalize.lengths L) (wide : 15*d < 2*(n+1)) (positive : 1 ≤ d)
    (small : N.card ≤ d+1) : Normalize.Raw L N := by
  intro x bad
  have minSize (b) (_ : b ∈ N) : large (row (Residue L x) b) :=
    fun i => erase_lower (size (b,i)) _
  have no : ¬ Enough (Residue L x) N :=
    fun yes => bad (as_accept (solve wide positive small minSize yes))
  unfold Enough at no
  push Not at no
  obtain ⟨B,sub,W,sz,less⟩ := no
  exact ⟨B,sub,card_pos.mp ((Nat.zero_le _).trans_lt less),W,sz,
    lt_of_eq_of_lt (cost_eq L x B W) less⟩

/-- One fixed set of marks for every query, with no assumption on the lists
besides their sizes. Here k = n+1 and the number of rows is N.card. -/
theorem localRule (size : Normalize.lengths L)
    (two : 2 ≤ N.card) (wide : 15*(N.card-1) < 2*(n+1)) :
    ∃ E m, Local L N E m := by
  have cert := raw size wide (by omega) (N := N) (by omega)
  exact Normalize.localRule size (by unfold Normalize.wide; omega) cert

theorem leaf (size : Normalize.lengths L) (k : 8 ≤ n+1)
    (wide : 15*(N.card-1) < 2*(n+1)) : Blocks L N := by
  have cert := raw size (d := max 1 (N.card-1)) (by omega) (by omega) (N := N) (by omega)
  exact Normalize.leaf size (by unfold Normalize.wide; omega) cert

#print axioms cost_eq
#print axioms raw
#print axioms localRule
#print axioms leaf

end Demand
end Profile
end U3DiffPrivate
end
