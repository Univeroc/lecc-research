import LECC_U3_DIFF_PRIVATE

/-!
# One weak list bound in a bipartite grid

The first requested color is guaranteed somewhere on its specified row.
If the edge with zero initial margin survives, a second specified row
incidence can repair the margin before ordinary stable painting resumes.
-/
noncomputable section
namespace U3DiffPrivate

open Finset U3DiffOverlap
open scoped Classical

namespace Reserve

variable {E B I : Type} (G : Grid E B I)

def Highest (S : Finset E) (L : E → Finset ℕ) (a : E) (θ : ℕ) : Prop :=
  ∀ e ∈ S, θ ∈ L e → G.col e = G.col a → G.num e ≤ G.num a

def Weak (S : Finset E) (L : E → Finset ℕ) (d : E) : Prop :=
  ∀ e ∈ S, (fav G S e).card ≤ (L e).card ∧
    (e ≠ d → (fav G S e).card < (L e).card)

def Witness (S : Finset E) (L : E → Finset ℕ) (d a : E) (θ : ℕ) : Prop :=
  a ∈ S ∧ θ ∈ L a ∧ θ ∉ L d ∧ Highest G S L a θ ∧
    G.row a = G.row d ∧ G.num a < G.num d

variable {S M : Finset E} {L : E → Finset ℕ} {θ : ℕ} {a d : E}

theorem cover (hit : a ∈ S) (name : θ ∈ L a)
    (best : Highest G S L a θ)
    (stable : G.Stable (S.filter (fun e => θ ∈ L e)) M) :
    ∃ f ∈ M, G.row f = G.row a ∧ G.num f ≤ G.num a := by
  by_cases am : a ∈ M
  · exact ⟨a,am,rfl,le_rfl⟩
  obtain ⟨f,fm,k⟩ := stable.covers a (mem_filter.mpr ⟨hit,name⟩) am
  rcases k with h|h
  · exact ⟨f,fm,h.1,h.2.le⟩
  have sub := mem_filter.mp (stable.sub fm)
  exact (not_lt_of_ge (best _ sub.1 sub.2 h.1) h.2).elim

theorem weak_drop (stable : G.Stable (S.filter (fun e => θ ∈ L e)) M)
    (m : Weak G S L d) :
    Weak G (S \ M) (fun e => (L e).erase θ) d := by
  intro e me
  obtain ⟨ms,out⟩ := mem_sdiff.mp me
  have sub : fav G (S \ M) e ⊆ fav G S e := by
    intro f hf
    obtain ⟨h,g⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,g⟩
  obtain ⟨ge,lt⟩ := m e ms
  dsimp only
  by_cases name : θ ∈ L e
  · obtain ⟨f,fm,mf⟩ := stable.covers e (mem_filter.mpr ⟨ms,name⟩) out
    have le : fav G (S \ M) e ⊂ fav G S e := by
      refine ⟨sub,?_⟩
      intro rev
      have x := rev (mem_filter.mpr ⟨(mem_filter.mp (stable.sub fm)).1,mf⟩)
      exact (mem_sdiff.mp (mem_filter.mp x).1).2 fm
    rw [card_erase_of_mem name]
    have strict := card_lt_card le
    exact ⟨by omega,fun ne => by have := lt ne; omega⟩
  rw [erase_eq_of_notMem name]
  exact ⟨(card_le_card sub).trans ge,fun ne => (card_le_card sub).trans_lt (lt ne)⟩

theorem repair (stable : G.Stable (S.filter (fun e => θ ∈ L e)) M)
    (m : Weak G S L d) (avoid : θ ∉ L d)
    (saved : ∃ f ∈ M, G.Better f d) :
    Room G (S \ M) (fun e => (L e).erase θ) := by
  intro e me
  by_cases ne : e ≠ d
  · exact (weak_drop G stable m _ me).2 ne
  obtain rfl := not_ne_iff.mp ne
  obtain ⟨f,fm,better⟩ := saved
  have s : fav G (S \ M) e ⊂ fav G S e := by
    constructor
    · intro r mr
      obtain ⟨mm,good⟩ := mem_filter.mp mr
      exact mem_filter.mpr ⟨(mem_sdiff.mp mm).1,good⟩
    intro rev
    have x := rev (mem_filter.mpr ⟨(mem_filter.mp (stable.sub fm)).1,better⟩)
    exact (mem_sdiff.mp (mem_filter.mp x).1).2 fm
  dsimp only
  rw [erase_eq_of_notMem avoid]
  exact (card_lt_card s).trans_le (m e (mem_sdiff.mp me).1).1

theorem complete (sub : S ⊆ G.edges) (room : Room G S L) : ∃ w, Fits G S L w := by
  rcases S.eq_empty_or_nonempty with rfl|⟨e,h⟩
  · exact ⟨0,by simp [Fits]⟩
  obtain ⟨x,m⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (room e h))
  obtain ⟨w,fit,_⟩ := request_aux G S sub L room x e h m
  exact ⟨w,fit⟩

theorem join (stable : G.Stable (S.filter (fun e => θ ∈ L e)) M)
    (rest : ∃ w, Fits G (S \ M) (fun e => (L e).erase θ) w) :
    ∃ w, Fits G S L w ∧ ∀ e ∈ M, w e = θ := by
  obtain ⟨w,ok⟩ := rest
  let f := fun e => if e ∈ M then θ else w e
  have off (e) (ms : e ∈ S) (no : e ∉ M) : w e ≠ θ ∧ w e ∈ L e :=
    mem_erase.mp (ok.1 e (mem_sdiff.mpr ⟨ms,no⟩))
  refine ⟨f,⟨?_,?_⟩,fun e m => by simp [f,m]⟩
  · intro e me
    unfold f
    split
    next h => exact (mem_filter.mp (stable.sub h)).2
    next h => exact (off _ me h).2
  intro e me b mb meet eq
  unfold f at eq
  split at eq <;> split at eq
  · exact stable.matching _ (by assumption) _ (by assumption) meet
  · exact ((off b mb (by assumption)).1 eq.symm).elim
  · exact ((off e me (by assumption)).1 eq).elim
  · exact ok.2 e (mem_sdiff.mpr ⟨me,by assumption⟩)
      b (mem_sdiff.mpr ⟨mb,by assumption⟩) meet eq


theorem one (sub : S ⊆ G.edges) (m : Weak G S L d)
    (wit : Witness G S L d a θ) :
    ∃ w, Fits G S L w ∧ ∃ f ∈ S, G.row f = G.row a ∧ w f = θ := by
  obtain ⟨ma,hit,avoid,top,row,lower⟩ := wit
  obtain ⟨M,st⟩ := G.stable (S.filter (fun e => θ ∈ L e)) ((filter_subset _ _).trans sub)
  obtain ⟨f,fm,fr,fl⟩ := cover G ma hit top st
  have better : G.Better f d := .inl ⟨fr.trans row,fl.trans_lt lower⟩
  have ok := repair G st m avoid ⟨f,fm,better⟩
  obtain ⟨w,fit,fill⟩ := join G st (complete G (sdiff_subset.trans sub) ok)
  exact ⟨w,fit,f,(mem_filter.mp (st.sub fm)).1,fr,fill f fm⟩

theorem ask (sub : S ⊆ G.edges) (room : Room G S L)
    (hit : a ∈ S) (name : θ ∈ L a) (top : Highest G S L a θ) :
    ∃ w, Fits G S L w ∧ ∃ f ∈ S, G.row f = G.row a ∧ w f = θ := by
  obtain ⟨M,st⟩ := G.stable (S.filter (fun e => θ ∈ L e)) ((filter_subset _ _).trans sub)
  obtain ⟨f,fm,fr,_⟩ := cover G hit name top st
  have ok := shrink_room G S L room θ M st
  obtain ⟨w,fit,fill⟩ := join G st (complete G (sdiff_subset.trans sub) ok)
  exact ⟨w,fit,f,(mem_filter.mp (st.sub fm)).1,fr,fill f fm⟩

theorem two {z : E} {φ : ℕ} (sub : S ⊆ G.edges) (m : Weak G S L d)
    (hit : a ∈ S) (name : θ ∈ L a) (top : Highest G S L a θ)
    (avoid : θ ∉ L d) (wit : Witness G S L d z φ) :
    ∃ w, Fits G S L w ∧ ∃ f ∈ S, G.row f = G.row a ∧ w f = θ := by
  obtain ⟨M,st⟩ := G.stable (S.filter (fun e => θ ∈ L e)) ((filter_subset _ _).trans sub)
  obtain ⟨f,fm,fr,_⟩ := cover G hit name top st
  have rest : ∃ w, Fits G (S \ M) (fun e => (L e).erase θ) w := by
    by_cases save : ∃ p ∈ M, G.Better p d
    · exact complete G (sdiff_subset.trans sub) (repair G st m avoid save)
    obtain ⟨mz,mem,out,best,row,lo⟩ := wit
    have free : z ∉ M := fun h => save ⟨z,h,.inl ⟨row,lo⟩⟩
    have ne : φ ≠ θ := by
      intro eq
      subst φ
      obtain ⟨u,um,ur,ul⟩ := cover G mz mem best st
      exact save ⟨u,um,.inl ⟨ur.trans row,ul.trans_lt lo⟩⟩
    have witness : Witness G (S \ M) (fun e => (L e).erase θ) d z φ := by
      refine ⟨mem_sdiff.mpr ⟨mz,free⟩,mem_erase.mpr ⟨ne,mem⟩,
        fun inL => out (mem_erase.mp inL).2,?_,row,lo⟩
      intro e me mi
      exact best _ (mem_sdiff.mp me).1 (mem_erase.mp mi).2
    obtain ⟨w,fit,_⟩ := one G (sdiff_subset.trans sub) (weak_drop G st m) witness
    exact ⟨w,fit⟩
  obtain ⟨w,fit,fill⟩ := join G st rest
  exact ⟨w,fit,f,(mem_filter.mp (st.sub fm)).1,fr,fill f fm⟩

#print axioms one
#print axioms ask
#print axioms two

end Reserve
end U3DiffPrivate
end
