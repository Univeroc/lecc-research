import LECC_U3_TWIN

/-!
# The original two-piece graph with two consecutive degree-two vertices

A short root p connects to a and to q. The other edges are bu and qv.
In contrast with the two-centre replacement, the central edge bu now
has one ordinary row and one list colour on both fragments.
-/

open LECC.General Finset
open scoped Classical
namespace LECC.Twin.Path
noncomputable section

variable {V W E D : Type} {g : E → Sym2 V} {h : D → Sym2 W}
  {a b : V} {u v : W} {k x y m z : ℕ}
  {L : E → Finset ℕ} {M : D → Finset ℕ} {A B Q P : Finset ℕ}

abbrev Vertex (V W : Type) := Bool ⊕ (V ⊕ W)
abbrev Edge (E D : Type) := (E ⊕ D) ⊕ (Bool ⊕ Bool)

def net (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W) :
    Edge E D → Sym2 (Vertex V W)
  | .inl (.inl e) => (g e).map (fun r => .inr (.inl r))
  | .inl (.inr d) => (h d).map (fun t => .inr (.inr t))
  | .inr (.inl false) => s(.inr (.inl b),.inr (.inr u))
  | .inr (.inl true) => s(.inl true,.inr (.inr v))
  | .inr (.inr false) => s(.inl false,.inr (.inl a))
  | .inr (.inr true) => s(.inl false,.inl true)

def pack {C : Type} (l : E → C) (r : D → C) (x y m z : C) : Edge E D → C
  | .inl (.inl e) => l e
  | .inl (.inr d) => r d
  | .inr (.inl false) => m
  | .inr (.inl true) => z
  | .inr (.inr false) => x
  | .inr (.inr true) => y

theorem card [Fintype E] [Fintype D] :
    Fintype.card (Edge E D) = Fintype.card E + Fintype.card D + 4 := by
  simp [Edge]

theorem loopFree (ng : ∀ e, ¬ (g e).IsDiag) (nh : ∀ d, ¬ (h d).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  rintro ((e | d) | ((_ | _) | (_ | _)))
  · exact fun he => ng e ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Sum.inr.inj eq))).mp he)
  · exact fun hd => nh d ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Sum.inr.inj eq))).mp hd)
  all_goals simp [net,Sym2.mk_isDiag_iff]

theorem connected (hg : ConnectedAt g a) (hh : ConnectedAt h u) :
    ConnectedAt (net g a b h u v) (.inl false) := by
  intro A root step
  have left : ∀ t, A (.inr (.inl t)) := by
    apply hg (fun s => A (.inr (.inl s)))
    · exact step (.inr (.inr false)) (.inl false) _ (by simp [net]) (by simp [net]) root
    intro e r s hr hs
    exact step (.inl (.inl e)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)
  rintro ((_ | _) | (t | r))
  · exact root
  · exact step (.inr (.inr true)) _ _ (by simp [net]) (by simp [net]) root
  · exact left t
  · apply hh (fun s => A (.inr (.inr s))) _ _ r
    · exact step (.inr (.inl false)) _ _ (by simp [net]) (by simp [net]) (left b)
    intro d r s hr hs
    exact step (.inl (.inr d)) _ _
      (Sym2.mem_map.mpr ⟨r,hr,rfl⟩) (Sym2.mem_map.mpr ⟨s,hs,rfl⟩)

theorem glued {l : E → ℕ} {r : D → ℕ} (hl : Fits g a b l x m)
    (hr : Fits h u v r m z) (xy : x ≠ y) (yz : y ≠ z) :
    Proper (net g a b h u v) (pack l r x y m z) := by
  obtain ⟨pl,la,lb,lab⟩ := hl
  obtain ⟨pr,ru,rv,ruv⟩ := hr
  rintro e f ⟨ne,((_ | _) | (t | s)),he,hf⟩
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact xy
    · exact xy.symm
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact yz.symm
    · exact yz
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pl e f ⟨ne,t,he,hf⟩
    · exact lb e (hf ▸ he)
    · exact la e (hf ▸ he)
    · exact (lb f (he ▸ hf)).symm
    · exact (lab (hf.symm.trans he)).symm
    · exact (la f (he ▸ hf)).symm
    · exact lab (he.symm.trans hf)
  · rcases e with ((e | d) | ((_ | _) | (_ | _))) <;>
      rcases f with ((f | j) | ((_ | _) | (_ | _))) <;>
      simp [net,Sym2.mem_map,Sym2.mem_iff] at he hf ne
    · exact pr d j ⟨ne,s,he,hf⟩
    · exact ru d (hf ▸ he)
    · exact rv d (hf ▸ he)
    · exact (ru j (he ▸ hf)).symm
    · exact ruv (he.symm.trans hf)
    · exact (rv j (he ▸ hf)).symm
    · exact (ruv (hf.symm.trans he)).symm

theorem read {c : Edge E D → ℕ} (pc : Proper (net g a b h u v) c) :
    c (.inr (.inr false)) ≠ c (.inr (.inr true)) ∧
    c (.inr (.inr true)) ≠ c (.inr (.inl true)) ∧
    Fits g a b (fun e => c (.inl (.inl e))) (c (.inr (.inr false))) (c (.inr (.inl false))) ∧
    Fits h u v (fun d => c (.inl (.inr d))) (c (.inr (.inl false))) (c (.inr (.inl true))) := by
  refine ⟨pc _ _ ⟨by simp, .inl false, by simp [net], by simp [net]⟩,
    pc _ _ ⟨by simp, .inl true, by simp [net], by simp [net]⟩,
    ⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rintro e f ⟨ne,t,he,hf⟩
    exact pc _ _ ⟨by simpa using ne, .inr (.inl t),
      Sym2.mem_map.mpr ⟨t,he,rfl⟩,Sym2.mem_map.mpr ⟨t,hf,rfl⟩⟩
  · intro e he
    exact pc _ _ ⟨by simp,.inr (.inl a),Sym2.mem_map.mpr ⟨a,he,rfl⟩, by simp [net]⟩
  · intro e he
    exact pc _ _ ⟨by simp,.inr (.inl b),Sym2.mem_map.mpr ⟨b,he,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,.inr (.inl a),by simp [net],by simp [net]⟩
  · rintro d j ⟨ne,t,hd,hj⟩
    exact pc _ _ ⟨by simpa using ne,.inr (.inr t),
      Sym2.mem_map.mpr ⟨t,hd,rfl⟩,Sym2.mem_map.mpr ⟨t,hj,rfl⟩⟩
  · intro d hd
    exact pc _ _ ⟨by simp,.inr (.inr u),Sym2.mem_map.mpr ⟨u,hd,rfl⟩, by simp [net]⟩
  · intro d hd
    exact pc _ _ ⟨by simp,.inr (.inr v),Sym2.mem_map.mpr ⟨v,hd,rfl⟩, by simp [net]⟩
  · rintro rfl
    exact pc _ _ ⟨by simp,.inr (.inr u),by simp [net],by simp [net]⟩

theorem atRoot (f : Edge E D) :
    Sum.inl false ∈ net g a b h u v f ↔
      f = .inr (.inr false) ∨ f = .inr (.inr true) := by
  rcases f with ((e | d) | ((_ | _) | (_ | _))) <;> simp [net,Sym2.mem_map]

theorem solve_iff :
    (∃ c, Proper (net g a b h u v) c ∧ ∀ e, c e ∈ pack L M A B Q P e) ↔
    ∃ x ∈ A, ∃ y ∈ B, ∃ m ∈ Q, ∃ z ∈ P,
      x ≠ y ∧ y ≠ z ∧ Realizes g a b L x m ∧ Realizes h u v M m z := by
  constructor
  · rintro ⟨c,ok,mem⟩
    obtain ⟨xy,yz,left,right⟩ := read ok
    exact ⟨_,mem (.inr (.inr false)),_,mem (.inr (.inr true)),
      _,mem (.inr (.inl false)),_,mem (.inr (.inl true)),
      xy,yz,⟨_,left,fun e => mem (.inl (.inl e))⟩,⟨_,right,fun d => mem (.inl (.inr d))⟩⟩
  · rintro ⟨x,hx,y,hy,m,hm,z,hz,xy,yz,⟨l,hl,ml⟩,⟨r,hr,mr⟩⟩
    refine ⟨pack l r x y m z, glued hl hr xy yz,?_⟩
    rintro ((e | d) | ((_ | _) | (_ | _)))
    · exact ml e
    · exact mr d
    · exact hm
    · exact hz
    · exact hx
    · exact hy

theorem solve (hx : x ∈ A) (hy : y ∈ B) (hm : m ∈ Q) (hz : z ∈ P)
    (xy : x ≠ y) (yz : y ≠ z) (l : Realizes g a b L x m) (r : Realizes h u v M m z) :
    ∃ c, Proper (net g a b h u v) c ∧ ∀ f, c f ∈ pack L M A B Q P f :=
  solve_iff.mpr ⟨x,hx,y,hy,m,hm,z,hz,xy,yz,l,r⟩

theorem rows {s : Edge E D → ℕ} (pr : Proper (net g a b h u v) s) (bd : ∀ f, s f < k) :
    ∃ i j w, Rows g a b k i j ∧ Rows h u v k j w := by
  obtain ⟨_,_,left,right⟩ := read pr
  exact ⟨_,_,_,⟨bd _,bd _,_,left,fun e => bd (.inl (.inl e))⟩,
    ⟨bd _,bd _,_,right,fun d => bd (.inl (.inr d))⟩⟩

theorem splitLoopFree (nl : ∀ f, ¬ (net g a b h u v f).IsDiag) :
    (∀ e, ¬ (g e).IsDiag) ∧ ∀ d, ¬ (h d).IsDiag := by
  constructor
  · intro e diag
    exact nl (.inl (.inl e)) ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inl.inj (Sum.inr.inj eq))).mpr diag)
  · intro d diag
    exact nl (.inl (.inr d)) ((Sym2.isDiag_map (by
      intro r t eq
      exact Sum.inr.inj (Sum.inr.inj eq))).mpr diag)

theorem sizes {k : ℕ} (sz : ∀ f, (pack L M A B Q P f).card =
    if Sum.inl false ∈ net g a b h u v f then k - 1 else k) :
    (∀ e, (L e).card = k) ∧ (∀ d, (M d).card = k) ∧
    A.card = k - 1 ∧ B.card = k - 1 ∧ Q.card = k ∧ P.card = k := by
  simp only [atRoot] at sz
  refine ⟨fun e => ?_,fun d => ?_,?_,?_,?_,?_⟩
  · simpa [pack] using sz (.inl (.inl e))
  · simpa [pack] using sz (.inl (.inr d))
  · simpa [pack] using sz (.inr (.inr false))
  · simpa [pack] using sz (.inr (.inr true))
  · simpa [pack] using sz (.inr (.inl false))
  · simpa [pack] using sz (.inr (.inl true))

variable {U F : Type} {G : F → Sym2 U} {N : F → Finset ℕ}

/-- A supplied identification of the original graph with this decomposition.
The edge equivalence identifies real edges, even if their ends coincide. -/
structure Presentation (g : E → Sym2 V) (a b : V) (h : D → Sym2 W) (u v : W)
    (G : F → Sym2 U) where
  vert : Vertex V W ≃ U
  edge : Edge E D ≃ F
  preserves : ∀ f, G (edge f) = (net g a b h u v f).map vert

namespace Presentation

variable (d : Presentation g a b h u v G)

theorem mem (t : Vertex V W) (f : Edge E D) :
    d.vert t ∈ G (d.edge f) ↔ t ∈ net g a b h u v f := by
  rw [d.preserves,Sym2.mem_map]
  constructor
  · rintro ⟨r,hr,eq⟩
    exact d.vert.injective eq ▸ hr
  · exact fun ht => ⟨t,ht,rfl⟩

theorem adj (e f : Edge E D) :
    Adj G (d.edge e) (d.edge f) ↔ Adj (net g a b h u v) e f := by
  constructor
  · rintro ⟨ne,t,he,hf⟩
    obtain ⟨r,rfl⟩ := d.vert.surjective t
    exact ⟨fun eq => ne (congrArg d.edge eq),r,(d.mem r e).mp he,(d.mem r f).mp hf⟩
  · rintro ⟨ne,r,he,hf⟩
    exact ⟨d.edge.injective.ne ne,d.vert r,(d.mem r e).mpr he,(d.mem r f).mpr hf⟩

theorem proper_iff (s : F → ℕ) :
    Proper G s ↔ Proper (net g a b h u v) (s ∘ d.edge) := by
  constructor
  · exact fun pr e f h => pr _ _ ((d.adj e f).mpr h)
  intro pr e f h
  obtain ⟨i,rfl⟩ := d.edge.surjective e
  obtain ⟨j,rfl⟩ := d.edge.surjective f
  exact pr i j ((d.adj i j).mp h)

theorem connected_iff (r : Vertex V W) :
    ConnectedAt G (d.vert r) ↔ ConnectedAt (net g a b h u v) r := by
  constructor
  · intro cg H start step t
    have hs : H (d.vert.symm (d.vert r)) := by simpa using start
    have pr : H (d.vert.symm (d.vert t)) := by
      apply cg (fun s => H (d.vert.symm s)) hs _ (d.vert t)
      intro e x y hx hy h
      obtain ⟨i,rfl⟩ := d.edge.surjective e
      obtain ⟨a',rfl⟩ := d.vert.surjective x
      obtain ⟨b',rfl⟩ := d.vert.surjective y
      simp only [Equiv.symm_apply_apply] at h ⊢
      exact step i a' b' ((d.mem _ _).mp hx) ((d.mem _ _).mp hy) h
    simpa using pr
  · intro cg H start step t
    obtain ⟨x,rfl⟩ := d.vert.surjective t
    exact cg (fun s => H (d.vert s)) start (fun i a' b' ha hb =>
      step (d.edge i) (d.vert a') (d.vert b') ((d.mem _ _).mpr ha) ((d.mem _ _).mpr hb)) x

theorem solve_iff :
    (∃ c, Proper G c ∧ ∀ e, c e ∈ N e) ↔
    (∃ c, Proper (net g a b h u v) c ∧ ∀ f, c f ∈ N (d.edge f)) := by
  constructor
  · rintro ⟨c,pr,all⟩
    exact ⟨c ∘ d.edge,(d.proper_iff _).mp pr,fun i => all _⟩
  · rintro ⟨c,pr,all⟩
    refine ⟨c ∘ d.edge.symm,(d.proper_iff _).mpr ?_,?_⟩
    · simpa [Function.comp_def] using pr
    · intro e
      obtain ⟨i,rfl⟩ := d.edge.surjective e
      simpa using all i

def left (N : F → Finset ℕ) (e : E) := N (d.edge (.inl (.inl e)))
def right (N : F → Finset ℕ) (i : D) := N (d.edge (.inl (.inr i)))
def first (N : F → Finset ℕ) := N (d.edge (.inr (.inr false)))
def second (N : F → Finset ℕ) := N (d.edge (.inr (.inr true)))
def bridge (N : F → Finset ℕ) := N (d.edge (.inr (.inl false)))
def last (N : F → Finset ℕ) := N (d.edge (.inr (.inl true)))

theorem repack (N : F → Finset ℕ) :
    N ∘ d.edge = pack (d.left N) (d.right N) (d.first N) (d.second N) (d.bridge N) (d.last N) := by
  funext f
  rcases f with ((e | i) | ((_ | _) | (_ | _))) <;> rfl

theorem solution :
    (∃ c, Proper G c ∧ ∀ e, c e ∈ N e) ↔
    ∃ x ∈ d.first N, ∃ y ∈ d.second N, ∃ m ∈ d.bridge N, ∃ z ∈ d.last N,
      x ≠ y ∧ y ≠ z ∧ Realizes g a b (d.left N) x m ∧ Realizes h u v (d.right N) m z := by
  rw [d.solve_iff]
  change (∃ c, Proper (net g a b h u v) c ∧ ∀ f, c f ∈ (N ∘ d.edge) f) ↔ _
  rw [d.repack,Path.solve_iff]

include d in
theorem count [Fintype E] [Fintype D] [Fintype F] :
    Fintype.card F = Fintype.card E + Fintype.card D + 4 :=
  (Fintype.card_congr d.edge).symm.trans Path.card

include d in
theorem rows {s : F → ℕ} (pr : Proper G s) (bd : ∀ f, s f < k) :
    ∃ i j w, Rows g a b k i j ∧ Rows h u v k j w :=
  Path.rows ((d.proper_iff s).mp pr) (fun f => bd (d.edge f))

include d in
theorem loopFree (nl : ∀ f, ¬ (G f).IsDiag) :
    ∀ f, ¬ (net g a b h u v f).IsDiag := by
  intro f diag
  apply nl (d.edge f)
  rw [d.preserves]
  exact (Sym2.isDiag_map d.vert.injective).mpr diag

theorem sizes (sz : ∀ f, (N f).card =
    if d.vert (.inl false) ∈ G f then k - 1 else k) :
    (∀ e, (d.left N e).card = k) ∧ (∀ i, (d.right N i).card = k) ∧
    (d.first N).card = k - 1 ∧ (d.second N).card = k - 1 ∧
    (d.bridge N).card = k ∧ (d.last N).card = k := by
  apply Path.sizes (g := g) (a := a) (b := b) (h := h) (u := u) (v := v)
  rw [← d.repack]
  intro f
  simp only [Function.comp_apply,sz,d.mem]

end Presentation

#print axioms card
#print axioms loopFree
#print axioms connected
#print axioms glued
#print axioms read
#print axioms atRoot
#print axioms solve_iff
#print axioms solve
#print axioms rows
#print axioms splitLoopFree
#print axioms sizes
#print axioms Presentation.mem
#print axioms Presentation.adj
#print axioms Presentation.proper_iff
#print axioms Presentation.connected_iff
#print axioms Presentation.solve_iff
#print axioms Presentation.repack
#print axioms Presentation.solution
#print axioms Presentation.count
#print axioms Presentation.rows
#print axioms Presentation.loopFree
#print axioms Presentation.sizes

end
end LECC.Twin.Path
