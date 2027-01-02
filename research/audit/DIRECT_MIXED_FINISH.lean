import DIRECT_TWIN_ARC
namespace LECC.TwinArc
open General Arc TwinJoin
inductive Budget : Block → Prop
  | path (A T) (a : ∃ x, x ∈ A) (t : ∀ S ∈ T, Wide S) :
      Budget ⟨A,T,False⟩
  | thin (A B T U) (a : Wide A) (t : ∀ S ∈ T, Wide S)
      (b : ∃ x, x ∈ B) (u : ∀ S ∈ U, Wide S) :
      Budget ⟨A,T ++ B::U,False⟩
  | ring (A T) (a : Wide A) (t : ∀ S ∈ T, Wide S) (e : T.length % 2 = 1) :
      Budget ⟨A,T,True⟩
  | spare (A B T U) (a : ∃ x, x ∈ A) (t : ∀ S ∈ T, Wide S)
      (b : Spare B) (u : ∀ S ∈ U, Wide S) :
      Budget ⟨A,T ++ B::U,True⟩
theorem budgetCert {b : Block} (h : Budget b) : Cert b := by
  cases h with
  | path A T a t =>
    obtain ⟨x,m,w,v⟩ := (exactPath T A).mp (continueWide T A a t)
    exact ⟨x,m,w,v,fun f => False.elim f⟩
  | thin A B T U a t b u =>
    obtain ⟨⟨x,w⟩,m,v⟩ := oneThin A B T U a t b u
    exact ⟨x,m,w,v,fun f => False.elim f⟩
  | ring A T a t e =>
    obtain ⟨⟨x,w⟩,m,v,n⟩ := evenBuild A T a t e
    exact ⟨x,m,w,v,fun _ => n⟩
  | spare A B T U a t b u =>
    obtain ⟨⟨x,w⟩,m,v,n⟩ := cycleSpare A B T U a t b u
    exact ⟨x,m,w,v,fun _ => n⟩

theorem mixedFinish {V E I : Type} {g : E → Sym2 V} {L : E → Finset ℕ}
    {P : E → Prop} {c : E → ℕ} {B : I → Block}
    (l : Layout g L P c B) (hp : PrefixOK g L P c)
    (h : ∀ i, Budget (B i)) : ∃ w, Proper g w ∧ ∀ e, w e ∈ L e :=
  complete g L P c hp (tail l fun i => budgetCert (h i))
#print axioms mixedFinish
end LECC.TwinArc
