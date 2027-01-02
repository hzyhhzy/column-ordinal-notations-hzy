import Compare.ExtraStep
import Compare.Disagree
/-! Push an incompatibility at a final empty column out through the shared prefix and every enclosing height. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}

def Clash (a : Graph) (X Y : List Column) : Prop :=
  ∀ ⦃t d⦄, PickCols a d t X → ColPin a d t X → ColPin a d t Y → False

def RowClash (a : Graph) (Q U : Column) : Prop :=
  ∀ ⦃t j n⦄, IsCol a t → Ahead a t j n → PickHeads a t j Q →
    HeadPin a t j n Q → HeadPin a t j n U → False

theorem Clash.add (h : Clash a X Y) (u : X≠[]) (v : Y≠[]) (R : List Column) :
    Clash a (R++X) (R++Y) := by
  induction R with
  | nil => exact h
  | cons Q R ih =>
    intro t d e f g
    obtain ⟨c,b,w,T⟩ := e.first
    exact ih T (f.tail c b w (by simp [u])) (g.tail c b w (by simp [v]))

theorem RowClash.add (h : RowClash a Q U) (V : Column) : RowClash a (V++Q) (V++U) := by
  induction V with
  | nil => exact h
  | cons y V ih =>
    rcases y with ⟨p,H⟩
    intro t j n c l e f g
    obtain ⟨i,m,z,d,w,r⟩ := e.first
    exact ih c (fun _ m' k => past_earlier_head m m' k) r
      (f.tail c m z (l m z) d w) (g.tail c m z (l m z) d w)

theorem RowClash.here (h : RowClash a Q U) : Clash a [Q] [U] := by
  intro t d e f g
  obtain ⟨c,b,w,_⟩ := e.first
  exact h c (fun _ _ e => e) w (f.here c b) (g.here c b)

theorem Clash.entry (h : Clash a X Y) (A : Holder a) (N : AllNext) (p : Nat) :
    RowClash a [(p,.node X)] [(p,.node Y)] := by
  intro t j n c l e f g
  obtain ⟨i,m,z,d,w,_⟩ := e.first
  have b := f.plain (A.retrieve N) c m z (l m z) d w
  exact h w (f.body c m z (l m z) b) (g.body c m z (l m z) b)

theorem Clash.out (h : Clash a X Y) (A : Holder a) (N : AllNext) (Z : Branch) :
    Clash a (Z.out X).cols (Z.out Y).cols := by
  induction Z generalizing X Y with
  | top => exact h
  | down Z R U p ih =>
    exact ih (((h.entry A N p).add U).here.add (by simp) (by simp) R)

theorem Extra.improves (q : Extra a B) (A : Holder a) (F : BasicFacts) :
    ∃ b E, Smaller a b ∧ Picks b E ∧ Legal E ∧ B<E := by
  obtain ⟨Z,R,U,p,H,k,w,v,g⟩ := q
  obtain ⟨b,T,e,r,D,l⟩ := A.leastPick F w
  let Y := Z.out (R++[U++List.replicate (k+1) (p,H)])
  have h : RowClash b [(p,.node (H.cols++[[]]))] (List.replicate (k+1) (p,H)) :=
    fun _ _ _ c z u P Q => P.extra Q T e F.all c z u
  have z := ((h.add U).here.add (by simp) (by simp) R).out T F.all Z
  by_contra u
  apply z r D
  intro c _ s _ _ f
  exact u ⟨c,Y,s.backward l,f,v,g⟩

#print axioms Extra.improves

end ScanRead
end BLBMS
