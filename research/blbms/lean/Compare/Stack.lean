import Compare.Selection
import BTBMS.Plan.U1
/-! Visible active columns and finite endpoint queries. A permissive step is allowed to use any head whose endpoint exceeds the query. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}


abbrev Query := List (WithTop Key)
abbrev Stack := Nat → Column × Option Nat

def init : Stack := fun _ => ([],none)
def push (D : Stack) (n : Nat) (Q : Column) (o : Option Nat) : Stack :=
  fun r => if r=n then (Q,o) else D r
def key (n : Nat) (H : Forest) : WithTop Key := ↑(relKey n H)
def keys (n : Nat) (Q : Column) : Query := Q.map (fun e => key n e.2)
def mass (n : Nat) (Q : Column) : Query := nu (keys n Q)
def prev (n : Nat) (Q : Column) : Nat := (Q.getLast?.map Prod.fst).getD (n-1)

variable {D A : Stack} {L M W : Query} {o u : Option Nat}

/-- At an active occurrence, all earlier keys remain finite and the last key is top. -/
def Allows (D : Stack) (W : Query) (n p : Nat) : Prop :=
  (D n).2 = some p ∨ ∃ U H V, (D n).1 = U ++ (p,H)::V ∧ W < mass n (U ++ [(p,H)])

inductive Way (D : Stack) (W : Query) : Nat → Nat → Prop
  | refl {x : Nat} : Way D W x x
  | step {x p y : Nat} : Allows D W x p → Way D W p y → Way D W x y

theorem Way.one (h : Allows D W x p) : Way D W x p := .step h .refl

theorem Way.join (h : Way D W x y) (g : Way D W y z) : Way D W x z := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

/-- Path nesting for the permissive scan does not require a global well-order on keys. -/
theorem Way.lower (h : Way D W x y) (l : L≤W) : Way D L x y := by
  induction h with
  | refl => exact .refl
  | step e _ ih =>
    refine .step ?_ ih
    rcases e with e|⟨U,H,V,e,r⟩
    · exact .inl e
    exact .inr ⟨U,H,V,e,l.trans_lt r⟩

def Pass (D : Stack) (n : Nat) (Q : Column) (p : Nat) : Prop :=
  p<n ∧ Way D (mass n Q) (prev n Q) p

/-- In a completed or partially read column, every successive test passes. -/
def Sound (D : Stack) (n : Nat) (Q : Column) : Prop :=
  ∀ ⦃U p H V⦄, Q = U ++ (p,H)::V → Pass D n U p

def Begins (o : Option Nat) (Q : Column) : Prop :=
  ∀ r, o=some r → ∃ p H V, Q=(p,H)::V ∧ r≤p

mutual
inductive LegalCols : Stack → Nat → Option Nat → List Column → Prop
  | nil {D : Stack} {n : Nat} {o : Option Nat} : LegalCols D n o []
  | cons {D : Stack} {n : Nat} {o : Option Nat} {Q : Column} {X : List Column} (first : Begins o Q)
      (here : LegalHeads D n [] Q)
      (tail : LegalCols (push D n Q none) (n+1) o X) : LegalCols D n o (Q::X)
inductive LegalHeads : Stack → Nat → Column → Column → Prop
  | nil {D : Stack} {n : Nat} {Q : Column} : LegalHeads D n Q []
  | cons {D : Stack} {n : Nat} {U : Column} {p : Nat} {H : Forest} {Q : Column} (test : Pass D n U p)
      (inside : LegalCols (push D n U (some p)) (n+1) (some n) (Tree.cols H))
      (tail : LegalHeads D n (U ++ [(p,H)]) Q) : LegalHeads D n U ((p,H)::Q)
end

def Legal (E : Forest) := LegalCols init 0 none E.cols

theorem LegalHeads.first (v : LegalHeads D n U ((p,H)::Q)) :
    Pass D n U p ∧ LegalCols (push D n U (some p)) (n+1) (some n) H.cols ∧
      LegalHeads D n (U++[(p,H)]) Q := by cases v; exact ⟨by assumption,by assumption,by assumption⟩

theorem LegalCols.first (v : LegalCols D n o (Q::X)) :
    Begins o Q ∧ LegalHeads D n [] Q ∧ LegalCols (push D n Q none) (n+1) o X := by
  cases v; exact ⟨by assumption,by assumption,by assumption⟩

@[simp] theorem push_here : push D n Q o n = (Q,o) := by simp [push]
theorem push_low (l : x<n) : push D n Q o x=D x := by simp [push,l.ne]
@[simp] theorem prev_last : prev n (Q++[(p,H)])=p := by simp [prev]
@[simp] theorem prev_zero : prev n [] = n-1 := rfl
@[simp] theorem mass_zero : mass n []=[] := rfl
@[simp] theorem keys_append : keys n (U++V)=keys n U++keys n V := List.map_append
@[simp] theorem keys_cons : keys n ((p,H)::Q)=key n H::keys n Q := rfl
@[simp] theorem keys_zero : keys n []=[] := rfl
@[simp] theorem keys_length : (keys n Q).length=Q.length := List.length_map _

theorem mass_cut (n : Nat) (Q : Column) (k : Nat) :
    mass n (Q.take k)=cutQuery (keys n Q) k := by simp [mass,keys,cutQuery]

theorem mass_step : mass n U < mass n (U++[(p,H)]) := by
  have r := cutQuery_lt_succ (keys n (U++[(p,H)])) (k:=U.length) (by simp)
  rw [←mass_cut,←mass_cut] at r
  rw [List.take_left, List.take_of_length_le (by simp)] at r
  exact r

theorem mass_mono : mass n U ≤ mass n (U++V) := by
  have r := cutQuery_mono (keys n (U++V)) (Nat.le_add_right U.length V.length)
  rw [←mass_cut,←mass_cut] at r
  rw [List.take_left, List.take_of_length_le (by simp)] at r
  exact r

theorem mass_sorted : Noninc (mass n Q) := nu_noninc _

end ScanRead
end BLBMS
