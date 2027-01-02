import Compare.Pinned
import Compare.Branch
import Compare.Greedy
/-! Retain both reading and minimality when focusing on an arbitrary entry in a fixed leftmost interpretation. -/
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

def rowOut (Z : Branch) (R : List Column) (U Q : Column) : Forest :=
  Z.out (R++[U++Q])

structure Focus (a : Graph) (Z : Branch) (R : List Column) (d t : Nat) : Prop where
  read : ∀ ⦃X⦄, PickCols a d t X → Picks a (Z.out (R++X))
  pin : ∀ ⦃X⦄, X≠[] → PickCols a d t X → ColPin a 0 0 (Z.out (R++X)).cols → ColPin a d t X

structure RowFocus (a : Graph) (Z : Branch) (R : List Column) (t : Nat) (U : Column) (n : Nat) : Prop where
  col : IsCol a t
  bound : Ahead a t (lastIx a t U) n
  read : ∀ ⦃V⦄, PickHeads a t (lastIx a t U) V → Picks a (rowOut Z R U V)
  pin : ∀ ⦃V⦄, PickHeads a t (lastIx a t U) V → ColPin a 0 0 (rowOut Z R U V).cols →
    HeadPin a t (lastIx a t U) n V

theorem Focus.top : Focus a .top [] 0 0 := ⟨fun _ e => e,fun _ _ _ h => h⟩

theorem Focus.row (f : Focus a Z R d t) (c : IsCol a t) (e : (cell a t).depth=d) :
    RowFocus a Z R t [] (t+1) :=
  ⟨c,fun _ _ g => g,fun V h => f.read (X:=[V]) (.cons c e h .nil),
   fun V h w => (f.pin (X:=[V]) (by simp) (.cons c e h .nil) w).here c e⟩

theorem Focus.next (f : Focus a Z R d t) (c : IsCol a t) (e : (cell a t).depth=d)
    (w : PickHeads a t t Q) : Focus a Z (R++[Q]) d (past a t) := by
  constructor
  · intro X v
    simpa using f.read (X:=Q::X) (.cons c e w v)
  intro X h v g
  exact (f.pin (X:=Q::X) (by simp) (.cons c e w v) (by simpa using g)).tail c e w h

theorem RowFocus.next (f : RowFocus a Z R t U n)
    (e : Fits a t (lastIx a t U) p H (index a t U p H)) :
    RowFocus a Z R t (U++[(p,H)]) (past a (index a t U p H)) := by
  refine ⟨f.col,?_,?_,?_⟩
  · rw [lastIx_snoc]
    exact fun _ h k => past_earlier_head e.mem h k
  · intro V h
    rw [lastIx_snoc] at h
    simpa [rowOut] using f.read (V:=(p,H)::V) (.cons e.mem e.later e.addr e.body h)
  intro V h w
  rw [lastIx_snoc] at h ⊢
  exact (f.pin (V:=(p,H)::V) (.cons e.mem e.later e.addr e.body h)
    (by simpa [rowOut] using w)).tail f.col e.mem e.later (f.bound e.mem e.later) e.addr e.body

theorem RowFocus.descend (f : RowFocus a Z R t U n) (T : Retrieve a)
    (e : Fits a t (lastIx a t U) p H x) :
    Focus a (Z.down R U p) [] ((cell a x).depth+1) (x+1) := by
  constructor
  · intro X v
    exact f.read (V:=[(p,.node X)]) (.cons e.mem e.later e.addr v .nil)
  intro X _ v g
  have W := f.pin (V:=[(p,.node X)]) (.cons e.mem e.later e.addr v .nil) g
  have s := f.bound e.mem e.later
  have j := W.plain T f.col e.mem e.later s e.addr v
  exact W.body f.col e.mem e.later s j

end ScanRead
end BLBMS
