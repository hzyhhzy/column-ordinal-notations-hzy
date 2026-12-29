import Compare.RaiseInside
/-! The detour at the host in a moved body. The active head at the destination leads to the old host for every required query. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {e : EntryAddr}

def Leads (D : Stack) (s r : Nat) (α : WithTop Key) : Prop :=
  ∀ ⦃W⦄, FiniteQ W → W<[α] → Way D W s r

structure Resident (D A : Stack) (r : Nat) (U : Column) (p : Nat) (H : Forest) : Prop where
  earlier : ∀ ⦃x⦄, x<r → D x=A x
  here : ∃ V, (A r).1=U++(p,H)::V

theorem allows_old (h : Allows D W x y) (l : x≤r) :
    Allows D (raiseQ r d W) x y := by
  rcases h with h|⟨U,H,V,u,a⟩
  · exact .inl h
  right
  refine ⟨U,H,V,u,?_⟩
  have g := (raiseQ_lt (r:=r) (d:=d)).2 a
  rwa [raiseQ_old l] at g

theorem Resident.follow (b : Resident D A r U p H) (h : Allows (push D r U (some p)) W r y)
    (v : W<[key r H]) : Allows A W r y := by
  obtain ⟨V,l⟩ := b.here
  simp only [Allows,push_here,Option.some.injEq] at h
  right
  rcases h with rfl|⟨Q,J,G,e,h⟩
  · exact ⟨U,H,V,l,v.trans_le letter_le⟩
  exact ⟨Q,J,G++(p,H)::V,by rw [l,e];simp,h⟩

theorem Resident.emulates (b : Resident D A r U p H) (l : r<r+d)
    (S : Secure A (r+d)) (q : s<r+d) (v : Leads A s r (key r H)) (Q : Column) :
    Emulates (push D r U (some p)) (push A (r+d) Q (some s)) (r+1) r d [key r H] := by
  intro Z a W x y k w h z
  have rZ : ∀ i, i<r+d → A i=Z i := by
    intro i m
    rw [←a i (by omega),push_low m]
  rcases Nat.lt_succ_iff_lt_or_eq.mp k with m|ex
  · have B := b.earlier m
    simp only [Allows,push_low m,B] at h
    have g := m.trans l
    have e := (S.lower g (W:=W) h).trans m
    rw [shift_before m,shift_before e]
    apply Way.one
    unfold Allows
    rw [←rZ _ g]
    exact allows_old h m.le
  subst x
  have j := z rfl
  have e := b.follow h j
  have m := S.lower l e
  rw [shift_at le_rfl,shift_before m]
  have f := (raiseQ_lt (r:=r) (d:=d)).2 j
  rw [raiseQ_single le_rfl] at f
  have T := (v (raiseQ_finite w) f).join (.one (allows_old e le_rfl))
  refine .step ?_ (T.same S q rZ)
  exact .inl (by rw [←a _ (by omega : r+d<r+1+d),push_here])

end ScanRead
end BLBMS
