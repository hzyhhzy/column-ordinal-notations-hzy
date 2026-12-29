import Compare.KeyShift
/-! Simulating every active response except at the original host, where the single-letter bound is required. -/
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

def Emulates (D A : Stack) (n r d : Nat) (L : Query) : Prop :=
  ∀ ⦃Z : Stack⦄, (∀ i, i<n+d → A i=Z i) →
  ∀ ⦃W x y⦄, x<n → FiniteQ W → Allows D W x y → (x=r → W<L) →
    Way Z (raiseQ r d W) (shiftVal r d x) (shiftVal r d y)

theorem Emulates.push_row (R : Emulates D A n r d L) (u : r≤n) (Q : Column) (o : Option Nat) :
    Emulates (push D n Q o) (push A (n+d) (raiseRow r d Q) (o.map (shiftVal r d))) (n+1) r d L := by
  intro Z a W x y l f h z
  by_cases b : x=n
  · subst x
    apply Way.one
    unfold Allows at *
    simp only [push_here] at h
    rw [shift_at u,←a _ (by omega : n+d<n+1+d),push_here]
    rcases h with h|⟨U,H,V,b,k⟩
    · exact .inl (by rw [h];rfl)
    right
    refine ⟨raiseRow r d U,Tree.map (shiftVal r d) H,raiseRow r d V,?_,?_⟩
    · rw [b,raised_append];rfl
    have v := (raiseQ_lt (r:=r) (d:=d)).2 k
    rw [←raised_mass u,raised_append] at v
    exact v
  have m : x<n := by omega
  refine R (Z:=Z) ?_ m f ?_ z
  · intro i h
    rw [←a _ (by omega : i<n+1+d),push_low h]
  simpa only [Allows,push_low m] using h

theorem Align.emulate (a : Align E C D) (g : InL E) (w : e∈E.entryAddrs) (u : e.Contains C)
    (m : C∈E.colAddrs) (j : k≤(parents E C).length)
    (R : Emulates D A (C.num 0) (e.col.num 0) d (ScanRead.cap E e))
    (h : Scan.Path E (actualKeys E) C (cutQuery (actualKeys E C) k) (cutStart E C k) y) :
    Way A (raiseQ (e.col.num 0) d (cutQuery (actualKeys E C) k))
      (shiftVal (e.col.num 0) d (cutStart E C k)) (shiftVal (e.col.num 0) d y) := by
  have f : FiniteQ (cutQuery (actualKeys E C) k) :=
    ⟨cutQuery_noninc _ _,ne_top_of_mem_cutQuery_D7 _ _ _⟩
  induction h with
  | refl => exact .refl
  | @tail x y h e' ih =>
    obtain ⟨T,v,b⟩ := e'
    rw [←resp_active_eq_G3 m
      (fun _ m' u' => (barrier_joint g.1 g.2.2.2.1 g.2.2.2.2 m' m u' j).1) h v] at b
    obtain ⟨p,l⟩ := (ColAddr.resolve_spec _ _ _ _).1 v
    rw [a p f,l] at b
    apply ih.join
    apply R (fun _ _ => rfl) (ColAddr.resolve_lt v) f (answer_allows b f.1)
    intro z
    rw [z] at h
    exact single_limit g w m u j h

theorem Align.raised_pass (a : Align E C D) (g : InL E) (w : e∈E.entryAddrs)
    (u : e.Contains C) (R : Emulates D A (C.num 0) (e.col.num 0) d (ScanRead.cap E e))
    (h : E.colAt C=some (U++(p,H)::V)) :
    Pass A (C.num 0+d) (raiseRow (e.col.num 0) d U) (shiftVal (e.col.num 0) d p) := by
  have m := (Tree.mem_colAddrs_iff E C).2 (by simp [h])
  have z := (ColAddr.container_spec e.col C e).mpr ⟨rfl,u⟩
  have l := ColAddr.num_lt_of_onStack 0 (onStack_of_container z)
  have P := a.emulate g w u m (k:=U.length) (y:=p) (by simp [parents,h]) R
    (g.2.2.2.1 C m U.length p (by simp [parents,h]))
  rw [mass_eq h,prev_eq h] at P
  refine ⟨shift_small (a.pass g h).1,?_⟩
  rwa [raised_mass l.le,prev_raised l]

end ScanRead
end BLBMS
