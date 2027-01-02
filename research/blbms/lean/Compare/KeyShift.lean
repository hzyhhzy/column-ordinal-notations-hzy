import Compare.Single
/-! Changing the base of a height acts uniformly on all its internal cut queries, leaving earlier key words fixed. -/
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

def raiseQ (r d : Nat) (W : Query) := kappaQ r d 1 W
abbrev raiseRow (r d : Nat) (Q : Column) := Tree.mapCol (shiftVal r d) Q

theorem shift_at (u : r≤x) : shiftVal r d x=x+d := if_pos u
theorem shift_before (u : x<r) : shiftVal r d x=x := if_neg (not_le.mpr u)
theorem shift_small (h : x<n) : shiftVal r d x<n+d := by unfold shiftVal;split <;> omega

theorem letter_le : [key n H] ≤ mass n (U++[(p,H)]) := by
  let W := nuStep (mass n U) (key n H)
  have e : mass n (U++[(p,H)])=W := by
    rw [mass,keys_append,keys_cons,keys_zero,nu_append_singleton]
    rfl
  have m : W≠[] := by
    have h := lt_nuStep (mass_sorted (Q:=U) (n:=n)) (key n H)
    exact fun l => List.not_lt_nil _ (l ▸ (show mass n U<W from h))
  obtain ⟨v,F,r⟩ := List.exists_cons_of_ne_nil m
  have h : key n H≤v := le_of_mem_nuStep (mass_sorted (Q:=U) (n:=n))
    (show v∈W by rw [r];simp)
  rw [e,r]
  rcases lt_or_eq_of_le h with h|h
  · exact le_of_lt (List.cons_lt_cons_iff.2 (.inl h))
  rw [h]
  cases F with
  | nil => exact le_rfl
  | cons x X => exact le_of_lt (List.cons_lt_cons_iff.2 (.inr ⟨rfl,List.nil_lt_cons _ _⟩))

theorem raiseQ_finite (v : FiniteQ W) : FiniteQ (raiseQ r d W) :=
  ⟨kappaQ_noninc _ _ _ v.1,kappaQ_ne_top_G3 _ _ _ v.2⟩

theorem raiseQ_lt : raiseQ r d L < raiseQ r d W ↔ L<W := kappaQ_lt_iff _ _ _ _ _

theorem raiseQ_single (v : n≤r) : raiseQ r d [key n H]=[key n H] := by
  simp [raiseQ,kappaQ,key,kappa_fix r d 1 n v]

theorem raiseQ_old (v : n≤r) : raiseQ r d (mass n Q)=mass n Q := by
  suffices raiseQ r d (keys n Q)=keys n Q by
    change (nu (keys n Q)).map _ = _
    rw [←nu_map (kappaQry_strictMono r d 1)]
    exact congrArg nu this
  induction Q with
  | nil => rfl
  | cons e Q ih =>
    rcases e with ⟨p,H⟩
    simp only [keys_cons,raiseQ,kappaQ,List.map_cons,key,WithTop.map_coe,
      kappa_fix r d 1 n v] at ih ⊢
    rw [ih]

theorem raised_key (v : r≤n) :
    key (n+d) (Tree.map (shiftVal r d) H)=WithTop.map (kappa r d 1) (key n H) := by
  simpa [key,shift] using congrArg (fun x : Key => (x : WithTop Key)) (relKey_shift r d 1 n v H)

theorem raised_keys (v : r≤n) :
    keys (n+d) (raiseRow r d Q) = raiseQ r d (keys n Q) := by
  induction Q with
  | nil => rfl
  | cons e Q ih =>
    rcases e with ⟨p,H⟩
    simp only [raiseRow,Tree.mapCol,keys_cons,raiseQ,kappaQ,List.map_cons,raised_key v] at ih ⊢
    rw [ih]

theorem raised_mass (v : r≤n) :
    mass (n+d) (raiseRow r d Q) = raiseQ r d (mass n Q) := by
  rw [mass,raised_keys v]
  exact nu_map (kappaQry_strictMono _ _ 1) _

theorem raised_append :
    raiseRow r d (Q++V)=raiseRow r d Q++raiseRow r d V := by
  induction Q with
  | nil => rfl
  | cons e Q ih =>
    rcases e with ⟨p,H⟩
    simp only [raiseRow,List.cons_append,Tree.mapCol] at *
    rw [ih]

theorem prev_raised (u : r<n) :
    prev (n+d) (raiseRow r d Q)=shiftVal r d (prev n Q) := by
  induction Q using List.reverseRecOn with
  | nil => rw [show raiseRow r d []=[] by rfl,prev_zero,prev_zero,shift_at (by omega : r≤n-1)];omega
  | append_singleton Q x _ =>
    rcases x with ⟨p,H⟩
    rw [raised_append,prev_last,show raiseRow r d [(p,H)]=[(shiftVal r d p,Tree.map (shiftVal r d) H)] by rfl,
      prev_last]

end ScanRead
end BLBMS
