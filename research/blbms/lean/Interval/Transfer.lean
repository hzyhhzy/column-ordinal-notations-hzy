import Interval.Special
import Interval.Loop
/-! Simultaneous transfer of every defined expansion. A marked terminal column is treated separately in the ordinal argument. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


theorem success (a : IsStd E) (n : Nat) : (BTBMS.expand E n).isSome := by
  obtain ⟨v,i,_,g,h⟩ := std_inL a
  exact expand_isSome v i g h n

theorem paper (a : IsStd E) (e : E≠Tree.empty) (n : Nat) : BTBMS.expand E n=paperOp E n :=
  expand_eq_paperOp e (std_inL a).1 (std_inL a).2.1 n

theorem step_out (a : IsStd E) (e : E≠Tree.empty)
    (g : stepKind E=some .ordinary) (s : stopData E=some sd) (t : rootData E=some rd) (n : Nat) :
    BTBMS.expand E n=some (replaceAt 0 0 (ordZ E sd rd n) sd.depth E) := by
  have h := success a n
  rw [paper a e,paperOp_ordinary g s t] at h ⊢
  split
  · simp_all
  rfl

theorem transfer_ordinary (b : 0<A.length) (a : IsStd E) (e : E≠Tree.empty)
    (g : stepKind E=some .ordinary) (u : IsStd (glue w A E)) (n : Nat) :
    BTBMS.expand (glue w A E) n=(BTBMS.expand E n).map (glue w A) := by
  obtain ⟨sd,_,s,_⟩ := (stepKind_ordinary_iff _).mp g
  obtain ⟨rd,t⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary g)
  obtain ⟨rd',t',l,h⟩ := match_root (w:=w) (A:=A) (std_inL a).2.1 s t
  rw [step_out a e g s t,step_out u (glue_nonempty e) (move_ordinary g) (move_stop s) t',
      translated_output b l h,glue_replace e]
  rfl

theorem transfer_del (h : stepKind E=some .deletion) (n : Nat) :
    BTBMS.expand (glue false A E) n=(BTBMS.expand E n).map (glue false A) := by
  obtain ⟨X,r⟩ := List.getLast?_eq_some_iff.mp ((stepKind_deletion_iff _).mp h)
  have g : stepKind (glue false A E)=some .deletion := by
    rw [stepKind_deletion_iff,glue_cols,r]
    simp [pad]
  rw [expand_deletion g,expand_deletion h,Option.map_some,glue_cols,r,glue_node]
  simp

theorem transfer (b : 0<A.length) (a : IsStd E) (e : E≠Tree.empty)
    (u : IsStd (glue w A E)) (z : w=true → E.cols.getLast? ≠ some [])
    (f : BTBMS.expand E n=some H) : BTBMS.expand (glue w A E) n=some (glue w A H) := by
  obtain ⟨k,g⟩ := Option.isSome_iff_exists.mp
    (stepKind_isSome e (std_inL a).1 (std_inL a).2.1)
  cases k with
  | ordinary => rw [transfer_ordinary b a e g u,f];rfl
  | deletion =>
    cases w
    · rw [transfer_del g,f];rfl
    exact (z rfl ((stepKind_deletion_iff _).mp g)).elim
  | special =>
    rw [paper u (glue_nonempty e),move_special e g,←paper a e,f]
    rfl
#print axioms transfer

end BLBMS.Interval
