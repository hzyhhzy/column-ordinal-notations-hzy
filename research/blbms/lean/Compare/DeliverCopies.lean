import Compare.FillRoute
/-! Each copy has a single translation on its physical suffix. Extending the pending graph leaves this translation valid. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}

theorem linear_delivery {b' : Graph}
    (D : Delivery a b l δ f σ) (v : ∀ ⦃x⦄, l≤x → f x=x+e)
    (B : ∀ ⦃x⦄, l≤x → IsHead a x → IsHead b (f x))
    (s : Form b) (z : Same b b' b.length) : Delivery a b' l δ (·+e) σ := by
  have T := same_all z s
  refine ⟨?_,?_,?_,?_,?_,fun _ _ _ w => Nat.add_lt_add_right w e,?_⟩
  · intro x u h
    rw [←v u]; exact T.col (Nat.zero_le _) (D.col u h)
  · intro x u h
    rw [←v u,←z.eq, D.depth u h]
    rcases vertex h with w|w
    · exact (D.col u w).bound
    exact (B u w).bound
  · intro i _ _
    omega
  · intro t u h j
    have h' := D.col u h
    have c' := D.col (u.trans (past_gt h.bound).le) j
    rw [←v u,←v (u.trans (past_gt h.bound).le),←D.past u h j]
    rw [←z.key.past_eq (by rw [D.past u h j];exact c'.bound)]
  · intro t x u h m
    rw [←v u,←v (u.trans (head_mem m).1.le)]
    exact T.mem (Nat.zero_le _) (D.col u h) (D.mem u h m)
  intro x p u h g
  rw [←v u]
  exact T.gets (Nat.zero_le _) (B u h) (D.gets u h g)

theorem pending_same (h : Ordinary.Ready O) (m : k≤n) :
    Same (O.pending k) (O.pending n) (O.pending k).length := by
  induction n, m using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl,fun _ _ => rfl⟩
  | succ n _ ih =>
    have w := h.track n
    rw [←h.hole] at w
    exact ih.trans (w.down ih.right)

theorem pending_shift (h : Ordinary.Base O) (k : Nat) :
    renumber O.proto (O.pending (k+1)) O.r (O.target k)=
      shiftVal (height O.a O.r) ((k+1)*O.dropAddr) := by
  have e := h.track k
  rw [←h.hole] at e
  have a1 := h.pending k
  rw [renumber,←h.prefix.key.height h.rv,←e.key.height a1.col.bound,a1.level,
    Nat.succ_mul,Ordinary.dropAddr]
  have a2 : height O.a O.r<height O.a O.t := visible_lt h.vis
  congr 1
  omega

theorem block_delivery (h : Ordinary.Base O) (l : k≤n) :
    Delivery O.proto (O.pending n) O.q (k*O.dropDepth) (·+k*O.width)
      (shiftVal (height O.a O.r) (k*O.dropAddr)) := by
  cases k with
  | zero =>
    have f : shiftVal (height O.a O.r) 0=id := by funext x;simp [shiftVal]
    simp only [Nat.zero_mul,f]
    have D := same_all (h.init (k:=n)) h.old_ok.1.1.toForm
    exact ⟨fun _ _ => D.col (Nat.zero_le _),fun _ _ => D.depth (Nat.zero_le _),
      fun _ _ _ => rfl,fun _ _ => D.past (Nat.zero_le _),fun _ _ _ => D.mem (Nat.zero_le _),
      fun _ _ _ w => w,fun _ _ _ => D.gets (Nat.zero_le _)⟩
  | succ k =>
    have P := (h.pending k).paste
    rw [←pending_shift h k]
    exact linear_delivery (P.delivery (h.panel k)) (fun _ l => P.lateEq l)
      (fun _ l e => P.movesHead (.inr (.inr (.inr l))) e) P.form (pending_same h.toReady l)

#print axioms block_delivery

end ScanRead
end BLBMS
