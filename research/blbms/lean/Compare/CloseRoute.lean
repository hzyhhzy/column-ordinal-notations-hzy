import Compare.OpenRoute
/-! Resolve every case of the stopping algorithm by induction on the remaining physical length. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}
open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}
variable {sd : StopData} {rd : RootData}

theorem OpenRoute.bare (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (v : OpenRoute a E sd Z R [U++[(p,Tree.empty)]] D o d t) :
    RouteRead a E sd rd (Z.pt R) t [U++[(p,Tree.empty)]] D := by
  obtain ⟨C,e,r,_⟩ := v.reads.first
  have q := v.stop
  rw [stopF_snoc,if_pos rfl] at q
  cases q
  have y := landing F M l v.bank v.focus e v.site v.pos r v.whole
  rw [←y.target]
  apply RouteRead.stop _ rfl rfl
  exact end_state y v.pos r

theorem OpenRoute.restore (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (e : stopData E=some sd) (h : rootData E=some rd)
    (v : OpenRoute a E sd Z R X D o d t) (ne : X≠[]) (w : a.length≤t+n) :
    RouteRead a E sd rd (Z.pt R) t X D := by
  induction n generalizing Z R X D o d t with
  | zero => have := v.bank.col.bound;omega
  | succ n ih =>
    cases X with
    | nil => contradiction
    | cons Q X =>
      have C := v.bank.col
      obtain ⟨_,g,y,q⟩ := v.reads.first
      cases X with
      | cons G X =>
        have z := v.next F M l
        have i := past_gt C.bound
        exact (ih z (by simp) (by omega)).side e h v.site v.pos C y (q.first.2.1.trans g.symm)
      | nil =>
        cases Q using List.reverseRecOn with
        | nil =>
          have z := v.stop
          simp [stopF,stopCols_snoc,stopCol] at z
        | append_singleton U x =>
          obtain ⟨p,H⟩ := x
          obtain ⟨Y⟩ := H
          cases Y with
          | nil => exact v.bare F M l
          | cons G Y =>
            obtain ⟨x,m,z,b⟩ := v.down F M l
            have i := (head_mem m.mem).1
            exact (ih b (by simp) (by omega)).inner e h v.site v.pos C y m z b.reads.first.2.1

#print axioms OpenRoute.restore

end ScanRead
end BLBMS
