import Replace

namespace ZWr
variable {W : Tbl} {e t : Wire} {D N p i b : Nat} {X : Col} {α : Env} {Q : Family D}

namespace Pairing
variable (P : Pairing D N W e p)
include P

theorem pass (v : Pass D Q W α t) (s : Respect t.base W t.f) :
    Pass D Q (join W e p).tab (carry e p α) (t.post (move e p)) := by
  have eq : pull (carry e p α) (t.post (move e p)).f=pull α t.f :=
    P.transfer_all _
  refine ⟨v.good,?_,?_⟩
  · intro k j nt lev kd
    rw [eq]
    change α k (undo e p (move e p (t.f j))) t.src (pack t.src (pull α t.f) k)
    rw [P.retract]
    exact v.mid k j nt lev kd
  · intro j nt lev on
    obtain ⟨_,same,live⟩ :=
      P.no_new_top (s.bound j nt.1) ((s.grade nt.1).trans lev) on
    rw [eq,Wire.post_f,same]
    exact v.high j nt lev live

theorem tail (v : ∀ j, j<W.length → Pass D Q W α (W.row j)) :
    Tail D Q e.src (join W e p) (carry e p α) := by
  intro j jt yj
  change e.base.length ≤ j at jt
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le jt
  rw [join_tab,splice_len] at yj
  have h : y<W.length := by omega
  rw [join_tab,sp_right h]
  exact P.pass (v _ h) (P.old _ h).map

theorem left_of_bottom (eq : e.base.grade p=2)
    (v : ∀ j, j<W.length → Pass D Q W α (W.row j))
    (j) (jt : j<e.base.length) :
    Pass D Q (join W e p).tab (carry e p α) ((join W e p).tab.row j) := by
  have w := P.recovered eq
  have y : Keeps e.base (join W e p).tab := P.ext.keep
  have bw := Nat.lt_of_lt_of_le jt w.len
  have z := (P.terminal eq).2
  rw [y.prior _ jt,←w.prior _ jt]
  apply (v _ bw).congr
  · intro k i it _ _
    exact P.transfer_old k _ (Nat.lt_of_lt_of_le ((P.old j bw).old i it) (by omega))
  · intro i it nat
    have lt := (P.old j bw).old i it
    exact w.native (y.reflect (by omega) nat)

end Pairing

theorem bottom_preserved {j} (ok : Correct D N X α) (_it : j<X.tab.length)
    (P : Pairing D N X.tab (X.tab.row j) p)
    (lo : (X.tab.row j).base.grade p=2) :
    Correct D N (join X.tab (X.tab.row j) p) (carry (X.tab.row j) p α) := by
  have E := P.ext
  have w := P.recovered lo
  have endpt := (P.terminal lo).2
  refine ⟨P.join_legal,?_,?_⟩
  · intro x xt
    by_cases lt : x<(X.tab.row j).base.length
    · exact P.left_of_bottom lo ok.row x lt
    · exact P.tail ok.row x (Nat.le_of_not_lt lt) xt
  · intro k x nat lev kd
    have lt : x<(X.tab.row j).base.length :=
      Nat.lt_of_not_le (fun ge => E.fresh x ge nat.1 nat)
    rw [E.keep.grade lt] at lev
    have xp : x<p := by
      by_cases eq : x=p
      · subst x; change (X.tab.row j).base.grade p=k+3 at lev;omega
      · omega
    have nv := w.native (E.keep.reflect lt nat)
    have level := (w.grade lt).trans lev
    have agree : Agree p α (carry (X.tab.row j) p α) := P.transfer_old
    rw [←agree k _ xp,ok.mark k x nv level kd]
    exact value_local _ _ _ (agree_down agree (Nat.le_of_lt xp))

theorem return_good (d : 3≤D) (ok : Correct D N X α) (two : X.h=2)
    (small : BelowTwo X.tab b)
    (ih : ∀ z, z<b → ∀ (Y : Col) (β : Env), Y.h=2 → Correct D N Y β →
      BelowTwo Y.tab z → Acc Child Y)
    (jt : i<X.tab.length) :
    Acc Child (back X.tab (X.tab.row i)) := by
  let r := X.tab.row i
  have v := ok.row i jt
  unfold back
  cases cut : (X.tab.row i).cut with
  | none => exact v.good
  | some p =>
    dsimp only
    split
    · rename_i eq
      have P := pairing ok.legal two jt cut eq
      have E := P.ext
      have lo : 2≤r.base.grade p := (P.shape _ P.left.1).pos
      have hi : r.base.grade p≤D := (P.shape _ P.left.1).max
      have hold := P.toHit.at_grade (Nat.le_refl p)
      show Acc Child (join X.tab r p)
      by_cases bottom : r.base.grade p=2
      · have pb := small i jt p cut eq P.right (hold.symm.trans bottom)
        exact ih p pb _ _ (P.terminal bottom).1 (bottom_preserved ok jt P bottom)
          (P.bottom bottom)
      by_cases top : r.base.grade p=D
      · have tr := (v.high p P.left top (by rw [eq];exact P.right)).2
        rw [eq,profile_at _ ((ok.legal.shape.native P.right).2.2.2
          (hold.symm.trans top))] at tr
        rw [show (X.tab.row i).base.grade p=D from top] at E
        exact tr _ _ E (P.transfer_pack (by change D-3+3≤r.base.grade p;omega))
          (P.tail ok.row)
      · let k := r.base.grade p-3
        have level : r.base.grade p=k+3 := by unfold k;omega
        have kd : k+3<D := by omega
        have tr := v.mid k p P.left level kd
        rw [eq,ok.mark k p P.right (hold.symm.trans level) kd] at tr
        rw [show (X.tab.row i).base.grade p=k+3 from level] at E
        exact tr _ _ E P.transfer_old (P.transfer_pack (Nat.le_of_eq level.symm))
          (P.tail ok.row)
    · exact v.good

theorem two_good (d : 3≤D) (two : X.h=2) (ok : Correct D N X α) :
    Acc Child X := by
  suffices t : ∀ b (Y : Col) (β : Env), Y.h=2 → Correct D N Y β →
      BelowTwo Y.tab b → Acc Child Y from t _ _ _ two ok (below_two _)
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro Y β y ok' lt
    constructor
    intro Z ch
    cases ch with
    | grow high _ => omega
    | one _ =>
      constructor
      intro C h
      cases h <;> simp [seed] at *
    | ret _ jt => exact return_good d ok' y lt ih jt

end ZWr
