import Top

namespace ZWr
variable {X T Y : Col} {α β η : Env} {D N i p a : Nat} {V W : Tbl}
  {e : Wire} {Q : Family D}

theorem unpack {d k : Nat} (eq : pack T α d = pack T β d)
    (lt : k<d) (it : i<T.tab.length) (g : T.tab.grade i=k+3) :
    α k i=β k i := by
  induction d with
  | zero => omega
  | succ d ih =>
    have fst : pack T α d=pack T β d :=
      congrArg (@Prod.fst (Bundle d) (Nat → Value d)) eq
    by_cases kd : k<d
    · exact ih fst kd
    have same : k=d := by omega
    subst k
    have snd := congrFun (congrArg (@Prod.snd (Bundle d) (Nat → Value d)) eq) i
    simpa [pack,it,g] using snd

theorem Pass.congr (h : Pass D Q V α e)
    (ok : ∀ k j, j<e.base.length → e.base.grade j=k+3 → k+3<D →
          α k (e.f j)=β k (e.f j))
    (live : ∀ j, j<e.base.length → Native W (e.f j) → Native V (e.f j)) :
    Pass D Q W β e := by
  have pk : ∀ l, l≤D-3 →
        pack e.src (pull α e.f) l = pack e.src (pull β e.f) l := by
    intro d dD
    apply pack_congr
    intro k i kd it hi
    exact ok k i it hi (by omega)
  refine ⟨h.good,?_,?_⟩
  · intro k j nj lev m
    rw [← ok k j nj.1 lev m,← pk k (by omega)]
    exact h.mid k j nj lev m
  · intro j nt g nw
    rw [← pk _ (Nat.le_refl _)]
    exact h.high j nt g (live j nt.1 nw)

theorem Keeps.reflect (s : Keeps V W) {i} (vi : i<V.length) (m : Native W i) :
    Native V i :=
  ⟨vi,by rw [←s.prior _ vi];exact m.2⟩

theorem Pass.extend (h : Pass D Q V α e)
    (r : Respect e.base V e.f) (s : Keeps V W) (same : Agree V.length α β) :
    Pass D Q W β e :=
  h.congr (fun k _ jt _ _ => same k _ (r.bound _ jt))
    (fun _ jt => s.reflect (r.bound _ jt))

def patchEnv (T : Col) (α η : Env) : Env :=
  fun k j => if j<T.tab.length then α k j else η k j

theorem patch_old (T α η) : Agree T.tab.length α (patchEnv T α η) :=
  fun _ _ lt => (if_pos lt).symm

theorem patch_tail (E : Ext D N T Y p a) (tail : Tail D Q T Y η)
    (pre : ∀ k i, i<p → T.tab.grade i=k+3 → k+3<D → α k i=η k i)
    (low : pack T η (a-3)=pack T α (a-3)) : Tail D Q T Y (patchEnv T α η) := by
  intro j jt yj
  apply (tail j jt yj).congr _ (fun _ _ live => live)
  intro k x xl g kd
  let z := (Y.tab.row j).f x
  change η k z=if z<T.tab.length then α k z else η k z
  split
  · rename_i zh
    have grade : T.tab.grade z=k+3 := by
      rw [← E.keep.grade zh]
      exact ((E.legal.shape _ yj).map.grade xl).trans g
    rcases E.scope _ jt yj x xl with lt | small | big
    · exact (pre k z lt grade kd).symm
    · have bound : T.tab.grade z<a := small.2
      exact unpack low (by omega) zh grade
    · exact False.elim ((Nat.not_le_of_lt zh) big)
  · rfl

theorem agree_down (s : Agree p α β) (h : i≤p) : Agree i α β :=
  fun k _ it => s k _ (Nat.lt_of_lt_of_le it h)

theorem keep_mark (ok : Correct D N T α) (s : Keeps T.tab W)
    (eq : Agree T.tab.length α β)
    {k j} (jt : j<T.tab.length) (nat : Native W j)
    (lev : W.grade j=k+3) (kd : k+3<D) : β k j=value D N β j k := by
  rw [←eq _ _ jt,ok.mark k j (s.reflect jt nat) ((s.grade jt).symm.trans lev) kd]
  exact value_local _ _ _ (agree_down eq (Nat.le_of_lt jt))

theorem correct_patch (ok : Correct D N T α) (E : Ext D N T Y p a)
    (tail : Tail D (profile D N) T Y η)
    (pre : ∀ k i, i<p → T.tab.grade i=k+3 → k+3<D → α k i=η k i)
    (low : pack T η (a-3)=pack T α (a-3)) :
    Correct D N Y (patchEnv T α η) := by
  have same := patch_old T α η
  refine ⟨E.legal,?_,?_⟩
  · intro j yj
    by_cases jt : j<T.tab.length
    · rw [E.keep.prior _ jt]
      exact (ok.row j jt).extend (ok.legal.shape _ jt).map E.keep same
    · exact patch_tail E tail pre low j (Nat.le_of_not_lt jt) yj
  · intro k j nat
    have lt : j<T.tab.length := by
      exact Nat.lt_of_not_le (fun ge => E.fresh j ge nat.1 nat)
    exact keep_mark ok E.keep same lt nat

/-- Once accessibility is known at this whole height, every native
membership test at this height follows by applying it to an extension. -/
theorem sound_of_correct (ok : Correct D N X α)
    (all : ∀ (Y : Col) (η : Env), Y.h=X.h → Correct D N Y η → Acc Child Y) :
    Sound D N X α := by
  refine ⟨all _ _ rfl ok,?_,?_⟩
  · intro k j nat lev kd
    rw [ok.mark k j nat lev kd]
    intro Y η E agree pk tail
    exact all _ _ E.same (correct_patch ok E tail (fun l _ lt _ _ => agree l _ lt)
      (by rw [Nat.add_sub_cancel]; exact pk))
  · intro j nat top
    have bd := (ok.legal.shape.native nat).2.2.2 top
    rw [profile_at _ bd]
    intro Y η E pk tail
    apply all _ _ E.same
    refine correct_patch ok E tail ?_ pk
    intro k i ij lev kd
    exact (unpack pk (by omega) (Nat.lt_trans ij nat.1) lev).symm

end ZWr
