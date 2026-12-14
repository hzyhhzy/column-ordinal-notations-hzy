import Pairing

namespace ZWr
variable {D N i x : Nat} {W : Tbl} {e : Wire}

@[simp] theorem join_h (W e i) : (join W e i).h=e.g := rfl
@[simp] theorem join_tab (W e i) :
    (join W e i).tab=splice e.base W (move e i) := rfl

namespace Pairing
variable (P : Pairing D N W e i)
include P

theorem fresh (x) (hx : x<W.length) :
    ¬ Native (join W e i).tab (e.base.length+x) := by
  have sz := (P.old x hx).size
  have lt := P.left.1
  rw [Native,join_tab,sp_right hx,Wire.post_base]
  omega

theorem tracks (x) (hx : x<W.length) :
    let S := (join W e i).tab
    let k := move e i x
    (S.row k).src=(W.row x).src ∧ (S.row k).cut=(W.row x).cut ∧
      (∀ r, r<(W.row x).base.length → (W.row x).base.grade r ≤ W.grade x →
            (S.row k).f r = move e i ((W.row x).f r)) := by
  dsimp only [join_tab]
  rcases P.split x with ⟨xi,eq⟩|⟨y,_,yb,lo,fy,eq⟩|eq
  · have b := P.left.1
    rw [eq,sp_left (by omega), P.prior _ (by omega)]
    refine ⟨rfl,rfl,?_⟩
    intro r rb _
    exact (move_early e (Nat.lt_trans ((P.old _ hx).old _ rb) xi)).symm
  · subst x
    rw [eq,sp_left yb]
    refine ⟨(P.arrows.src _ yb).symm,(P.arrows.cut _ yb).symm,?_⟩
    rw [P.arrows.base yb,P.arrows.grade yb]
    intro r rb sm
    have hy := P.shape _ yb
    have ly : (e.base.row y).f r<e.base.length := hy.map.bound r rb
    have gr := hy.map.grade rb
    rw [P.arrows.square _ yb _ rb sm]
    exact (P.move_low _ ly (by rw [gr];omega)).symm
  · rw [eq,sp_right hx]
    exact ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem respect : Respect W (join W e i).tab (move e i) where
  bound x hx := by
    have h := P.move_le x
    rw [join_tab,splice_len]
    omega
  inj x _ y _ eq := by rw [←P.retract x,eq,P.retract]
  src x hx := (P.tracks x hx).1
  cut x hx := (P.tracks x hx).2.1
  square x hx := (P.tracks x hx).2.2

theorem no_new_top (hx : x<W.length) (hi : W.grade x=D)
    (alive : Native (join W e i).tab (move e i x)) :
    x<i ∧ move e i x=x ∧ Native W x := by
  rcases P.split x with ⟨xi,eq⟩|⟨y,_,yb,lo,fy,eq⟩|eq
  · refine ⟨xi,eq,hx,?_⟩
    have v := alive.2
    rwa [P.respect.base hx,eq] at v
  · have low : e.base.grade y=D := by rw [←P.arrows.grade yb,fy,hi]
    have d : e.base.grade i≤D := (P.shape i P.left.1).max
    omega
  · rw [eq] at alive
    exact False.elim (P.fresh _ hx alive)

theorem add_right (x) (it : x<W.length) :
    Local D N e.g (join W e i).tab (e.base.length+x) ((W.row x).post (move e i)) := by
  have r := P.old _ it
  have sz := r.size
  have pos := P.left.1
  refine ⟨?_,r.pos,r.max,r.map.comp P.respect,?_,?_,r.marked,r.last⟩
  · rw [Wire.post_base]; omega
  · intro k kt
    have lt := r.old k kt
    have bd := P.move_le ((W.row x).f k)
    rw [Wire.post_f]; omega
  · rw [Wire.post_base]; omega

theorem join_legal : Legal D N (join W e i) := by
  have s : Keeps e.base (join W e i).tab := .cat _ _
  refine .intro P.source.limit ?_ ?_
  · intro j jt
    by_cases lt : j<e.base.length
    · rw [s.prior j lt]
      exact (P.shape _ lt).extend lt s (Nat.le_refl _)
    rw [join_tab,splice_len] at jt
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    have hx : x<W.length := by omega
    rw [join_tab,sp_right hx]
    exact P.add_right _ hx
  · intro j jt
    by_cases lt : j<e.base.length
    · rw [s.prior j lt]
      exact P.source.prev lt
    rw [join_tab,splice_len] at jt
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
    have hx : x<W.length := by omega
    rw [join_tab,sp_right hx,Wire.post_src]
    exact P.oldprev hx

end Pairing
end ZWr
