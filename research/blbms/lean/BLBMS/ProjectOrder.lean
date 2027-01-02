import BLBMS.Subread
/-! Projecting twice agrees with projecting directly. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Same.through_eq (s : Same a b b.length) (w : past a x ≤ b.length) :
    past a x = past b x := by
  by_cases t : past a x < b.length
  · exact s.key.past_eq t
  have l := past_le b x
  by_cases h : past b x < b.length
  · exact (s.key.symm.past_eq h).symm
  omega

namespace Frame

theorem Last.edge (h : p.Last e) (s : Ok p) : p.Edge e=p.a.length := by
  cases e with
  | start => exact h.2.2
  | slot x =>
    have n := h.no_entry s
    rcases h with ⟨rfl,_⟩|⟨k,_,w⟩
    · exact (edge_end p s.column).trans s.final
    exact (edge_head (s.column.head k) n).trans w

theorem Last.shut (h : p.Last e) (s : Ok p) : closing p.a e=p.shut := by
  cases e with
  | start => exact h.2.1.symm
  | slot x =>
    rcases h with ⟨rfl,f⟩|⟨k,j,_⟩
    · exact s.column.kind.trans f.symm
    exact (s.column.head k).kind.trans j.symm

theorem Last.trim (h : p.Last e) (s : Ok p) : p.trim e=p := by
  rw [Frame.trim,h.edge s,h.base s,h.shut s,List.take_length]

namespace Subread
variable (U : Subread p q)
include U

theorem cuts (h : q.Last e) (v : p.Live (.slot x)) (l : Event.lt p.a (.slot x) e) :
    (past p.a x ≤ q.a.length ∧ ¬p.Enter x) ∨ (p.Enter x ∧ q.Enter x) := by
  have c := U.earlier h v l
  have m := (U.same.key.base_eq (h.live U.right |>.bound U.right)).trans (h.base U.right)
  rcases l with u|⟨t,y⟩
  · have o : site p.a x < q.tip := m ▸ u
    rcases v.before_site U.left U.row o with j|⟨_,k⟩
    · exact .inl ⟨Nat.le_trans j (Nat.le_of_lt U.right.column.bound),
        fun w => Nat.not_lt_of_ge (Nat.le_trans j U.row.le) w.2⟩
    exact .inr ⟨k,(U.same.key.within U.right.column.bound).mp
      (Within.right k (v.older U.left U.row o) U.row.le)⟩
  have d : site p.a x = q.tip := t.trans m
  cases e with
  | start => contradiction
  | slot i =>
    change slotLt (site p.a x) x i at y
    have r := (v.position U.left).mem y.1
    have w : x ∈ heads p.a q.tip := d ▸ r
    left
    constructor
    · rcases h with ⟨_,j⟩|⟨b,_,_⟩
      · exact Nat.le_trans (head_within w).nested (Nat.le_of_eq (U.endOk j).2)
      have b' := (U.same.key.mem (head_within b).bound).mpr b
      have := (head_mem b).1
      exact Nat.le_trans (head_disjoint w b' (y.2.resolve_left (by omega)))
        (Nat.le_of_lt (head_within b).bound)
    intro X
    have H : p.On p.tip := .inr rfl
    have t := Nat.lt_trans (head_mem w).1 X.1
    apply Nat.not_lt_of_ge _ X.2
    rcases h with ⟨_,j⟩|⟨b,_,_⟩
    · exact Nat.le_trans (head_within w).nested (U.row.cross U.left H t (U.endOk j).1)
    have b' := (U.same.key.mem (head_within b).bound).mpr b
    have := (head_mem b).1
    exact Nat.le_trans (head_disjoint w b' (y.2.resolve_left (by omega)))
      (Nat.le_of_lt (U.row.to_left U.left t H b'))

theorem length (h : q.Last e) (v : p.Live f) (l : Event.lt p.a f e) :
    q.Edge f=p.Edge f := by
  cases f with
  | start => rfl
  | slot x =>
    have k := (U.earlier h v l).2.2
    have n := U.same.key.kind k
    have m := U.same.key.within U.right.column.bound (i:=x)
    rcases U.cuts h v l with ⟨t,o⟩|⟨t,o⟩
    · have b : ¬q.Enter x := fun j => o
        (by
          have u := m.mpr j
          rcases U.row with f|E
          · exact u.older f U.left.column.bound
          rw [E] at u; exact u)
      simp only [Edge,n,←U.same.through_eq t]
      simp only [Enter,Within] at o b
      rw [←U.same.through_eq t] at b
      rw [if_neg o,if_neg b]
    have d : ¬IsCol p.a x := by
      intro a
      have z := v.2.1 a.kind
      exact z.elim (fun r => Nat.not_lt_of_ge r t.2) fun r => Nat.ne_of_lt t.1 r.1
    have g := (vertex v.2.2).resolve_left d
    rw [edge_enter (U.same.key.head k g) o,edge_enter g t]

theorem project (h : q.Last e) (v : p.Live f) (l : Event.lt p.a f e) :
    q.trim f=p.trim f := by
  have c := U.earlier h v l
  have w := c.bound U.right
  have z : closing q.a f=closing p.a f := by
    cases f
    · rfl
    exact (U.same.key.kind w).symm
  rw [trim,trim,z,←U.same.key.base_eq w,←U.length h v l, (U.same.down (c.fits U.right)).take]
end Subread

end Frame
end BLBMS
