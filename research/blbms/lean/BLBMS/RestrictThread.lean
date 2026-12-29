import BLBMS.Tip
/-! Restriction to a retained reading. The bit deciding whether to
take a bare root or a full block agrees on the two sides. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}

namespace Thread
variable (A : Thread p q r l t m K L F c)
include A


theorem alive (d : p.Live e) : Same p.a (p.trim e).a (p.trim e).a.length := by
  rw [d.size A.start]; exact d.same A.start

theorem joint_edge (u : K e.atV) :
    ∃ o, p.Edge e=EdgeAt p.a o e.atV ∧ q.Edge (e.push F)=EdgeAt q.a o (F e.atV) := by
  cases e with
  | start => exact ⟨false,rfl,rfl⟩
  | slot i =>
    change K i at u
    rcases vertex (A.src.bound u) with h|h
    · exact ⟨true,Frame.edge_end p h,Frame.edge_end q (A.col u h)⟩
    by_cases v : p.Enter i
    · exact ⟨false,Frame.edge_enter h v,Frame.edge_enter (A.head u h) ((A.enter u).mpr v)⟩
    exact ⟨true,Frame.edge_head h v,Frame.edge_head (A.head u h) (mt (A.enter u).mp v)⟩

theorem short (h : TailEvent r K e) (d : p.Live e) :
    Stitch (p.trim e).a (q.trim (e.push F)).a r l t m
      (fun x => K x ∧ x<(p.trim e).a.length)
      (fun y => L y ∧ y<(q.trim (e.push F)).a.length) F c := by
  have v := (A.forward h d).2
  have B : Same q.a (q.trim (e.push F)).a (q.trim (e.push F)).a.length := by
    rw [v.size A.finish]; exact v.same A.finish
  have M := A.alive d
  rcases h with rfl|u
  · have E : (p.trim (.slot r)).a.length=past p.a r :=
      (d.size A.start).trans (Frame.edge_end _ A.left.col)
    have Y : (q.trim (Event.push F (.slot r))).a.length=past q.a t :=
      (v.size A.finish).trans (by rw [Event.push,A.root,Frame.edge_end _ A.right.col])
    apply A.shorten M B (by rw [E]; exact A.left.inside)
      (by rw [Y]; exact A.right.inside) A.wide
    · apply A.piece M B
      · rw [E]
        exact pinned_of A.left_form (A.old_on.clear A.start)
          (fun g => (A.left.col.clear A.left_form g).elim)
          (past_gt A.left.col.bound) (Nat.le_refl _) (.inr rfl)
      · rw [Y]
        exact pinned_of A.right_form (A.new_on.clear A.finish)
          (fun g => (A.right.col.clear A.right_form g).elim)
          (past_gt A.right.col.bound) (Nat.le_refl _) (.inr rfl)
      intro x u; rw [E,Y]; exact (A.inside u).symm
    · rw [E]; exact id
    rw [E,Y]; exact fun k => (A.ends k.symm).symm
  obtain ⟨o,g,k⟩ := A.joint_edge u
  exact A.through M B A.wide u ((d.size A.start).trans g) ((v.size A.finish).trans k)

end Thread
end BLBMS
