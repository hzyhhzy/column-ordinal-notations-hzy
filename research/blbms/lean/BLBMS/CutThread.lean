import BLBMS.RestrictThread
/-! A matched pair of chronological prefixes is a matched reading. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}

namespace Thread
variable (A : Thread p q r l t m K L F c)
include A


theorem cut_ends (h : TailEvent r K e) (d : p.Live e) (w : l=past (p.trim e).a r) :
    (p.trim e).Closed r := by
  rcases h with rfl|k
  · exact .inr ⟨A.left.col.site_eq.symm,A.left.col.kind⟩
  have v := A.src.lo k
  have r' := (d.edge A.start).1
  have Z : l < (p.trim e).a.length := by rw [d.size A.start]; omega
  have L := (A.alive d).symm.key.past_eq (by omega : past (p.trim e).a r < (p.trim e).a.length)
  have P := A.tail_row (.inr k) d
  rcases P with t|t
  · have O : e.atV < past p.a r := by
      cases e with
      | start i => rw [Event.atV,show i = r from t]; exact past_gt A.left.col.bound
      | slot x =>
        have W : Slot p.a r x := (show site p.a x=r from t) ▸ d.position A.start
        rcases W.position with rfl|z
        · exact past_gt A.left.col.bound
        exact (head_mem z).2.1
    omega
  exact .inl (by rw [←w]; exact A.src.lo t)

theorem cut_follows (d : p.Live e) (h : c=true) (v : (p.trim e).tip=r) :
    (p.trim e).shut=false := by
  cases e with
  | start => rfl
  | slot i =>
    change site p.a i=r at v
    rcases vertex d.2.2 with f|f
    · have g := f.site_eq.symm.trans v
      exact (A.post_open h (g ▸ d.2.1 f.kind)).elim
    exact f.kind

theorem close_equal (h : TailEvent r K e) :
    Frame.closing q.a (e.push F)=Frame.closing p.a e := by
  rcases h with rfl|g
  · simp only [Event.push,A.root,Frame.closing,A.right.col.kind,A.left.col.kind]
  cases e with
  | start => rfl
  | slot => exact (A.kind g).symm

theorem restrict (h : TailEvent r K e) (d : p.Live e) :
    Thread (p.trim e) (q.trim (e.push F)) r l t m
      (fun x => K x ∧ x<(p.trim e).a.length)
      (fun y => L y ∧ y<(q.trim (e.push F)).a.length) F c := by
  have V := (A.forward h d).2
  have J := A.short h d
  refine ⟨J,d.project A.start,V.project A.finish,A.wide,?_,?_,
    (A.row_of (A.tail_stays h) d).2,A.close_equal h,A.cut_ends h d,A.cut_follows d⟩
  · apply A.reaches.imp_right
    have z := J.right.col.bound
    rw [V.size A.finish] at z
    rw [←(V.same A.finish).key.vis z]
    exact id
  rcases A.tail_row h d with u|u
  · exact .inl u
  refine .inr ⟨u,?_⟩
  rw [d.size A.start]
  exact Nat.lt_of_le_of_lt (Event.base_le _ _) (d.edge A.start).1

#print axioms Thread.restrict

end Thread
end BLBMS
