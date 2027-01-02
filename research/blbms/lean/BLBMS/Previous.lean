import BLBMS.Peel
/-! A predecessor is a chronological prefix. Its visible events are
exactly the events strictly before the new terminal event. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

namespace Frame

structure Previous (p q : Frame) (f : Event) : Prop extends Subread p q where
  last : p.Last f
  absent : ¬q.Live f
  all : ∀ ⦃e⦄, p.Live e → Event.lt p.a e f → q.Live e
  equal : ∀ ⦃e⦄, q.Last e → p.trim e=q

theorem Previous.iff (v : Previous p q f) : q.Live e ↔ p.Live e ∧ Event.lt p.a e f := by
  refine ⟨fun m => ⟨v.live m,?_⟩,fun m => v.all m.1 m.2⟩
  exact (v.last.cases v.left (v.live m)).resolve_left fun t => v.absent (t ▸ m)

theorem Subread.at_same (v : Subread p q) (m : q.tip=p.tip) (l : p.Live e)
    (k : e.atV < q.a.length) (u : ∀ r, e=.slot r → r=p.tip → False) :
    q.Live e := by
  have z : e.base p.a ≤ q.tip := by rw [m]; exact l.row.le
  have t := v.prev l.row z
  cases e with
  | start => exact t
  | slot x =>
    refine ⟨v.same.key.site_eq k ▸ t,fun c => ?_,k⟩
    have h := (v.same.key.kind k).trans c
    have y : site p.a x=x := IsCol.site_eq ⟨l.2.2,h⟩
    have n : x ≠ q.tip := fun w => u _ rfl (w.trans m)
    change site p.a x ≤ _ at z
    rw [y] at z
    exact v.back (y ▸ l.1) (Nat.lt_of_le_of_ne z n) (l.2.1 h)

theorem Last.start (v : q.Last (.start r)) : r=q.tip ∧ q.shut=false ∧ r+1=q.a.length := v

theorem AtHead.prev (d : p.AtHead x) : Previous p (p.beforeAt x) (.slot x) := by
  have b := d.previous
  have e := d.prefix_len
  have w := b.same
  have h : p.tip < (p.beforeAt x).a.length := by rw [e]; exact d.lt
  refine ⟨b,d.last,fun m => by have := m.2.2; omega,?_,?_⟩
  · intro i g k
    have a : i.atV < x := by
      rcases k with t|⟨l,t⟩
      · rw [d.last.base d.ok] at t
        exact Nat.lt_trans (g.older d.ok (.inr rfl) t) d.lt
      rw [d.last.base d.ok] at l
      cases i with
      | start r => exact Nat.lt_of_le_of_lt (Nat.le_of_eq l) d.lt
      | slot y =>
        change slotLt (site p.a y) y x at t
        change site p.a y=p.tip at l
        exact t.2.resolve_left (fun u => Nat.ne_of_lt d.lt (l.symm.trans u.symm))
    refine b.at_same rfl g (e.symm ▸ a) ?_
    rintro r rfl rfl
    rcases k with l|⟨_,t⟩
    · have g := d.last.base d.ok
      have q := d.ok.column.site_eq
      change site p.a p.tip < site p.a x at l
      exact Nat.lt_irrefl _ (q ▸ (show site p.a x=p.tip from g) ▸ l)
    exact t.1 d.ok.column.site_eq.symm
  intro i k
  have v := k.live b.right
  have W := b.live v
  have z : i.base p.a=p.tip := (w.key.base_eq (v.bound b.right)).trans (k.base b.right)
  have j : closing p.a i=false := by
    have T := k.shut b.right
    cases i
    · rfl
    exact (w.key.kind v.2.2).trans T
  have t : p.Edge i=x := by
    cases i with
    | start r => exact k.start.2.2.trans e
    | slot y =>
      have l := v.2.2
      have A : IsHead p.a y := ⟨W.2.2,j⟩
      have B := w.key.head l A
      obtain ⟨o,_,z⟩ := k.heads b.right B
      have r := (w.key.mem l).mpr o
      have t := head_disjoint r d.endData.1 (e ▸ l)
      have N : ¬p.Enter y := fun u => Nat.not_lt_of_ge (Nat.le_of_lt (head_mem r).1) u.1
      rw [edge_head A N,w.through_eq (e.symm ▸ t)]
      exact z.trans e
  rw [trim,t,z,j]; rfl

end Frame
end BLBMS
