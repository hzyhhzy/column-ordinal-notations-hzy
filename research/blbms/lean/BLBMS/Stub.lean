import BLBMS.StarTrial
/-! Reading the bare head in place of the last marked head. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

namespace Frame.AtHead
variable (d : p.AtHead x)
include d


theorem clipped : Clip p.a (p.bareAt x).a :=
  (unstar_clip d.endData.2.2).trans (Clip.take _ _)

theorem before_stub : Previous (p.bareAt x) (p.beforeAt x) (.slot x) := by
  rw [← d.beforeBare]
  exact AtHead.prev ⟨d.bare.1,d.bare.2.2.1,d.bare.2.1⟩

theorem from_stub (l : (p.bareAt x).Live e) : p.Live e := by
  rcases d.bare.2.1.cases d.bare.1 l with rfl|h
  · exact d.last.live d.ok
  exact d.prev.live (d.before_stub.all l h)

theorem order_stub (l : (p.bareAt x).Live e) (k : (p.bareAt x).Live f)
    (v : Event.lt (p.bareAt x).a e f) : Event.lt p.a e f :=
  (d.clipped.lt_iff (l.bound d.bare.1) (k.bound d.bare.1)).mpr v

theorem entry_stub (v : (p.bareAt x).Enter i) : p.Enter i :=
  (d.clipped.within d.bare.1.column.bound).mpr v

end Frame.AtHead

#print axioms Frame.AtHead.from_stub
#print axioms Frame.AtHead.order_stub
end BLBMS
