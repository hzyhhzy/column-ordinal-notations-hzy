import BLBMS.Weld
/-! A complete pre-cut trial from the original reading to the next
auxiliary column. -/
namespace BLBMS.Ordinary
set_option autoImplicit false
variable {o : Ordinary} {x y z i j k n : Nat} {a b u : Graph} {F G : Nat → Nat}
  {p q : Frame}


def aux (o : Ordinary) (k : Nat) (b : Graph) (G : Nat → Nat) : Frame :=
  ⟨b,G (o.target k),false⟩

namespace Base
variable (h : Base o)
include h

theorem warm (d : Built (o.pending k) b o.v G) : (o.aux k b G).Ok := by
  have C := (h.pending k).col
  exact ⟨d.done,d.trace.col C,d.trace.terminal C.bound (h.pending k).terminal,
    (d.trace.clear C.bound).mpr (fun _ m => h.paths h.exposed k m)⟩

theorem cut_at : Pivot o.proto o.r o.q o.pivot :=
  by
    rcases h.cases_q with ⟨g,k,_⟩|⟨_,u,f,_⟩
    · exact .inl ⟨g,k⟩
    exact .inr ⟨u.symm,u ▸ f⟩

theorem advance (d : Built (o.pending (k+1)) b o.v G) (v : Built (o.pending k) a o.v F)
    (e : Earlier a b F G (o.pending k).length) :
    Weld o.front (o.aux k a F) (o.aux (k+1) b G) o.pivot o.r o.q
      (G (o.target k)) (fence G (o.q+(k+1)*o.width))
      (Shown o.proto o.q) (Traced (o.pending (k+1)) (o.q+(k+1)*o.width) G)
      (G ∘ o.shift (k+1)) false := by
  have U := (h.built k d).install h.old_ok h.on d.done h.closing (h.screen d)
  rw [h.shift_late k h.qt] at U
  exact ⟨U,h.cut_at,h.warm v,e.same,e.agree (h.pending k).col.bound,rfl,
    e.size.trans (congrArg (fence G) (h.hole k))⟩

theorem advance_star (d : Built (o.pending (k+1)) b o.v G)
    (m : x∈heads o.a o.t) (w : x<o.v) (j : Ray o.a x o.r z true) :
    Ray b ((G ∘ o.shift (k+1)) x) o.r z true := by
  have B := d.trace.ray ((h.pending _).star m w j)
  rw [d.fixed h.rv,d.fixed (Nat.lt_of_le_of_lt (j.index h.form.toForm) w)] at B
  rw [Function.comp_apply,h.shift_late k (Nat.le_trans h.qt (Nat.le_of_lt (head_mem m).1))]
  exact B

theorem short_proto : Same o.proto (o.raw 0) (o.raw 0).length := by
  have V : (o.raw 0).length=o.t := by simpa [target] using h.raw_len 0
  rw [V,raw_zero]
  exact (h.prefix.symm.down (Nat.le_of_lt h.tv)).trans
    (prefix_same (Nat.le_of_lt h.tcol.bound)).symm

theorem raw0 : (o.raw 0).length=o.t := by simpa [target] using h.raw_len 0

theorem unroll (k : Nat) :
    Panel (o.raw 0) (o.raw (k+1)) o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) (o.shift (k+1)) := by
  have E : Same (o.pending (k+1)) (o.raw (k+1)) (o.raw (k+1)).length :=
    (Same.forward (o.raw_pending _) (Nat.le_refl _)).symm
  exact (h.panel k).crop h.short_proto E (by rw [h.raw0];exact h.qt)
    (by rw [h.raw0,h.raw_len];rfl)
end Base

end BLBMS.Ordinary
