import BLBMS.ProjectOrder
/-! Project a header either to the instant of reading, or to its
whole physical block. In the second case the hidden part can be
nonempty even though the input and output matrices coincide. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

theorem ClearAt.exposed (m : ClearAt a x) (g : ¬marked a x) (l : a.length=x+1) :
    Exposed a := by
  intro z t k
  have h : z<x := Nat.lt_of_le_of_ne (by omega) fun v => g (v ▸ k)
  exact Nat.lt_of_not_ge fun u => m _ ⟨h,by omega⟩ k

namespace Frame
def block (p : Frame) (x : Nat) : Frame :=
  ⟨p.a.take (past p.a x),site p.a x,false⟩

def Hide (p q : Frame) (x : Nat) :=
  Ok p ∧ IsHead p.a x ∧ p.Enter x ∧ q=p.block x

def Bare (p : Frame) (x : Nat) :=
  p.Last (.slot x) ∧ IsHead p.a x ∧ ¬marked p.a x ∧ p.a.length=x+1

def Star (p : Frame) (x : Nat) :=
  p.Last (.slot x) ∧ IsHead p.a x ∧ marked p.a x

def Blank (p : Frame) := p.Last (.start p.tip)
def ReadyEnd (p : Frame) := p.shut=true

theorem Live.block_eq (_u : p.Live (.slot x)) (h : IsHead p.a x) (m : ¬ p.Enter x) :
    p.block x=p.trim (.slot x) := by
  rw [trim,edge_head h m,closing,h.kind]; rfl

theorem Hide.eq (c : p.Hide q x) : q.a=p.a := by
  obtain ⟨s,_,v,rfl⟩ := c
  simp [block,v.final s]

theorem Hide.read (c : p.Hide q x) : Subread p q ∧ q.Last (.slot x) := by
  have e := c.eq
  obtain ⟨s,h,v,rfl⟩ := c
  have w := v.visible s h
  have l := w.1
  have a : past p.a (site p.a x) = p.a.length :=
    Nat.le_antisymm (past_le _ _) (Nat.le_trans (Nat.le_of_eq (v.final s).symm)
      (h.site_eq.symm ▸ (h.attached s.form.scope).nested))
  have k : Ok (p.block x) := by
    refine ⟨e.symm ▸ s.valid,?_,?_,?_⟩
    · rw [e]; exact l.col s
    · rw [e]; exact a
    rw [e]; exact l.clear s
  refine ⟨⟨s,k,?_,l,by intro d; contradiction⟩,.inr ⟨?_,rfl,?_⟩⟩
  · rw [e]
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩
  · rw [e]; change x ∈ heads p.a (site p.a x); rw [h.site_eq]; exact h.at_owner s.form.scope
  rw [e]; exact v.final s

theorem Hide.clean (c : p.Hide q x) : ¬marked p.a x :=
  c.1.clear x c.2.2.1

theorem Live.whole (u : p.Live (.slot x)) (s : Ok p) (h : IsHead p.a x) :
    Subread p (p.block x) ∧ (p.block x).Last (.slot x) := by
  by_cases g : p.Enter x
  · exact Hide.read ⟨s,h,g,rfl⟩
  rw [u.block_eq h g]
  exact ⟨u.restrict s,u.terminal s⟩

theorem Last.base_head (h : p.Last (.slot x)) (s : Ok p) (m : IsHead p.a x) :
    owner p.a x=p.tip :=
  m.site_eq.symm.trans (h.base s)

theorem Last.heads (h : p.Last (.slot x)) (s : Ok p) (m : IsHead p.a x) :
    x ∈ BLBMS.heads p.a p.tip ∧ p.shut=false ∧ past p.a x=p.a.length :=
  h.resolve_left fun v => m.not_col (v.1.symm ▸ s.column)

theorem Last.expose (h : p.Last e) (s : Ok p) (z : ¬marked p.a e.atV)
    (l : p.a.length=e.atV+1) : Exposed p.a :=
  ((h.live s).clear s).exposed z l

theorem Blank.expose (h : Blank p) (s : Ok p) : Exposed p.a :=
  Last.expose h s (s.column.clear s.form) h.2.2.symm

theorem Bare.expose (h : Bare p x) (s : Ok p) : Exposed p.a :=
  h.1.expose s h.2.2.1 h.2.2.2

end Frame
end BLBMS
