import BLBMS.Panel
/-! Follow the old clear suffix through both pasting and completion. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}


def Shown (a : Graph) (l x : Nat) := l≤x ∧ x<a.length ∧ ClearAt a x

def Traced (u : Graph) (l : Nat) (G : Nat → Nat) (y : Nat) :=
  ∃ x, Shown u l x ∧ G x=y

theorem Shown.band (s : Coherent a) (l : Nat) : Band a l (Shown a l) :=
  ⟨s,fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2,fun _ x y z _ => ⟨x,y,z⟩⟩

theorem ClearAt.goal (s : Form a) (k : ClearAt a x) (h : IsHead a x) :
    ClearAt a (dest a x) := by
  intro z v m
  exact k z (v.propagate (s.star_head (Nat.lt_trans v.1 v.bound) m) s h) m

theorem Spread.band (p : Spread u b G) (l : Nat) :
    Band b (fence G l) (Traced u l G) := by
  refine ⟨p.result,?_,?_,?_,?_⟩
  · rintro _ ⟨x,s,rfl⟩
    exact Nat.le_of_not_lt (mt (p.locations x l).mp (Nat.not_lt_of_ge s.1))
  · rintro _ ⟨_,s,rfl⟩; exact p.bound s.2.1
  · rintro _ ⟨_,s,rfl⟩; exact (p.clear s.2.1).mpr s.2.2
  intro y h k v r
  obtain ⟨x,e,_,rfl⟩ := p.covers k v r
  exact ⟨_,⟨Nat.le_of_not_lt (mt (p.locations x l).mpr (Nat.not_lt_of_ge h)),e,
    (p.clear e).mp v⟩,rfl⟩

structure Overlay (a u b : Graph) (r l t d δ : Nat) (F G : Nat → Nat) : Prop
    extends Panel a u r l t d δ F where
  trace : Spread u b G
  anchor : Freeze u b G l


namespace Overlay
variable (M : Overlay a u b r l t d δ F G)
include M


theorem across : Bridge a b r l (G t) (fence G (l+d)) (G ∘ F) := by
  have T := M.trace
  have k := M.source.beginLt
  refine ⟨M.source,T.opening M.target,M.old.trans M.anchor.same,
    Nat.le_trans M.ahead (T.up _),?_,by rw [Function.comp_apply,M.start],?_,?_⟩
  · intro x h
    rw [Function.comp_apply,M.early h,M.anchor.fixed (Nat.lt_trans h k)]
  · intro x h g
    obtain ⟨Y,U,V⟩ := M.partners h g
    have B := T.ray V
    rw [M.anchor.fixed k,M.anchor.fixed g] at B
    exact ⟨(T.mem V.source M.target.col.bound).mpr Y,(T.locations _ _).mpr U,B⟩
  intro x y h g v k; exact T.lt.mpr (M.ordered h g v k)

theorem suffix (h : Shown a l x) : Shown u (l+d) (F x) := by
  rw [M.lateEq h.1]
  exact ⟨Nat.add_le_add_right h.1 _,M.bound h.2.1,(M.clear h.1 h.2.1).mpr h.2.2⟩

theorem off (h : Shown a l x) :
    (cell a x).depth + (cell b (G t)).depth =
      (cell b ((G ∘ F) x)).depth + (cell a r).depth := by
  rw [Function.comp_apply,M.trace.depth (M.suffix h).2.1,M.trace.depth M.target.col.bound,
    M.base,M.lateEq h.1,M.depth h.1 h.2.1]
  omega

theorem map : BandMap a l (Shown a l) b (fence G (l+d)) (Traced u (l+d) G) (G ∘ F) := by
  refine ⟨Shown.band M.first _,M.trace.band _,fun _ h => ⟨_,M.suffix h,rfl⟩,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    obtain ⟨y,g,k,rfl⟩ := M.late h.1 h.2.1
    exact ⟨y,⟨g,k,(M.clear g k).mp h.2.2⟩,by rw [Function.comp_apply,M.lateEq g]⟩
  · intro x y h k f
    rw [Function.comp_apply,Function.comp_apply,M.lateEq h.1,M.lateEq k.1]
    exact M.trace.lt.mpr (Nat.add_lt_add_right f _)
  · intro x h
    rw [Function.comp_apply,Cell.column,Cell.column,M.trace.depth (M.suffix h).2.1,
      M.lateEq h.1]
    exact (M.kind h.1 h.2.1).symm
  · intro x h
    rw [Function.comp_apply,M.trace.mark (M.suffix h).2.1,M.lateEq h.1,M.mark h.1 h.2.1]
  intro x y h k; have := M.off h; have := M.off k; omega

end Overlay
end BLBMS
