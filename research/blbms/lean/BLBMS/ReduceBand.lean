import BLBMS.Ends
/-! A prefix substitution restricts to the prefix through any retained
vertex. The shared closing event is handled as a cut at the boundary. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


theorem Same.whole_end (p : Same a b b.length) (h : b.length ≤ past a x) :
    past b x=b.length := by
  refine Nat.le_antisymm (past_le _ _) (Nat.le_of_not_lt ?_)
  intro e
  have := p.symm.key.past_eq e
  omega

theorem Opening.restrict (s : Opening a r l) (p : Same a b b.length) (h : l ≤ b.length) :
    Opening b r l := by
  have v := Nat.lt_of_lt_of_le s.beginLt h
  refine ⟨p.key.col v s.col,s.beginLt,h,?_,?_,?_⟩
  · apply Nat.le_of_not_lt
    intro e
    have := p.symm.key.past_eq (Nat.lt_of_lt_of_le e h)
    have := s.inside
    omega
  · intro e
    rw [←p.key.depth e,←p.key.depth v]
    exact s.first (Nat.lt_of_lt_of_le e p.left)
  intro i e u
  rw [←p.key.depth u,←p.key.depth v]
  exact s.floor e (Nat.lt_of_lt_of_le u p.left)

variable {a' b' : Graph}

theorem Bridge.restrict (S : Bridge a b r l t m F) (f : Form b)
    (p : Same a a' a'.length) (q : Same b b' b'.length) (u : l ≤ a'.length) (v : m ≤ b'.length) (h : l ≤ m) :
    Bridge a' b' r l t m F := by
  have J := p.down u
  have A := q.down v
  have E : l ≤ b'.length := Nat.le_trans h v
  refine ⟨S.left.restrict p u,S.right.restrict q v,J.symm.trans
    (S.saved.trans (q.down E)),S.rise,S.early,S.root,?_,?_⟩
  · intro x h g
    obtain ⟨H,R,T⟩ := S.prior ((J.key.mem g).mpr h) g
    exact ⟨(A.key.mem R).mp H,R,A.ray f T R⟩
  intro x y h g w d
  exact S.line ((J.key.mem (Nat.lt_trans w d)).mpr h) ((J.key.mem d).mpr g) w d

namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S

theorem shorten (p : Same a a' a'.length) (q : Same b b' b'.length)
    (u : l ≤ a'.length) (v : m ≤ b'.length) (h : l ≤ m)
    (D : BandMap a' l (fun x => K x ∧ x<a'.length) b' m (fun y => L y ∧ y<b'.length) F)
    (open_of : l < past a r → l<a'.length)
    (end_of : a'.length=l → b'.length=m) :
    Stitch a' b' r l t m (fun x => K x ∧ x<a'.length) (fun y => L y ∧ y<b'.length) F c := by
  have R := Nat.lt_of_lt_of_le S.left.beginLt u
  have T := Nat.lt_of_lt_of_le S.right.beginLt v
  refine ⟨S.toBridge.restrict S.right_form p q u v h,D,?_,?_,?_,?_,?_,?_⟩
  · intro x g
    rw [←p.key.depth g.2,←p.key.depth R,←q.key.depth (D.image g).2,←q.key.depth T]
    exact S.shift g.1
  · intro x g j n
    have M := p.symm.key.head g.2 j
    have A := Nat.lt_trans (S.left_form.dest_lt M) g.2
    obtain ⟨w,e⟩ := S.goal g.1 M n
    rw [←p.dest g.2,←q.dest (D.image g).2]
    refine ⟨?_,e⟩
    rcases w with ⟨c,k⟩|k
    · refine .inl ⟨?_,k⟩
      rcases c with d|d|⟨d,e⟩|d
      · exact .inl d
      · exact .inr (.inl d)
      · exact .inr (.inr (.inl ⟨(p.key.mem A).mp d,e⟩))
      exact .inr (.inr (.inr d))
    exact .inr ⟨k,A⟩
  · rintro d y g k i j ⟨z,Y⟩
    have A := Nat.lt_of_lt_of_le k v
    obtain ⟨x,W,B,E⟩ := S.screen d ((q.key.mem A).mpr g) k j
      ⟨_,q.symm.ray D.dst.form.toForm Y A⟩
    exact ⟨_,(p.key.mem (Nat.lt_of_lt_of_le B u)).mp W,B,E⟩
  · intro d
    obtain ⟨H,J,A,N,I,Z,B⟩ := S.post d
    have L := open_of (head_mem J).2.1
    exact ⟨p.key.head L H,(p.key.mem L).mp J,p.whole_end (by rw [A]; exact p.left),
      mt (p.mark L).mpr N,⟨I,L⟩,Z,q.whole_end (by rw [B]; exact q.left)⟩
  · intro e
    have g := Nat.lt_of_lt_of_le e (past_le _ _)
    have k := (p.key.within g (i:=r)).mpr ⟨S.left.beginLt,e⟩
    exact ⟨S.initial k.2,g⟩
  intro e
  rcases Nat.eq_or_lt_of_le u with w|w
  · have G := end_of w.symm
    have J := S.right.restrict q v
    have := J.inside
    have := past_le b' t
    omega
  have U := p.symm.key.past_eq (by omega : past a' r<a'.length)
  have A := S.ends (e.trans U)
  rcases Nat.eq_or_lt_of_le v with k|k
  · exact k.trans (q.whole_end (by omega : b'.length ≤ past b t)).symm
  exact A.trans (q.key.past_eq (by omega))


end Stitch
end BLBMS
