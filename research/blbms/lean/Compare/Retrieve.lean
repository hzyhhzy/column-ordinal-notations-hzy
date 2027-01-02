import Compare.SameRim
import BTBMS.Plan.U1
/-! Recover the selected body and all indirect readings below a marked head, strictly earlier in BLBMS. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace Pull
variable {o : Ordinary} (T : Pull a b o f)
include T

theorem body (m : marked a o.v) (V : BodyPick a o.v H) : BodyPick b o.v H := by
  have C := T.change
  have F : Acts a b (owner a o.v) (fun x => x≤o.v) id id := by
    have L := (T.was.attached T.old.ok.1.scope).1
    refine ⟨fun _ _ => rfl,C.old.height L,?_⟩
    intro x u
    have l := Nat.lt_trans (visible_mem.mp u).1 L
    exact ⟨Nat.le_of_lt l,C.old.height l⟩
  have w : Bundle a b o.v o.v (fun x => x≤o.v) id := ⟨C.front,T.join m⟩
  have p := w.read F V
  rwa [BTBMS.Scan.treeMap_id] at p

theorem lowerRay {ε : Bool} (l : r<o.r) (v : Ray a o.q r y ε) :
    ∃ d, Ray b o.v r y d := by
  obtain ⟨_,d,z,_⟩ := v.strip (by
    rw [T.target.site_eq,owner_equal T.donor];exact Nat.ne_of_gt l)
  have p := Nat.lt_trans (T.old.ok.1.dest_lt T.target) T.qv
  obtain ⟨u,h,_⟩ := T.clip.path T.old.ok.1.toForm z (Nat.lt_trans p T.pos)
  have q := T.kept.ray T.form.toForm h p
  rw [←T.dest_eq] at q
  exact ⟨_,.hop T.change.fresh q⟩

theorem lowerStar (m : marked a o.v) (l : r<o.r) (v : Ray a o.q r y true) :
    Ray b o.v r y true := by
  have S := T.old.ok.1.toForm
  obtain ⟨_,u,z⟩ := v.strong (by
    rw [T.target.site_eq,owner_equal T.donor];exact Nat.ne_of_gt l)
  have w := T.sameStar (Nat.le_trans (T.closed m) (Nat.le_of_lt T.tv)) u
  have D := Ray.direct S T.target
  rw [show (cell a o.q).star=true from u] at D
  have H := D.marked_before S T.target (Nat.ne_of_gt (T.target.parent_lt S.scope))
  have t := T.change.ray (Nat.le_trans H (Nat.le_trans (owner_le _ _) (Nat.le_of_lt T.qv))) z
  rw [←T.dest_eq] at t
  exact .hop_star T.change.fresh w t

theorem decode (m : marked a o.v) (l : r<o.r) (v : Ray a o.q r y true) :
    Decodes b o.v (height a r) := by
  have J := Nat.lt_trans l T.rt
  rw [T.change.old.height (Nat.lt_trans J T.tv)]
  exact .of_star T.made.done.1.toForm T.change.fresh (T.lowerStar m l v)
    (by rw [T.edges.2.2];exact J)

end Pull

theorem Holder.retrieve (A : Holder a) (N : AllNext) : Retrieve a := by
  intro i p H E g f h
  obtain ⟨r,rfl,e⟩ := g
  rcases e with rfl|⟨l,y,R⟩
  · exact (f (root_address A.ok.1.scope E.bound E.kind).2.symm).elim
  have u := E.parent_lt A.ok.1.scope
  obtain ⟨_,m,v⟩ := R.strong (by rw [E.site_eq];omega)
  have d := (Ray.direct A.ok.1.toForm E)
  rw [show (cell a i).star=true from m] at d
  obtain ⟨b,o,g,rfl,T⟩ := A.pull N E (d.targetHead A.ok.1.toForm E)
  rw [T.aim] at v
  rw [T.root] at l
  exact ⟨b,T.lower,T.change.kept,T.change.target,T.decode m l v,T.body m h⟩

#print axioms Holder.retrieve

end BLBMS
