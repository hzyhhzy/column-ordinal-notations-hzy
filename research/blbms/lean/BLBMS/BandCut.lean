import BLBMS.Border
/-! Restricting a sparse correspondence at any retained head or
column, just after the vertex or after the whole block. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}


def EdgeAt (a : Graph) (u : Bool) (x : Nat) := if u then past a x else x+1

theorem before_whole (a : Graph) (l : i < a.length) :
    x < past a i ↔ x ≤ i ∨ Within a i x := by
  unfold Within; have := past_gt l; omega

namespace Band
variable (B : Band a l K)
include B

theorem pin (h : K i) (u : Bool) : Pinned a K (EdgeAt a u i) := by
  have t := past_gt (B.bound h)
  apply pinned B.form.toForm (B.clear h) h <;> cases u <;> simp [EdgeAt] <;> omega

end Band

namespace BandMap
variable {a' b' : Graph} {o : Bool}
variable (D : BandMap a l K b m L F)
include D

theorem bound_iff (e : K i) (h : K x) :
    x < EdgeAt a o i ↔ F x < EdgeAt b o (F i) := by
  cases o with
  | true =>
    simp only [EdgeAt,↓reduceIte,before_whole a (D.src.bound e),
      before_whole b (D.dst.bound (D.image e)),D.le h e,D.within e h]
  | false => simpa [EdgeAt,Nat.lt_succ_iff] using (D.le h e).symm

theorem piece (s : Same a a' a'.length) (t : Same b b' b'.length)
    (p : Pinned a K a'.length) (q : Pinned b L b'.length)
    (e : ∀ x, K x → (x<a'.length ↔ F x<b'.length)) :
    BandMap a' l (fun x => K x ∧ x<a'.length) b' m (fun x => L x ∧ x<b'.length) F := by
  have H {x} (v : K x ∧ x<a'.length) := (e _ v.1).mp v.2
  refine ⟨D.src.piece s p,D.dst.piece t q,fun _ h => ⟨D.image h.1,H h⟩,?_,
    fun _ _ u v => D.strict u.1 v.1,?_,?_,?_⟩
  · rintro y ⟨v,w⟩
    obtain ⟨x,m,rfl⟩ := D.onto v
    exact ⟨x,⟨m,(e _ m).mpr w⟩,rfl⟩
  · intro x h; rw [←s.key.kind h.2,←t.key.kind (H h),D.kind h.1]
  · intro x h; rw [←s.mark h.2,←t.mark (H h),D.mark h.1]
  intro x y u v
  rw [←s.key.depth u.2,←s.key.depth v.2,←t.key.depth (H u),←t.key.depth (H v),D.delta u.1 v.1]

theorem cut (s : Same a a' a'.length) (t : Same b b' b'.length) (h : K i)
    (p : a'.length=EdgeAt a o i) (q : b'.length=EdgeAt b o (F i)) :
    BandMap a' l (fun x => K x ∧ x<a'.length) b' m (fun x => L x ∧ x<b'.length) F := by
  apply D.piece s t
  · rw [p]; exact D.src.pin h o
  · rw [q]; exact D.dst.pin (D.image h) o
  intro x v; rw [p,q]; exact D.bound_iff h v

end BandMap
end BLBMS
