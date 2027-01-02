import Compare.PinRight
import BLBMS.AuxEnd
import BLBMS.Children
/-! One complete auxiliary block is available below every exposed bare head, by cutting the actual second child. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


/-- Discharged by Standard.total at the final step. -/
def AllNext : Prop :=
  ∀ ⦃a⦄, InTree a → a ≠ [] → ∀ n, ∃ b, Next a n b

theorem Smaller.prepend {u : Graph} (p : Smaller a b) (s : Healthy u)
    (m : Same u b u.length) : Smaller a u := by
  have q : Prefix (canon u) (canon b) := ⟨_,(cut_canon _ _).trans m.symm.clip.canon.symm⟩
  have w := q.reachable (canon_idem _)
  refine ⟨⟨s,p.tree.sub w⟩,?_⟩
  rcases w.decreases localLaw p.tree with e|l
  · exact e ▸ p.less
  exact l.trans p.less

theorem Holder.raw (p : Holder a) (s : Exposed a) (N : AllNext) (x : Nat)
    (v : x<a.length) (n : Nat) : ∃ b, Smaller a b ∧ Complete (rawFS a n) b := by
  have l : canon a ≠ [] := fun e => by
    have h := length_canon a;rw [e,List.length_nil] at h;omega
  obtain ⟨_,q⟩ := N p.tree l n
  obtain ⟨b,d,h,rfl⟩ := p.ok.child s q
  exact ⟨b,p.child h q,d⟩

namespace Ordinary.Base
variable {o : Ordinary} (A : Base o)
include A

theorem bare_raw (h : o=ordinaryData o.a) (n : Nat) : rawFS o.a n=o.raw n := by
  have u := A.last.kind
  have v : (cell o.a o.v).depth≠0 := by
    intro e
    simp [Cell.column,e] at u
  have z : o.a.length-1=o.v := by rw [A.len];omega
  simp only [rawFS,z,beq_eq_false_iff_ne.mpr v,u,Bool.false_eq_true,if_false,←h]

theorem output (H : Holder o.a) (h : o=ordinaryData o.a) (N : AllNext) (k : Nat) :
    ∃ b G, Smaller o.a b ∧ Built (o.raw (k+1)) b o.v G := by
  obtain ⟨b,q,d⟩ := H.raw A.exposed N o.v A.last.bound (k+1)
  rw [A.bare_raw h] at d
  obtain ⟨G,T⟩ := A.raw_build d q.ok
  exact ⟨_,_,q,T⟩

theorem auxiliary (H : Holder o.a) (h : o=ordinaryData o.a) (N : AllNext) (k : Nat) :
    ∃ b G, Smaller o.a b ∧ Built (o.pending k) b o.v G := by
  obtain ⟨b,G,q,T⟩ := A.output H h N k
  obtain ⟨c,F,B,V⟩ := A.before_end T
  exact ⟨_,_,q.prepend B.done V.same,B⟩

end Ordinary.Base

end BLBMS
