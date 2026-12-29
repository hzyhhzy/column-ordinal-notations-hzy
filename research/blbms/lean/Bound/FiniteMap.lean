import Bound.Events
/-! Only values at actual vertices can affect a physical match.
This supplies a uniform table for all later restrictions of it. -/
namespace BLBMS.Logic
open GapStudy.ThreeSort.Local.Arith
open Encodable
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P Q : X → Prop} {U : X → Y → Prop} {f g : X → Y} {Γ : Context}

set_option maxHeartbeats 1000000

set_option linter.dupNamespace false
set_option autoImplicit false

variable {p q p' q' s : Frame} {e u : Event} {x i r l t m : ℕ} {c : Bool}
    {K L : ℕ → Prop} {F G : ℕ → ℕ}

theorem change_map (A : Weld p s q i r l t m K L F c)
    (z : ∀ ⦃x⦄, x < p.a.length → G x = F x) :
    Weld p s q i r l t m K L G c := by
  have E {x} (h : K x) := z (A.src.bound h)
  have I {x} (h : x ∈ heads p.a r) := z (head_within h).bound
  have a : Bridge p.a q.a r l t m G := by
    refine ⟨A.left,A.right,A.saved,A.rise,?_,(z A.left.col.bound).trans A.root,?_,?_⟩
    · intro x h
      exact (z (Nat.lt_trans h A.left.col.bound)).trans (A.early h)
    · intro x h d; rw [I h]; exact A.prior h d
    intro x y h d j k; rw [I h,I d]; exact A.line h d j k
  have b : BandMap p.a l K q.a m L G := by
    refine ⟨A.src,A.dst,?_,?_,?_,?_,?_,?_⟩
    · intro x h; rw [E h]; exact A.image h
    · intro y h
      obtain ⟨x,j,d⟩ := A.onto h
      exact ⟨x,j,(E j).trans d⟩
    · intro x y h j d; rw [E h,E j]; exact A.strict h j d
    · intro x h; rw [E h]; exact A.kind h
    · intro x h; rw [E h]; exact A.mark h
    intro x y h j; rw [E h,E j]; exact A.delta h j
  have d : Stitch p.a q.a r l t m K L G c := by
    refine ⟨a,b,?_,?_,?_,?_,A.initial,A.ends⟩
    · intro x h; rw [E h]; exact A.shift h
    · intro x h j k
      rw [E h,z (Nat.lt_trans (A.left_form.dest_lt j) j.bound)]
      exact A.goal h j k
    · intro h y o w u t v
      obtain ⟨x,j,d,f⟩ := A.screen h o w t v
      exact ⟨x,j,d,(I j).trans f⟩
    intro h; rw [z (A.post h).1.bound]; exact A.post h
  exact ⟨⟨d,A.start,A.finish,A.wide,A.reaches,A.top,
    A.apex.trans (z A.start.column.bound).symm,A.lid,A.closing,A.follow⟩,A.pivot,A.feed⟩

def selectKeys (n : ℕ) (P : ℕ → Prop) := (List.range n).filter (fun i => decide (P i))

def keys (v : List ℕ) (n x : ℕ) := x ∈ v ∧ x < n

theorem select_eq {n : ℕ} (h : ∀ ⦃x⦄, K x → x < n) :
    keys (selectKeys n K) n = K := by
  funext x
  apply propext
  simp only [keys,selectKeys,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun e => e.1.2, fun t => ⟨⟨h t,t⟩,h t⟩⟩

theorem keys_down {v : List ℕ} {n k : ℕ} (h : k ≤ n) :
    (fun x => keys v n x ∧ x < k) = keys v k := by
  funext x
  apply propext
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun t => ⟨⟨t.1,Nat.lt_of_lt_of_le t.2 h⟩,t.2⟩⟩


end
end BLBMS.Logic
