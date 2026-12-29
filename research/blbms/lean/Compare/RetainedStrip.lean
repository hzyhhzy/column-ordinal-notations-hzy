import Compare.Strip
/-! The surviving selected interval starts weakly after the physical cut, including the active owner case. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem earlier_end (g : PickHeads a t t G) (e : IsCol a t) :
    lastIx a t G<past a t := by
  induction G using List.reverseRecOn with
  | nil => exact past_gt e.bound
  | append_singleton U z _ =>
    obtain ⟨p,H⟩ := z
    rw [lastIx_snoc]
    exact (head_mem (representative g).mem).2.1

theorem Landing.interval (u : Landing a E D t Q p) (g : (D p).1=G)
    (z : stopAt p (G++F) (height a t) Q=k)
    (b : lastIx a (ordinaryData a).r G<h) :
    Strip a (ordinaryData a).r (ordinaryData a).q h (G.drop k) := by
  by_cases e : G.drop k=[]
  · rw [e];exact .nil
  obtain ⟨q,H,V,l⟩ : ∃ q H V, G.drop k=(q,H)::V := by
    cases h : G.drop k with
    | nil => contradiction
    | cons y V => exact ⟨y.1,y.2,V,rfl⟩
  have a1 : G=G.take k++(q,H)::V := by rw [←l,List.take_append_drop]
  have w : k<G.length := Nat.lt_of_not_le fun m => e (List.drop_eq_nil_of_le m)
  have v := u.bank.row u.seen.1
  rw [u.root,g,a1] at v
  rw [a1,List.append_assoc, List.cons_append] at z
  have low := u.retains (g.trans a1) (z.trans (List.length_take_of_le w.le).symm)
  have m := representative v.read
  rw [a1,show G.take k++(q,H)::V=G.take k++[(q,H)]++V by simp] at b
  rw [l]
  refine .cons m.mem low (lt_of_le_of_lt ?_ b) m.addr m.body ?_
  · simpa using lastIx_extend a (ordinaryData a).r (G.take k++[(q,H)]) V
  have w' := greedy_strip (U:=G.take k++[(q,H)]) (V:=V) (Q:=[]) (by simpa using v.read) b
  rwa [lastIx_snoc] at w'

theorem Landing.sideStrip (u : Landing a E D t Q p) (g : (D p).1=G)
    (z : stopAt p G (height a t) Q=k) :
    Strip a (ordinaryData a).r (ordinaryData a).q (past a (ordinaryData a).r) (G.drop k) := by
  have v := u.bank.row u.seen.1
  rw [u.root,g] at v
  exact u.interval (F:=[]) g (by simpa using z) (earlier_end v.read u.base.rcol)

#print axioms Landing.sideStrip

end ScanRead
end BLBMS
