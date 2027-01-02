import Compare.Replicate
import Compare.Ends
import Compare.Prune
/-! The owner of the final empty column can be repeated arbitrarily many times in a smaller holder. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace Special.Ready
variable {s : Special} (A : Ready s)
include A

theorem original (D : Built (s.copies (k+1)) b s.v f) : Same s.a b s.v := by
  have L := A.initial k
  rw [A.proto_len] at L
  exact (prefix_same (Nat.le_of_lt A.last.bound)).symm.trans (L.trans D.same)

theorem expand (U : Holder s.a) (N : AllNext) (g : (cell s.a s.e).addr=p)
    (d : PickCols s.proto ((cell s.a s.e).depth+1) (s.e+1) H.cols)
    (z : j<s.e) (k : Nat) :
    ∃ b, Smaller s.a b ∧ Keeps s.a b s.e ∧
      PickHeads b s.slot j (List.replicate (k+1) (p,H)) := by
  have e : specialData s.a=s := by
    simp only [specialData,A.len,Nat.add_sub_cancel,←A.out]
  obtain ⟨b,w,t⟩ := U.raw A.input N _ A.last.bound (k+1)
  rw [rawFS,e] at t
  have ne := A.inner
  have c := A.last.kind
  simp only [A.len,Nat.add_sub_cancel,c,beq_iff_eq,ne,if_false,if_true,Special.raw] at t
  rw [show k+1+s.extra=k+s.extra+1 by omega] at t
  obtain ⟨f,D⟩ := A.build t w.ok
  have E := A.pre.column.head A.pre.atRoot
  have C := (prefix_same (Nat.le_of_lt A.last.bound)).key
  have v : BodyPick s.proto s.e H := by
    unfold BodyPick
    rw [←C.depth A.lt] at d
    exact d
  have r : Decodes s.proto s.e p := by
    rw [←g,←C.addr A.lt]
    exact .direct A.done.scope E
  have L : (List.replicate (k+1) (p,H)).Sublist (List.replicate (k+s.extra+1) (p,H)) := by
    exact (List.replicate_sublist_replicate _).mpr (by omega)
  exact ⟨b,w,((A.original D).down (Nat.le_of_lt A.lt)).keeps U.ok.1.toForm,
    ScanRead.subheads L (A.repeated D r v z)⟩
end Special.Ready

theorem HeadPin.extra (P : HeadPin a t j n [(p,.node (H.cols++[[]]))])
    (D : HeadPin a t j n (List.replicate (k+1) (p,H)))
    (A : Holder a) (E : Exposed a) (N : AllNext) (c : IsCol a t) (L : Ahead a t j n)
    (v : PickHeads a t j [(p,.node (H.cols++[[]]))]) : False := by
  obtain ⟨i,m,l,g,u,_⟩ := v.first
  have r := P.plain (A.retrieve N) c m l (L m l) g u
  have Q := P.body c m l (L m l) r
  obtain ⟨y,b,z,o,h,_,w⟩ := ColPin.extra_owner (X:=H.cols) Q A (c.head m) u
  have G : Special.Ready ⟨a,i,y⟩ := ⟨A.ok.2,E,b,z,o,h.symm⟩
  obtain ⟨b,S,T,W⟩ := G.expand A N r (H:=H) w l k
  change PickHeads b (owner a i) j _ at W
  rw [owner_equal m] at W
  exact D S (L m l) T W

#print axioms HeadPin.extra

end BLBMS
