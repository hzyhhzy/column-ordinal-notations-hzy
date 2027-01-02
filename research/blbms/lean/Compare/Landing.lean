import Compare.PrefixRecord
/-! At the terminal head every selected root entry omitted from the physical copy is paid for. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}

structure Landing (a : Graph) (E : Forest) (D : Stack) (t : Nat) (U : Column) (p : Nat) : Prop where
  bank : Bank a E D t
  record : Record a E D t U
  base : Ordinary.Base (ordinaryData a)
  target : (ordinaryData a).t=t
  root : height a (ordinaryData a).r=p
  paid : Paid a D t U (ordinaryData a).r
  gap : ∀ ⦃x⦄, x∈heads a t → lastIx a t U < x → (ordinaryData a).v≤x

theorem landing (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (v : Bank a E D t) (f : Focus a Z R d t) (e : (cell a t).depth=d)
    (s : Site E Z R [U++[(p,Tree.empty)]] D o) (g : height a t=(Z.pt R).num 0)
    (y : PickHeads a t t (U++[(p,Tree.empty)])) (c : E=rowOut Z R U [(p,Tree.empty)]) :
    Landing a E D t U p := by
  obtain ⟨w,k,P⟩ := Bank.gather F M l v f e s g y
  have m := representative y
  have u := (fixed_at F M l P s g m).here
  have L := M.pin (H:=E) ⟨legal_of_inL v.legal,l.le⟩
  rw [c] at L
  have pin := P.pin (V:=[(p,Tree.empty)]) (remain y) L
  obtain ⟨len,par,gap⟩ := pin.noGap M.toHolder F.all v.col m.mem m.later P.bound m.addr
  have a1 : a.length-1=index a t U p Tree.empty := by rw [len];omega
  have G := ordinary_ready v.ok.2 (by rw [a1];exact (v.col.head m.mem).kind)
  have b : (ordinaryData a).t=t := by
    change owner a (a.length-1)=t
    rw [a1];exact owner_equal m.mem
  have h : height a (ordinaryData a).r=p := by
    have r := G.addr.symm
    change height a (ordinaryData a).r=(cell a (a.length-1)).addr at r
    rw [a1] at r
    exact r.trans par
  refine ⟨v,w,⟨G,M.openEnd,v.ok.1⟩,b,h,?_,?_⟩
  · apply w.total (u.cut_lt v.legal) (by rw [←b];exact G.vis)
    rw [h];exact (u.ambient v.legal).2
  change ∀ ⦃x⦄, x∈heads a t → lastIx a t U < x → a.length-1≤x
  rw [a1];exact gap

theorem Landing.seen (u : Landing a E D t Q p) : Seen a t p (ordinaryData a).r :=
  ⟨by rw [←u.target];exact u.base.vis,u.root⟩

theorem Landing.budget (u : Landing a E D t Q p)
    (g : (D p).1=U++(q,H)::V)
    (l : index a (ordinaryData a).r U q H < (ordinaryData a).q) :
    mass p (U++[(q,H)]) ≤ mass (height a t) Q := by
  have z := u.bank.row u.seen.1
  rw [u.root,g] at z
  have m := (representative z.read).mem
  have w := u.base.toReady
  have l' : slotLt (ordinaryData a).r (index a (ordinaryData a).r U q H)
      (dest a (ordinaryData a).v) := by
    refine ⟨(head_mem m).1.ne',?_⟩
    rcases w.alts with h|h
    · exact .inl h.1
    rw [h.2.1] at l
    exact .inr l
  have r := Ray.direct u.bank.ok.1.toForm w.last
  change Ray a (ordinaryData a).v (ordinaryData a).r _ _ at r
  have G := u.bank.ok.2.bridge w.last ⟨w.rcol,.inr m⟩ r l'
  rw [show owner a (ordinaryData a).v=t from u.target] at G
  obtain ⟨hm,hl,hr⟩ := G
  have ll := le_of_not_gt fun k => (not_le.mpr hl) (u.gap hm k)
  rw [←u.root] at g ⊢
  exact u.paid g hm ll hr

#print axioms Landing.budget

end ScanRead
end BLBMS
