import Compare.Retrieve
/-! Following any physical path, even one that is not all-star, by successive ordinary expansions at the same position. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem Smaller.thenSmaller {u : Graph} (s : Smaller a b) (v : Smaller b u) : Smaller a u :=
  ⟨v.toHolder,v.less.trans s.less⟩

theorem Replaced.transKeeps {u z : Graph} (D : Replaced a b u i)
    (V : Keeps b z i) : Keeps a z i :=
  ⟨⟨D.kept.left,V.right,fun _ h => (D.kept.depth h).trans (V.depth h),
    fun _ h => (D.kept.addr h).trans (V.addr h)⟩,
   fun _ _ e l g => V.gets (D.kept.head (Nat.lt_of_lt_of_le (past_gt e.bound) l) e)
     (D.through e l) (D.kept.gets e l g)⟩

def BareEarlier (a : Graph) (i p : Nat) :=
  ∃ b, Smaller a b ∧ Keeps a b i ∧ i ∈ heads b (owner a i) ∧ (cell b i).addr=p

theorem Holder.chase (A : Holder a) (N : AllNext) (E : IsHead a i)
    (l : r < owner a i) {ε : Bool} (v : Ray a i r y ε) :
    (cell a i).addr=height a r ∨ BareEarlier a i (height a r) := by
  induction z : parent a i using Nat.strongRecOn generalizing a ε i with
  | ind k lower =>
    have s := A.ok.1.toForm
    obtain ⟨_,δ,u,_⟩ := v.strip (by rw [E.site_eq];omega)
    rcases Ray.below_parent s E u with e|e
    · rw [←e]; exact .inl (root_address s.scope E.bound E.kind).2.symm
    have P := (visible_mem.mp e).1
    have C : IsHead a (dest a i) := by
      rcases vertex u.source with c|h
      · have w := (u.fromCol c).1
        have b := (s.link E).target.unique c.slot
        omega
      exact h
    obtain ⟨b,o,f,rfl,T⟩ := A.pull N E C
    rw [T.aim] at u
    rw [T.root] at P
    obtain ⟨_,w⟩ := T.lowerRay P u
    have j : parent b o.v < k := by
      rw [T.parent_eq,←z,T.root,←owner_equal T.donor]
      exact T.target.parent_lt s.scope
    have h := T.change.fresh
    have g : r < owner b o.v := by rw [T.edges.2.2];exact Nat.lt_trans P T.rt
    have M := T.change.old.height (Nat.lt_trans P T.rv)
    rw [M]
    rcases lower _ j T.lower.toHolder h g w rfl with d|⟨c,p,x,H,d⟩
    · exact .inr ⟨b,T.lower,T.change.kept,T.change.target,d⟩
    rw [owner_equal T.change.target] at H
    exact .inr ⟨c,T.lower.thenSmaller p,T.change.transKeeps x,H,d⟩

end BLBMS
