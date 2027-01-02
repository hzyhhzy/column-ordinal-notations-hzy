import Compare.OwnerLoop
/-! Track the same closing column through every level of the selected rightmost route. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}
open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}
variable {sd : StopData} {rd : RootData}

theorem Ribbon.sees (u : Ribbon a t c k X) (s : inScope a) (m : r∈visible a c) :
    r∈visible a t := by
  induction u with
  | stop => exact m
  | side C _ d v ih =>
    exact ih (visible_trans m (Appends.side C v.first rfl d.symm).contains)
  | inner C y _ _ d v ih =>
    have h := (Appends.first s (C.head y) v.first d).contains
    rw [owner_equal y] at h
    exact ih (visible_trans m h)

theorem Ribbon.inside (u : Ribbon a t c k X) (w : Within a x c) : Within a x t := by
  induction u with
  | stop => exact w
  | @side c _ _ _ C _ d v ih =>
    refine ih ⟨w.1.trans (past_gt C.bound),lt_of_le_of_ne w.nested ?_⟩
    intro e
    have z := past_depth (show past a x<a.length by rw [←e];exact v.first.bound)
    rw [←e,d] at z
    exact (not_le.mpr w.depth) z
  | inner C y _ _ d v ih =>
    exact ih ((w.trans (head_within y)).trans ⟨Nat.lt_succ_self _,inside_now (C.head y) v.first d⟩)

structure EndState (a : Graph) (E : Forest) (sd : StopData) (A : Stack) : Prop where
  leaf : Landing a E A (ordinaryData a).t sd.Q sd.r
  guide : Blueprint (ordinaryData a) sd

theorem end_state (v : Landing a E D t sd.Q sd.r)
    (g : height a t=sd.t) (w : PickHeads a t t (sd.Q++[(sd.r,Tree.empty)])) :
    EndState a E sd D := by
  have h := v.target
  subst t
  exact ⟨v,⟨v.base,v.root,g,terminal_strip v.base w⟩⟩

structure RouteRead (a : Graph) (E : Forest) (sd : StopData) (rd : RootData)
    (C : ColAddr) (c : Nat) (X : List Column) (D : Stack) : Prop where
  depth : C.path.length≤sd.depth
  tail : Ribbon a (ordinaryData a).t c (sd.depth-C.path.length) X
  above : ∀ ⦃V⦄, C.OnStack V → sd.col.OnStack V
  endAt : ∃ A, SameLow D A (height a c) ∧ EndState a E sd A
  replay : height a c≤sd.r → Copies (ordinaryData a) E sd rd

theorem RouteRead.extend (h : RouteRead a E sd rd T y X (push D (height a c) U o))
    (m : T.OnStack C) (u : C.path.length≤T.path.length) (f : Appends a c y)
    (w : Ribbon a (ordinaryData a).t c (sd.depth-C.path.length) Y)
    (b : ∀ ⦃A⦄, c=(ordinaryData a).r → height a c=sd.r → sd.col.OnStack C →
       EndState a E sd A → (A sd.r).1=U → Copies (ordinaryData a) E sd rd) :
    RouteRead a E sd rd C c Y D := by
  obtain ⟨A,z,v⟩ := h.endAt
  have e := f.succ
  rw [e] at z
  refine ⟨u.trans h.depth,w,fun _ x => h.above
      ((ColAddr.onStack_iff_of_onStack 0 m (ColAddr.num_lt_of_onStack 0 x)).mp x),
    ⟨A,(SameLow.more _ _ _ _).trans (z.short (Nat.le_succ _)),v⟩,?_⟩
  intro k
  rcases k.eq_or_lt with k|k
  · have l := h.tail.sees v.leaf.bank.ok.1.scope f.contains
    have r : Seen a (ordinaryData a).t sd.r c := ⟨l,k⟩
    apply b (r.same v.leaf.seen) k (h.above m) v
    rw [←k,←z _ (Nat.lt_succ_self _),push_here]
  exact h.replay (e.symm ▸ k)

#print axioms RouteRead.extend

end ScanRead
end BLBMS
