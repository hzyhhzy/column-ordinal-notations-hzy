import Compare.ReplaceHeight
/-! The cursor assertion for a selected prefix, with the prefix endpoints indexed by the actual visible columns. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


/-- Only selected endpoints of physical all-star rays count. A completed prefix
    whose last representative has not been passed contributes its entire cut. -/
def Paid (a : Graph) (D : Stack) (t : Nat) (U : Column) (r : Nat) : Prop :=
  ∀ ⦃V q J F⦄, (D (height a r)).1=V++(q,J)::F →
  ∀ ⦃x⦄, x∈heads a t → x≤lastIx a t U → Ray a x r (index a r V q J) true →
    mass (height a r) (V++[(q,J)]) ≤ mass (height a t) U

def OnTime (a : Graph) (D : Stack) (t : Nat) (U : Column) : Prop :=
  prev (height a t) U<height a t →
  ∀ ⦃r⦄, r∈visible a t →
    Way D (mass (height a t) U) (prev (height a t) U) (height a r) → Paid a D t U r

structure Record (a : Graph) (E : Forest) (D : Stack) (t : Nat) (Q : Column) : Prop where
  read : PickHeads a t t Q
  each : ∀ ⦃U p H V⦄, Q=U++(p,H)::V → Located a E D t U p H ∧ OnTime a D t U
  total : OnTime a D t Q

structure Bank (a : Graph) (E : Forest) (D : Stack) (t : Nat) : Prop where
  ok : Healthy a
  legal : InL E
  col : IsCol a t
  safe : Secure D (height a t)
  row : ∀ ⦃r⦄, r∈visible a t → Record a E D r (D (height a r)).1
  tip : ∀ ⦃r p⦄, r∈visible a t → (D (height a r)).2=some p →
    ∃ x, x∈heads a r ∧ t<past a x ∧ Decodes a x p

theorem OnTime.change (h : OnTime a D t U) (z : SameLow D A (height a t))
    (b : Secure A (height a t)) : OnTime a A t U := by
  intro u r l p V q J F g
  rw [←z (height a r) (visible_lt l)] at g
  exact h u l (p.same b u z.symm) g

theorem Record.change (h : Record a E D t Q) (z : SameLow D A (height a t))
    (b : Secure A (height a t)) : Record a E A t Q :=
  ⟨h.read,fun _ _ _ _ e => ⟨(h.each e).1.change z,(h.each e).2.change z b⟩,h.total.change z b⟩

theorem Record.nil : Record a E D t [] := by
  refine ⟨.nil,by simp,?_⟩
  intro _ _ _ _ _ _ _ _ _ x m l
  rw [lastIx_nil] at l
  exact (not_lt.mpr l (head_mem m).1).elim

theorem Record.add (s : Record a E D t Q) (k : Located a E D t Q p H)
    (b : OnTime a D t (Q++[(p,H)])) : Record a E D t (Q++[(p,H)]) := by
  have m := k.chosen
  refine ⟨skip_picked (U:=Q) (V:=[]) (by simpa using s.read)
    (.cons m.mem m.later m.addr m.body .nil),?_,b⟩
  intro U q J V e
  induction V using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl,w⟩ := List.append_singleton_inj.mp e
    cases w; exact ⟨k,s.total⟩
  | append_singleton V z _ =>
    rw [←List.cons_append,←List.append_assoc] at e
    exact s.each (List.append_singleton_inj.mp e).1

theorem Located.cut_lt (h : Located a E D t U p H) (g : InL E) :
    prev (height a t) U<height a t := by
  obtain ⟨G,_,T⟩ := h
  obtain ⟨C,V,v,w,e⟩ := T.origin
  rw [←v,←prev_eq e]
  apply cutStart_lt g.1 ((Tree.mem_colAddrs_iff E C).mpr (by simp [e]))
  · simp [parents,e]
  rw [v]
  exact (Nat.zero_le _).trans_lt T.test.1

theorem Located.ambient (h : Located a E D t U p H) (g : InL E) : Pass D (height a t) U p := by
  have k := h.cut_lt g
  obtain ⟨G,c,T⟩ := h
  exact ⟨T.test.1,T.test.2.same T.safe k c.symm⟩

end ScanRead
end BLBMS
