import Compare.Site
/-! An extra column can be exchanged for a sufficiently long run of the last common entry. -/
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

theorem trans_entry {e f g : Nat × Forest} (h : EntryLe e f) (k : EntryLe f g) : EntryLe e g := by
  rcases h with h|⟨l,h⟩ <;> rcases k with k|⟨m,k⟩
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq m)
  · exact .inl (l.trans_lt k)
  exact .inr ⟨l.trans m,h.trans k⟩

theorem noninc_tail {e : Nat × Forest} (h : spxNoninc (e::V)) : spxNoninc V := by
  intro i x y u v
  exact h (i+1) x y u v

theorem entries_le {e : Nat × Forest} (h : spxNoninc (e::V)) :
    ∀ g∈e::V, EntryLe g e := by
  induction V generalizing e with
  | nil =>
    intro g z
    have r := List.mem_singleton.mp z
    subst g
    exact .inr ⟨rfl,le_rfl⟩
  | cons y V ih =>
    intro g z
    rcases List.mem_cons.mp z with rfl|t
    · exact .inr ⟨rfl,le_rfl⟩
    exact trans_entry (ih (noninc_tail h) g t) (h 0 e y rfl rfl)

theorem skip_entries (h : spxNoninc (U++V)) : spxNoninc V := by
  induction U with
  | nil => exact h
  | cons e U ih => exact ih (noninc_tail h)

/-- The left-hand expression is a reading. The right-hand expression need only become
    readable after cutting and applying a special expansion. -/
def Extra (a : Graph) (B : Forest) : Prop :=
  ∃ Z R U p H k, Picks a (Branch.out Z (R++[U++[(p,.node (Tree.cols H++[[]]))]])) ∧
    Legal (Z.out (R++[U++List.replicate (k+1) (p,H)])) ∧
    B < Z.out (R++[U++List.replicate (k+1) (p,H)])

def Alternatives (a : Graph) (B : Forest) : Prop :=
  Risen a B ∨ Extra a B ∨ Picks a (.node (B.cols++[[]]))

theorem Site.overhang (s : Site B Z R ((U++(p,H)::V)::X) D o) (g : InL B)
    (v : Picks a ((Z.down R U p).out (H.cols++[[]]))) : Alternatives a B := by
  have l := entries_le (skip_entries (spx_condH_col g.2.2.1 s.origin.expose))
  let k := ((p,H)::V).length
  have b := cmpCol_replicate_E5 (p,H) _ (k+1) l (Nat.lt_succ_self k)
  have r : QLt (U++(p,H)::V) (U++List.replicate (k+1) (p,H)) := by
    rwa [QLt,cmpCol_append_same]
  exact .inr (.inl ⟨Z,R,U,p,H,k,v,s.publish (repeat_legal s.good k),s.increasing (r.higher X [])⟩)

theorem Site.up (s : Site B Z R ((U++Q)::X) D o) (b : IsStd B) (u : Higher p Q)
    (z : Begins o (U++(p,H)::V)) (t : Pass D ((Z.pt R).num 0) U p)
    (v : Picks a (Z.out (R++[U++[(p,Tree.empty)]]))) : Alternatives a B := by
  exact .inl (risen b s.stack s.safe s.owner s.origin.expose u z t
    (by rwa [s.origin.cap]))

end ScanRead
end BLBMS
