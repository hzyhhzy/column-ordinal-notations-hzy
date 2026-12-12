import Grid

/-! The finite return directory, part 1. A simultaneous transport
    always follows ONE path for both entries. The initial and final
    position of the mark in a derived offer must coincide. -/
namespace WBM
open WBM.Control

inductive On : Word → Nat → Prop
  | last {w c} : On (c::w) (w.length+1)
  | prior {w c i} (v : On (atCol w c.b) i) : On (c::w) i

def markerTable (d : Nat) (b : Word) : Wire :=
  fun k i j => 0<k ∧ k≤d ∧ i=j ∧ On b i

theorem On.le {w i} (v : On w i) : i≤w.length := by
  induction v with
  | last => exact Nat.le_refl _
  | prior _ ih => exact Nat.le_trans ih (Nat.le_succ_of_le (col_len ..))

theorem marker_diag (d : Nat) (b : Word) : Diagonal b (markerTable d b) :=
  fun _ _ _ e => ⟨e.2.2.1,e.2.2.2.le⟩

/-- Carry the mark p and argument u at levels k+1 and k.
    At k=0 the argument is a dummy. -/
inductive Convey (k p u : Nat) (b : Word) : Word → Nat → Nat → Prop
  | here (was : Mark b (k+1) p) : Convey k p u b b p u
  | next {v w i j l r m} (line : Raw w v m) (pre : Convey k p u b v i j)
      (first : m (k+1) i l) (second : k=0 ∨ m k j r) : Convey k p u b w l r

theorem Convey.token {k p u b w l r} (path : Convey k p u b w l r) :
    Token w k l r b u := by
  induction path with
  | here mk => exact .own mk u
  | next e _ h a ih => exact .step e ih h a

theorem Convey.arrived {k p u b w l r} (path : Convey k p u b w l r)
    (lt : b.length<w.length) : Arrived w k l r b u := by
  cases path with
  | here _ => omega
  | next e pre h a => exact ⟨_,_,_,_,e,pre.token,h,a⟩

def diagBefore (d : Nat) (w : Word) (p : Nat) : Wire :=
  fun l i j => markerTable d w l i j ∧ i<p

def extraTable (d : Nat) (w : Word) (p k u v : Nat) : Wire :=
  fun l i j => diagBefore d w p l i j ∨ (k>0 ∧ l=k ∧ i=u ∧ j=v)

inductive Offer (d : Nat) (w b : Word) : Wire → Nat → Prop
  | raw {m} (line : Raw w b m) : Offer d w b m 0
  | marked {k p u v} (lev : k<d) (pos : 0<p) (has : Mark w (k+1) p)
      (was : Convey k p u b w p v) (old : b.length<w.length)
      (args : (k=0 ∧ u=0 ∧ v=0) ∨ (k>0 ∧ On b u ∧ On w v)) :
      Offer d w b (extraTable d w p k u v) p

theorem Offer.link {d w b m p} (h : Offer d w b m p) : Link w b m := by
  cases h with
  | raw line => exact .raw line
  | marked _ _ has was old _ =>
    refine .free has (was.arrived old) ?_
    intro l i j e
    rcases e with h | h
    · exact .inl ⟨h.1.2.2.1,h.2⟩
    · exact .inr h.2

abbrev Triple := Nat × Nat × Nat
abbrev Table := List Triple
def Table.rel (M : Table) : Wire := fun k i j => (k,i,j) ∈ M

structure Key where
  t : Nat
  data : Table
  z : Nat
  deriving DecidableEq, Repr

def Key.base (u : Key) (t : Tape) := atCol (history t) u.t

def HasGap (d : Nat) (w : Word) (m : Wire) (z : Nat) :=
  On w z ∧ ∃ k, 0<k ∧ k≤d ∧ ¬∃ i, m k i z

/-- A raw table takes any position with a missing preimage, using the
    tip only if none exists. A derived table takes its own mark. -/
def Carries (d : Nat) (w : Word) (m : Wire) (p z : Nat) :=
  if p=0 then HasGap d w m z ∨ ((¬∃ i, HasGap d w m i) ∧ z=w.length)
  else z=p

def Dominated (d : Nat) (w b : Word) (m : Wire) :=
  ∃ n p, Offer d w b n p ∧ (∀ k i j, m k i j → n k i j) ∧
    (∃ k i j, n k i j ∧ ¬m k i j)

/-- This is a predicate on the input, before the first copy. -/
structure Selected (x : Cell) (t : Tape) (v : Key) : Prop where
  left : v.t<t.length+1
  same : (altitude (v.base t)).1=x.d
  size : x.q≤(altitude (v.base t)).2
  source : ∀ k i j, v.data.rel k i j → i≤v.t
  select : ∃ p, Offer x.d (history (x::t)) (v.base t) v.data.rel p ∧
    (∀ p', Offer x.d (history (x::t)) (v.base t) v.data.rel p' → p≤p') ∧
    (p=0 ∨ ¬Dominated x.d (history (x::t)) (v.base t) v.data.rel) ∧
    Carries x.d (history (x::t)) v.data.rel p v.z

end WBM
