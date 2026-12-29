import Compare.Stack

/-! A fixed, leftmost representative for each selected entry, obtained without a global ordering of interpretations. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


noncomputable section
open Classical

structure Fits (a : Graph) (t j p : Nat) (H : Forest) (x : Nat) : Prop where
  mem : x∈heads a t
  later : j<x
  addr : Decodes a x p
  body : BodyPick a x H

def pick (a : Graph) (t j p : Nat) (H : Forest) : Nat :=
  if w : ∃ x, Fits a t j p H x then Nat.find w else j

def lastIx (a : Graph) (t : Nat) (U : Column) : Nat :=
  U.foldl (fun j e => pick a t j e.1 e.2) t

def index (a : Graph) (t : Nat) (U : Column) (p : Nat) (H : Forest) :=
  pick a t (lastIx a t U) p H

@[simp] theorem lastIx_nil : lastIx a t []=t := rfl
@[simp] theorem lastIx_snoc : lastIx a t (U++[(p,H)])=index a t U p H := by
  simp [lastIx,index,List.foldl_append]

theorem Fits.earliest (h : Fits a t j p H x) : pick a t j p H ≤ x := by
  rw [pick,dif_pos (show ∃ x, Fits a t j p H x from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem pick_spec (v : PickHeads a t j ((p,H)::Q)) :
    Fits a t j p H (pick a t j p H) ∧ PickHeads a t (pick a t j p H) Q := by
  obtain ⟨x,l,b,r,h,g⟩ := v.first
  have w : Fits a t j p H x := ⟨l,b,r,h⟩
  refine ⟨?_,g.lower w.earliest⟩
  rw [pick,dif_pos (show ∃ x, Fits a t j p H x from ⟨_,w⟩)]
  exact Nat.find_spec _

theorem extend_read (h : PickHeads a t j (U++V)) :
    PickHeads a t (U.foldl (fun i e => pick a t i e.1 e.2) j) V := by
  induction U generalizing j with
  | nil => exact h
  | cons z U ih =>
    rcases z with ⟨p,H⟩
    exact ih (pick_spec h).2

theorem representative (h : PickHeads a t t (U++(p,H)::V)) :
    Fits a t (lastIx a t U) p H (index a t U p H) :=
  (pick_spec (extend_read h)).1

theorem remain (h : PickHeads a t t (U++V)) : PickHeads a t (lastIx a t U) V := extend_read h

theorem skip_picked (h : PickHeads a t j (U++V))
    (r : PickHeads a t (U.foldl (fun i e => pick a t i e.1 e.2) j) F) :
    PickHeads a t j (U++F) := by
  induction U generalizing j with
  | nil => exact r
  | cons z U ih =>
    rcases z with ⟨p,H⟩
    obtain ⟨e,g⟩ := pick_spec h
    exact .cons e.mem e.later e.addr e.body (ih g r)

theorem lastIx_ge (h : PickHeads a t t (U++V)) : t≤lastIx a t U := by
  induction U using List.reverseRecOn generalizing V with
  | nil => exact le_rfl
  | append_singleton U z ih =>
    rcases z with ⟨p,H⟩
    rw [lastIx_snoc]
    simp only [List.append_assoc,List.singleton_append] at h
    exact (ih h).trans (representative h).later.le

end

end ScanRead
end BLBMS
