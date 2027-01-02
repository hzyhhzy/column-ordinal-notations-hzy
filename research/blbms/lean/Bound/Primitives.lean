import Bound.CodeRules
/-! Closure rules for the finite graph operations. -/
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

theorem Rule.Prod.fst {a : X → Y×Z}
    (ha : Primrec a) :
    Primrec (fun x => Prod.fst (a x)) :=
  Primrec.fst.comp ha

theorem Rule.Prod.snd {a : X → Y×Z}
    (ha : Primrec a) :
    Primrec (fun x => Prod.snd (a x)) :=
  Primrec.snd.comp ha

theorem Rule.List.length {a : X → List Y}
    (ha : Primrec a) :
    Primrec (fun x => List.length (a x)) :=
  Primrec.list_length.comp ha

theorem Rule.HAdd.hAdd {a : X → ℕ} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => HAdd.hAdd (a x) (b x)) :=
  Primrec.nat_add.comp ha hb

theorem Rule.HSub.hSub {a : X → ℕ} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => HSub.hSub (a x) (b x)) :=
  Primrec.nat_sub.comp ha hb

theorem Rule.Nat.succ {a : X → ℕ}
    (ha : Primrec a) :
    Primrec (fun x => Nat.succ (a x)) :=
  Primrec.succ.comp ha

theorem Rule.Option.some {a : X → Y}
    (ha : Primrec a) :
    Primrec (fun x => Option.some (a x)) :=
  Primrec.option_some.comp ha

theorem Rule.Option.getD {a : X → Option Y} {b : X → Y}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Option.getD (a x) (b x)) :=
  Primrec.option_getD.comp ha hb

theorem Rule.List.take {a : X → ℕ} {b : X → List Y}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => List.take (a x) (b x)) :=
  Primrec.list_take.comp ha hb

theorem Rule.Bool.and {a : X → Bool} {b : X → Bool}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Bool.and (a x) (b x)) :=
  Primrec.and.comp ha hb

theorem Rule.Encodable.encode {a : X → Y}
    (ha : Primrec a) :
    Primrec (fun x => encode (a x)) :=
  Primrec.encode.comp ha

theorem Rule.BLBMS.cell {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => cell (a x) (b x)) :=
  PR.atCell.comp ha hb

theorem Rule.BLBMS.col {a : X → ℕ}
    (ha : Primrec a) :
    Primrec (fun x => col (a x)) :=
  PR.col_pr.comp ha

theorem Rule.BLBMS.Cell.addr {a : X → Cell}
    (ha : Primrec a) :
    Primrec (fun x => Cell.addr (a x)) :=
  PR.addr.comp ha

theorem Rule.BLBMS.Cell.depth {a : X → Cell}
    (ha : Primrec a) :
    Primrec (fun x => Cell.depth (a x)) :=
  PR.depth.comp ha

theorem Rule.BLBMS.Cell.star {a : X → Cell}
    (ha : Primrec a) :
    Primrec (fun x => Cell.star (a x)) :=
  PR.star.comp ha

theorem Rule.BLBMS.Cell.goal {a : X → Cell}
    (ha : Primrec a) :
    Primrec (fun x => Cell.goal (a x)) :=
  PR.goal.comp ha

theorem Rule.BLBMS.Cell.column {a : X → Cell}
    (ha : Primrec a) :
    Primrec (fun x => Cell.column (a x)) :=
  PR.column.comp ha

theorem Rule.BLBMS.past {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => past (a x) (b x)) :=
  PR.past_pr.comp ha hb

theorem Rule.BLBMS.heads {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => heads (a x) (b x)) :=
  PR.heads_pr.comp ha hb

theorem Rule.BLBMS.parent {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => parent (a x) (b x)) :=
  PR.parent_pr.comp ha hb

theorem Rule.BLBMS.owner {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => owner (a x) (b x)) :=
  PR.owner_pr.comp ha hb

theorem Rule.BLBMS.visible {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => visible (a x) (b x)) :=
  PR.visible_pr.comp ha hb

theorem Rule.BLBMS.cut {a : X → ℕ} {b : X → Graph}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => cut (a x) (b x)) :=
  PR.cut_pr.comp ha hb

theorem Rule.BLBMS.inScope {a : X → Graph}
    (ha : Primrec a) :
    Primrec (fun x => inScope (a x)) :=
  PR.inScope_pr.comp ha

theorem Rule.BLBMS.canon {a : X → Graph}
    (ha : Primrec a) :
    Primrec (fun x => canon (a x)) :=
  PR.canon_pr.comp ha

theorem Rule.BLBMS.mismatch {a : X → Graph}
    (ha : Primrec a) :
    Primrec (fun x => mismatch (a x)) :=
  PR.mismatch_pr.comp ha


theorem Rule.BLBMS.Logic.total [Inhabited Y] {a : X → ℕ} (ha : Primrec a) :
    Primrec (fun x => total Y (a x)) := (total_pr Y).comp ha

theorem Rule.BLBMS.dest {a : X → Graph} {i : X → ℕ} (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun x => dest (a x) (i x)) := by
  unfold _root_.BLBMS.dest
  express

example {a : X → Graph} {b : X → ℕ} (m : Primrec a) (n : Primrec b) :
    Present (fun x => ∀ j, j∈heads (a x) (b x) →
      ∃ i, j < i ∧ i < (a x).length ∧ dest (a x) i = b x + 1) := by
  express


end
end BLBMS.Logic
