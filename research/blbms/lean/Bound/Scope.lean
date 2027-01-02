import Bound.Basic

namespace BLBMS.PR
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem back : Primrec₂ comesBack := by
  apply Primrec₂.mk
  have pred : Primrec₂ (fun (x : Graph × ℕ) (z : Cell) =>
      decide (z.depth ≤ (cell x.1 x.2).depth)) :=
    Primrec₂.mk (Primrec.nat_le.comp (depth.comp Primrec.snd)
      ((depth.comp (atCell.comp Primrec.fst Primrec.snd)).comp Primrec.fst)).decide
  exact any (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst) pred

theorem norm_pr : Primrec norm := by
  have f := atCell.comp (Primrec.fst (α:=Graph) (β:=ℕ)) Primrec.snd
  have g : Primrec₂ (fun (a : Graph) i =>
      { cell a i with star := (cell a i).star && comesBack a i }) :=
    Primrec₂.mk (mk (depth.comp f) (addr.comp f)
      (Primrec.and.comp (star.comp f) (back.comp Primrec.fst Primrec.snd)) (goal.comp f))
  apply (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) g).of_eq
  intro a
  refine List.ext_getElem (by simp) ?_
  intro i e _
  have h : i < a.length := by simpa using e
  simp [norm,cell,h]

theorem canon_pr : Primrec canon := forget_pr.comp norm_pr
theorem cut_pr : Primrec₂ cut :=
  Primrec₂.mk (canon_pr.comp (Primrec.list_take.comp Primrec.fst Primrec.snd))

theorem past_pr : Primrec₂ past := by
  apply Primrec₂.mk
  have f := Primrec.fst (α:=Graph) (β:=ℕ)
  have d := depth.comp (atCell.comp f Primrec.snd)
  have test : Primrec₂ (fun (x : Graph × ℕ) (j : ℕ) =>
      decide ((cell x.1 j).depth ≤ (cell x.1 x.2).depth)) :=
    Primrec₂.mk (Primrec.nat_le.comp
      (depth.comp (atCell.comp (f.comp Primrec.fst) Primrec.snd)) (d.comp Primrec.fst)).decide
  exact Primrec.option_getD.comp (find
    (interval_pr.comp (Primrec.succ.comp Primrec.snd) (Primrec.list_length.comp f)) test)
    (Primrec.list_length.comp f)

theorem owner_pr : Primrec₂ owner := by
  apply Primrec₂.mk
  have f := Primrec.fst (α:=Graph) (β:=ℕ)
  have d := depth.comp (atCell.comp f Primrec.snd)
  have test : Primrec₂ (fun (x : Graph × ℕ) (j : ℕ) =>
      decide ((cell x.1 j).depth < (cell x.1 x.2).depth)) :=
    Primrec₂.mk (Primrec.nat_lt.comp
      (depth.comp (atCell.comp (f.comp Primrec.fst) Primrec.snd)) (d.comp Primrec.fst)).decide
  exact Primrec.option_getD.comp (find
    (Primrec.list_reverse.comp (Primrec.list_range.comp Primrec.snd)) test) (Primrec.const 0)

theorem heads_pr : Primrec₂ heads := by
  apply Primrec₂.mk
  have f := Primrec.fst (α:=Graph) (β:=ℕ)
  have d := depth.comp (atCell.comp f Primrec.snd)
  have test : Primrec₂ (fun (x : Graph × ℕ) (j : ℕ) =>
      (cell x.1 j).depth == (cell x.1 x.2).depth + 1) :=
    Primrec₂.mk (Primrec.beq.comp
      (depth.comp (atCell.comp (f.comp Primrec.fst) Primrec.snd))
      (Primrec.succ.comp (d.comp Primrec.fst)))
  exact filter (interval_pr.comp (Primrec.succ.comp Primrec.snd) (past_pr.comp f Primrec.snd)) test

theorem visible_pr : Primrec₂ visible := by
  apply Primrec₂.mk
  have x := Primrec.fst (α:=Graph × ℕ) (β:=ℕ)
  have a := Primrec.fst.comp x
  have i := Primrec.snd (α:=Graph × ℕ) (β:=ℕ)
  have z := atCell.comp a i
  have inner : Primrec₂ (fun (w : (Graph × ℕ) × ℕ) j =>
      decide ((cell w.1.1 w.2).depth ≤ (cell w.1.1 j).depth)) :=
    Primrec₂.mk (Primrec.nat_le.comp ((depth.comp z).comp Primrec.fst)
      (depth.comp (atCell.comp (a.comp Primrec.fst) Primrec.snd))).decide
  have outer : Primrec₂ (fun (w : Graph × ℕ) k =>
      (cell w.1 k).column && (interval (k+1) (w.2+1)).all
        (fun j => (cell w.1 k).depth ≤ (cell w.1 j).depth)) :=
    Primrec₂.mk (Primrec.and.comp (column.comp z) (all
      (interval_pr.comp (Primrec.succ.comp i) (Primrec.succ.comp (Primrec.snd.comp x))) inner))
  exact filter (Primrec.list_range.comp Primrec.snd) outer

theorem parent_pr : Primrec₂ parent :=
  Primrec₂.mk (indexD
    (visible_pr.comp Primrec.fst (owner_pr.comp Primrec.fst Primrec.snd))
    (addr.comp (atCell.comp Primrec.fst Primrec.snd)) 0)

theorem isEmpty : Primrec (@List.isEmpty B) := by
  apply (Primrec.eq.comp Primrec.list_length (Primrec.const 0)).decide.of_eq
  intro x
  cases x <;> rfl

theorem inScope_pr : Primrec inScope := by
  have a := Primrec.fst (α:=Graph) (β:=ℕ)
  have i := Primrec.snd (α:=Graph) (β:=ℕ)
  have z := atCell.comp a i
  have t := owner_pr.comp a i
  have e := Primrec.or.comp (Primrec.beq.comp (depth.comp z) (Primrec.const 0))
    (Primrec.beq.comp (Primrec.succ.comp (depth.comp (atCell.comp a t))) (depth.comp z))
  have u := Primrec.or.comp (column.comp z)
    (Primrec.nat_lt.comp (addr.comp z) (Primrec.list_length.comp (visible_pr.comp a t))).decide
  exact all (Primrec.list_range.comp Primrec.list_length)
    (Primrec₂.mk (Primrec.and.comp e u))

theorem readable_pr : Primrec₂ readable := by
  apply Primrec₂.mk
  have a := Primrec.fst (α:=Graph) (β:=ℕ)
  have i := Primrec.nat_sub.comp (Primrec.list_length.comp a) (Primrec.const 1)
  have z := atCell.comp a i
  have r := parent_pr.comp a i
  have e := Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0)) (column.comp z)
  have g := Primrec.not.comp (Primrec.beq.comp (goal.comp z) r)
  exact Primrec.and.comp (inScope_pr.comp a) (Primrec.or.comp (Primrec.or.comp e g)
    (Primrec.nat_le.comp (past_pr.comp a r) (owner_pr.comp a i)).decide)

end BLBMS.PR
