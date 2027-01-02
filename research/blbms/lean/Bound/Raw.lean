import Bound.Records

namespace BLBMS.PR
variable {A : Type} [Primcodable A]

theorem carry_pr {r d e k : A → ℕ} {change : A → ℕ → ℕ} {z : A → Cell}
    (p : Primrec r) (q : Primrec d) (u : Primrec e) (v : Primrec k)
    (w : Primrec₂ change) (t : Primrec z) :
    Primrec fun x => carry (r x) (d x) (e x) (k x) (change x) (z x) := by
  have h := Primrec.nat_add.comp (depth.comp t) (Primrec.nat_mul.comp v u)
  have g := addr.comp t
  have s := Primrec.ite (Primrec.nat_le.comp p g)
    (Primrec.nat_add.comp g (Primrec.nat_mul.comp v q)) g
  exact Primrec.ite (Primrec.eq.comp v (Primrec.const 0)) t
    (Primrec.ite (Primrec.eq.comp (column.comp t) (Primrec.const true)) (col_pr.comp h)
      (mk h s (star.comp t) (w.comp Primrec.id (goal.comp t))))

theorem ordinary_data : Primrec ordinaryData := by
  have v := Primrec.nat_sub.comp (Primrec.list_length (α:=Cell)) (Primrec.const 1)
  have t := owner_pr.comp Primrec.id v
  have r := parent_pr.comp Primrec.id v
  have g := goal.comp (atCell.comp Primrec.id v)
  have q := Primrec.ite (Primrec.eq.comp (Primrec.beq.comp g r) (Primrec.const true))
    (past_pr.comp Primrec.id r) g
  exact oBuild.comp (Primrec.id.pair (v.pair (t.pair (r.pair q))))

theorem o_width : Primrec Ordinary.width :=
  Primrec.nat_sub.comp o_v o_q

theorem o_shift {o : A → Ordinary} {k j : A → ℕ}
    (p : Primrec o) (q : Primrec k) (s : Primrec j) :
    Primrec fun x => (o x).shift (k x) (j x) := by
  have e := Primrec.or.comp (Primrec.beq.comp q (Primrec.const 0))
    (Primrec.nat_lt.comp s (o_r.comp p)).decide
  have f := Primrec.beq.comp s (o_r.comp p)
  have m := Primrec.nat_mul.comp (Primrec.nat_sub.comp q (Primrec.const 1)) (o_width.comp p)
  have g := match_pr (o_a.comp p) (o_r.comp p) (o_t.comp p) (o_v.comp p) s
  exact Primrec.ite (Primrec.eq.comp e (Primrec.const true)) s
    (Primrec.ite (Primrec.eq.comp f (Primrec.const true)) (Primrec.nat_add.comp (o_t.comp p) m)
      (Primrec.ite (Primrec.nat_le.comp (o_q.comp p) s)
        (Primrec.nat_add.comp s (Primrec.nat_mul.comp q (o_width.comp p)))
        (Primrec.nat_add.comp g m)))

theorem o_move {o : A → Ordinary} {k : A → ℕ} {z : A → Cell}
    (p : Primrec o) (q : Primrec k) (u : Primrec z) :
    Primrec fun x => (o x).move (k x) (z x) := by
  have r := addr.comp (atCell.comp (o_a.comp p) (o_v.comp p))
  have m := Primrec.list_length.comp (visible_pr.comp (o_a.comp p) (o_t.comp p))
  have t := depth.comp (atCell.comp (o_a.comp p) (o_t.comp p))
  have b := depth.comp (atCell.comp (o_a.comp p) (o_r.comp p))
  have f : Primrec₂ (fun x => (o x).shift (k x)) :=
    Primrec₂.mk (o_shift (p.comp Primrec.fst) (q.comp Primrec.fst) Primrec.snd)
  exact carry_pr r (Primrec.nat_sub.comp m r) (Primrec.nat_sub.comp t b) q f u

theorem o_left : Primrec₂ Ordinary.left := by
  apply Primrec₂.mk
  have h := Primrec.fst (α:=Ordinary) (β:=ℕ)
  have f : Primrec₂ (fun p : Ordinary × ℕ => p.1.move p.2) :=
    Primrec₂.mk (o_move (h.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_map (part_pr (o_a.comp h) (o_t.comp h) (o_v.comp h)) f

theorem o_right : Primrec₂ Ordinary.right := by
  apply Primrec₂.mk
  have h := Primrec.fst (α:=Ordinary) (β:=ℕ)
  have f : Primrec₂ (fun p : Ordinary × ℕ => p.1.move (p.2+1)) :=
    Primrec₂.mk (o_move (h.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_map (part_pr (o_a.comp h) (o_q.comp h) (o_t.comp h)) f

theorem o_raw : Primrec₂ Ordinary.raw := by
  apply Primrec₂.mk
  have h := Primrec.fst (α:=Ordinary) (β:=ℕ)
  have f : Primrec₂ (fun p : Ordinary × ℕ => fun k => p.1.left k ++ p.1.right k) :=
    Primrec₂.mk (Primrec.list_append.comp (o_left.comp (h.comp Primrec.fst) Primrec.snd)
      (o_right.comp (h.comp Primrec.fst) Primrec.snd))
  exact Primrec.list_append.comp (Primrec.list_take.comp (o_t.comp h) (o_a.comp h))
    (Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) f)

theorem special_data : Primrec specialData := by
  have v := Primrec.nat_sub.comp (Primrec.list_length (α:=Cell)) (Primrec.const 1)
  exact sBuild.comp (Primrec.id.pair ((owner_pr.comp Primrec.id v).pair v))

theorem s_extra : Primrec Special.extra := by
  have h := Primrec.list_length.comp (heads_pr.comp s_a (owner_pr.comp s_a s_e))
  exact Primrec.ite (Primrec.eq.comp (Primrec.beq.comp h (Primrec.const 1))
    (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

theorem bump_pr {i w : A → ℕ} {z : A → Cell} (p : Primrec i) (q : Primrec w) (u : Primrec z) :
    Primrec fun x => bump (i x) (w x) (z x) := by
  have h := Primrec.or.comp (column.comp u) (Primrec.nat_lt.comp (goal.comp u) p).decide
  exact Primrec.ite (Primrec.eq.comp h (Primrec.const true)) u
    (mk (depth.comp u) (addr.comp u) (star.comp u) (Primrec.nat_add.comp (goal.comp u) q))

theorem s_block : Primrec₂ Special.block := by
  apply Primrec₂.mk
  have h := Primrec.fst (α:=Special) (β:=ℕ)
  have x := h.comp (Primrec.fst (β:=Cell))
  have m := Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst (α:=Special × ℕ) (β:=Cell)))
    (Primrec.nat_sub.comp (s_v.comp x) (s_e.comp x))
  have f : Primrec₂ (fun p : Special × ℕ => bump p.1.e (p.2*p.1.width)) :=
    Primrec₂.mk (bump_pr (s_e.comp x) m Primrec.snd)
  exact Primrec.list_map (part_pr (s_a.comp h) (s_e.comp h) (s_v.comp h)) f

theorem s_raw : Primrec₂ Special.raw := by
  apply Primrec₂.mk
  have h := Primrec.fst (α:=Special) (β:=ℕ)
  have u := Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (s_extra.comp h))
  have f : Primrec₂ (fun p : Special × ℕ => p.1.block) :=
    Primrec₂.mk (s_block.comp (h.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_append.comp (Primrec.list_take.comp (s_e.comp h) (s_a.comp h))
    (Primrec.list_flatMap u f)

theorem raw_pr : Primrec₂ rawFS := by
  apply Primrec₂.mk
  have a := Primrec.fst (α:=Graph) (β:=ℕ)
  have v := Primrec.nat_sub.comp (Primrec.list_length.comp a) (Primrec.const 1)
  have z := atCell.comp a v
  exact Primrec.ite (Primrec.eq.comp (Primrec.beq.comp (depth.comp z) (Primrec.const 0))
      (Primrec.const true)) (Primrec.list_take.comp v a)
    (Primrec.ite (Primrec.eq.comp (column.comp z) (Primrec.const true))
      (s_raw.comp (special_data.comp a) Primrec.snd)
      (o_raw.comp (ordinary_data.comp a) Primrec.snd))

end BLBMS.PR
