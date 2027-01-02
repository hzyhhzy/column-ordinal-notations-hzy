import Bound.Measure
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

theorem plain1 {F : Obj D → Prop} {x1 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 : Y → Obj D},
       Refers W υ x1 →
       Testable W υ (fun y => F (x1 y)))
    (m1 : Mark W τ x1) :
    Plain W τ (fun x => F (x1 x)) :=
  (p (Refers.one W)).plain.comp (Subst.one m1)

theorem plain2 {F : Obj D → Obj D → Prop} {x1 x2 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 →
       Testable W υ (fun y => F (x1 y) (x2 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) :
    Plain W τ (fun x => F (x1 x) (x2 x)) :=
  (p (Refers.left W) (Refers.right W)).plain.comp (Subst.two m1 m2)

theorem plain3 {F : Obj D → Obj D → Obj D → Prop} {x1 x2 x3 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x)) :=
  (p (Refers.left W).fst (Refers.right W).fst (Refers.snd W (TwoArgs D))).plain.comp ((Subst.two m1 m2).bind m3)

theorem plain4 {F : Obj D → Obj D → Obj D → Obj D → Prop} {x1 x2 x3 x4 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) (m4 : Mark W τ x4) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x) (x4 x)) :=
  (p (Refers.left W).fst.fst (Refers.right W).fst.fst (Refers.snd W (TwoArgs D)).fst (Refers.snd W (extra (TwoArgs D)))).plain.comp (((Subst.two m1 m2).bind m3).bind m4)

theorem plain5 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Prop} {x1 x2 x3 x4 x5 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) (m4 : Mark W τ x4) (m5 : Mark W τ x5) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x) (x4 x) (x5 x)) :=
  (p (Refers.left W).fst.fst.fst (Refers.right W).fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst (Refers.snd W (extra (TwoArgs D))).fst (Refers.snd W (extra (extra (TwoArgs D))))).plain.comp ((((Subst.two m1 m2).bind m3).bind m4).bind m5)

theorem plain6 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Prop} {x1 x2 x3 x4 x5 x6 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 x6 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 → Refers W υ x6 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y) (x6 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) (m4 : Mark W τ x4) (m5 : Mark W τ x5) (m6 : Mark W τ x6) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x) (x4 x) (x5 x) (x6 x)) :=
  (p (Refers.left W).fst.fst.fst.fst (Refers.right W).fst.fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst.fst (Refers.snd W (extra (TwoArgs D))).fst.fst (Refers.snd W (extra (extra (TwoArgs D)))).fst (Refers.snd W (extra (extra (extra (TwoArgs D)))))).plain.comp (((((Subst.two m1 m2).bind m3).bind m4).bind m5).bind m6)

theorem plain7 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Prop} {x1 x2 x3 x4 x5 x6 x7 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 x6 x7 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 → Refers W υ x6 → Refers W υ x7 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y) (x6 y) (x7 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) (m4 : Mark W τ x4) (m5 : Mark W τ x5) (m6 : Mark W τ x6) (m7 : Mark W τ x7) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x) (x4 x) (x5 x) (x6 x) (x7 x)) :=
  (p (Refers.left W).fst.fst.fst.fst.fst (Refers.right W).fst.fst.fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst.fst.fst (Refers.snd W (extra (TwoArgs D))).fst.fst.fst (Refers.snd W (extra (extra (TwoArgs D)))).fst.fst (Refers.snd W (extra (extra (extra (TwoArgs D))))).fst (Refers.snd W (extra (extra (extra (extra (TwoArgs D))))))).plain.comp ((((((Subst.two m1 m2).bind m3).bind m4).bind m5).bind m6).bind m7)

theorem plain8 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Prop} {x1 x2 x3 x4 x5 x6 x7 x8 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 x6 x7 x8 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 → Refers W υ x6 → Refers W υ x7 → Refers W υ x8 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y) (x6 y) (x7 y) (x8 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) (m4 : Mark W τ x4) (m5 : Mark W τ x5) (m6 : Mark W τ x6) (m7 : Mark W τ x7) (m8 : Mark W τ x8) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x) (x4 x) (x5 x) (x6 x) (x7 x) (x8 x)) :=
  (p (Refers.left W).fst.fst.fst.fst.fst.fst (Refers.right W).fst.fst.fst.fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst.fst.fst.fst (Refers.snd W (extra (TwoArgs D))).fst.fst.fst.fst (Refers.snd W (extra (extra (TwoArgs D)))).fst.fst.fst (Refers.snd W (extra (extra (extra (TwoArgs D))))).fst.fst (Refers.snd W (extra (extra (extra (extra (TwoArgs D)))))).fst (Refers.snd W (extra (extra (extra (extra (extra (TwoArgs D)))))))).plain.comp (((((((Subst.two m1 m2).bind m3).bind m4).bind m5).bind m6).bind m7).bind m8)

theorem plain9 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Prop} {x1 x2 x3 x4 x5 x6 x7 x8 x9 : X → Obj D}
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 x6 x7 x8 x9 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 → Refers W υ x6 → Refers W υ x7 → Refers W υ x8 → Refers W υ x9 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y) (x6 y) (x7 y) (x8 y) (x9 y)))
    (m1 : Mark W τ x1) (m2 : Mark W τ x2) (m3 : Mark W τ x3) (m4 : Mark W τ x4) (m5 : Mark W τ x5) (m6 : Mark W τ x6) (m7 : Mark W τ x7) (m8 : Mark W τ x8) (m9 : Mark W τ x9) :
    Plain W τ (fun x => F (x1 x) (x2 x) (x3 x) (x4 x) (x5 x) (x6 x) (x7 x) (x8 x) (x9 x)) :=
  (p (Refers.left W).fst.fst.fst.fst.fst.fst.fst (Refers.right W).fst.fst.fst.fst.fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst.fst.fst.fst.fst (Refers.snd W (extra (TwoArgs D))).fst.fst.fst.fst.fst (Refers.snd W (extra (extra (TwoArgs D)))).fst.fst.fst.fst (Refers.snd W (extra (extra (extra (TwoArgs D))))).fst.fst.fst (Refers.snd W (extra (extra (extra (extra (TwoArgs D)))))).fst.fst (Refers.snd W (extra (extra (extra (extra (extra (TwoArgs D))))))).fst (Refers.snd W (extra (extra (extra (extra (extra (extra (TwoArgs D))))))))).plain.comp ((((((((Subst.two m1 m2).bind m3).bind m4).bind m5).bind m6).bind m7).bind m8).bind m9)

end GapStudy.ThreeSort.Local.Obj.BLBMS
