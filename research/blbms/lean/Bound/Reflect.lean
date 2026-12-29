import Bound.Arguments
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

omit [OrderedBasis D] in
theorem linked_one (f : Obj D → Obj D) (l : mem x t) :
    Linked t f (OneArg D) x (f x) := ⟨WithinSet.one l,by rintro _ rfl; rfl⟩

omit [OrderedBasis D] in
theorem linked_two (f : Obj D → Obj D) (l : mem x t) (r : mem y t) :
    Linked t f (TwoArgs D) (x,y) (f x,f y) :=
  ⟨by rintro _ (rfl|rfl); exact l; exact r,by rintro _ (rfl|rfl) <;> rfl⟩

theorem reflect1 {F : Obj D → Prop} (s : Setting W (level A) μ)
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 : Y → Obj D},
       Refers W υ x1 →
       Testable W υ (fun y => F (x1 y))) :
    Demand W (level A) μ (fun t => ∀ {B f}, Condensed W A B t f → Based t f →
      ∀ {x1}, mem x1 t →
      (F x1 ↔ F (f x1))) := by
  refine ((p (Refers.one W)).demand s (Track.one W _)).weaken ?_
  intro t _ _ h B f c b x1 m1
  exact h c b (linked_one f m1)

theorem reflect2 {F : Obj D → Obj D → Prop} (s : Setting W (level A) μ)
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 →
       Testable W υ (fun y => F (x1 y) (x2 y))) :
    Demand W (level A) μ (fun t => ∀ {B f}, Condensed W A B t f → Based t f →
      ∀ {x1 x2}, mem x1 t → mem x2 t →
      (F x1 x2 ↔ F (f x1) (f x2))) := by
  refine ((p (Refers.left W) (Refers.right W)).demand s (Track.two s)).weaken ?_
  intro t _ _ h B f c b x1 x2 m1 m2
  exact h c b (linked_two f m1 m2)

theorem reflect3 {F : Obj D → Obj D → Obj D → Prop} (s : Setting W (level A) μ)
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y))) :
    Demand W (level A) μ (fun t => ∀ {B f}, Condensed W A B t f → Based t f →
      ∀ {x1 x2 x3}, mem x1 t → mem x2 t → mem x3 t →
      (F x1 x2 x3 ↔ F (f x1) (f x2) (f x3))) := by
  refine ((p (Refers.left W).fst (Refers.right W).fst (Refers.snd W (TwoArgs D))).demand s ((Track.two s).up s)).weaken ?_
  intro t _ _ h B f c b x1 x2 x3 m1 m2 m3
  exact h c b ((linked_two f m1 m2).bind m3)

theorem reflect4 {F : Obj D → Obj D → Obj D → Obj D → Prop} (s : Setting W (level A) μ)
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y))) :
    Demand W (level A) μ (fun t => ∀ {B f}, Condensed W A B t f → Based t f →
      ∀ {x1 x2 x3 x4}, mem x1 t → mem x2 t → mem x3 t → mem x4 t →
      (F x1 x2 x3 x4 ↔ F (f x1) (f x2) (f x3) (f x4))) := by
  refine ((p (Refers.left W).fst.fst (Refers.right W).fst.fst (Refers.snd W (TwoArgs D)).fst (Refers.snd W (extra (TwoArgs D)))).demand s (((Track.two s).up s).up s)).weaken ?_
  intro t _ _ h B f c b x1 x2 x3 x4 m1 m2 m3 m4
  exact h c b (((linked_two f m1 m2).bind m3).bind m4)

theorem reflect5 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Prop} (s : Setting W (level A) μ)
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y))) :
    Demand W (level A) μ (fun t => ∀ {B f}, Condensed W A B t f → Based t f →
      ∀ {x1 x2 x3 x4 x5}, mem x1 t → mem x2 t → mem x3 t → mem x4 t → mem x5 t →
      (F x1 x2 x3 x4 x5 ↔ F (f x1) (f x2) (f x3) (f x4) (f x5))) := by
  refine ((p (Refers.left W).fst.fst.fst (Refers.right W).fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst (Refers.snd W (extra (TwoArgs D))).fst (Refers.snd W (extra (extra (TwoArgs D))))).demand s ((((Track.two s).up s).up s).up s)).weaken ?_
  intro t _ _ h B f c b x1 x2 x3 x4 x5 m1 m2 m3 m4 m5
  exact h c b ((((linked_two f m1 m2).bind m3).bind m4).bind m5)

theorem reflect6 {F : Obj D → Obj D → Obj D → Obj D → Obj D → Obj D → Prop} (s : Setting W (level A) μ)
    (p : ∀ {Y : Type} {υ : Input D Y} {x1 x2 x3 x4 x5 x6 : Y → Obj D},
       Refers W υ x1 → Refers W υ x2 → Refers W υ x3 → Refers W υ x4 → Refers W υ x5 → Refers W υ x6 →
       Testable W υ (fun y => F (x1 y) (x2 y) (x3 y) (x4 y) (x5 y) (x6 y))) :
    Demand W (level A) μ (fun t => ∀ {B f}, Condensed W A B t f → Based t f →
      ∀ {x1 x2 x3 x4 x5 x6}, mem x1 t → mem x2 t → mem x3 t → mem x4 t → mem x5 t → mem x6 t →
      (F x1 x2 x3 x4 x5 x6 ↔ F (f x1) (f x2) (f x3) (f x4) (f x5) (f x6))) := by
  refine ((p (Refers.left W).fst.fst.fst.fst (Refers.right W).fst.fst.fst.fst (Refers.snd W (TwoArgs D)).fst.fst.fst (Refers.snd W (extra (TwoArgs D))).fst.fst (Refers.snd W (extra (extra (TwoArgs D)))).fst (Refers.snd W (extra (extra (extra (TwoArgs D)))))).demand s (((((Track.two s).up s).up s).up s).up s)).weaken ?_
  intro t _ _ h B f c b x1 x2 x3 x4 x5 x6 m1 m2 m3 m4 m5 m6
  exact h c b (((((linked_two f m1 m2).bind m3).bind m4).bind m5).bind m6)

end GapStudy.ThreeSort.Local.Obj.BLBMS
