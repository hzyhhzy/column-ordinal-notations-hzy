import ZThree.Condensation
import ZThree.Prepared
import ZThree.MoreTracks
/-! Bounded tests with two uses. A test admits separation in the
working scope. A finite closure demand makes the same test commute
with the chosen collapse. All quantification is over earlier objects
or members and is interpreted in the original object structure. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

structure Based (t : Obj D) (f : Obj D → Obj D) : Prop where
  pair : Paired t
  omega : mem (omegaObj D) t
  fixed : f (omegaObj D) = omegaObj D
  count : ∀ i : M.N, mem (natObj D i) t ∧ f (natObj D i) = natObj D i

structure Linked (t : Obj D) (f : Obj D → Obj D) (τ : Input D X) (p q : X) : Prop where
  dom : WithinSet t τ p
  image : ∀ v ∈ τ, f (v p) = v q

omit [OrderedBasis D] in
theorem Linked.bind {p q : X} (e : Linked t f τ p q) (m : mem z t) :
    Linked t f (extra τ) (p,z) (q,f z) := by
  refine ⟨e.dom.bind m,?_⟩
  rintro _ (rfl|⟨u,rfl⟩)
  · rfl
  exact e.image _ u.property

omit [OrderedBasis D] in
theorem Linked.first {p q : X × Obj D} (e : Linked t f (extra τ) p q) :
    Linked t f τ p.1 q.1 := ⟨e.dom.fst,fun _ h => e.image _ (Route.fst τ h)⟩

structure Refers (W : Scope D) (τ : Input D X) (u : X → Obj D) : Prop where
  mark : Mark W τ u
  link : ∀ {t f}, Based t f → ∀ {p q}, Linked t f τ p q → mem (u p) t ∧ f (u p) = u q

theorem Refers.fst (m : Refers W τ u) : Refers W (extra τ) (fun x => u x.1) :=
  ⟨m.mark.fst,fun {_ _} h {_ _} e => m.link h e.first⟩

theorem Refers.var (W : Scope D) (m : u ∈ τ) : Refers W τ u :=
  ⟨.inl m,fun {_ _} _ {_ _} e => ⟨e.dom _ m,e.image _ m⟩⟩

theorem Refers.snd (W : Scope D) (τ : Input D X) : Refers W (extra τ) Prod.snd :=
  .var W (.inl rfl)

theorem Refers.one (W : Scope D) : Refers W (OneArg D) id := .var W rfl
theorem Refers.left (W : Scope D) : Refers W (TwoArgs D) Prod.fst := .var W (.inl rfl)
theorem Refers.right (W : Scope D) : Refers W (TwoArgs D) Prod.snd := .var W (.inr rfl)

theorem Refers.omega (d : Numerical W) : Refers W τ (fun _ => omegaObj D) :=
  ⟨.const d.omega,fun {_ _} h {_ _} _ => ⟨h.omega,h.fixed⟩⟩

theorem Refers.nat (d : Numerical W) (i : M.N) : Refers W τ (fun _ => natObj D i) :=
  ⟨.const (Scope.down d.omega (nat_mem D i)),fun {_ _} h {_ _} _ => h.count i⟩

def Corresponds (W : Scope D) (A : Space D) (τ : Input D X) (P : X → Prop) (t : Obj D) :=
  ∀ {B f}, Condensed W A B t f → Based t f → ∀ {p q}, Linked t f τ p q → (P p ↔ P q)

structure Testable (W : Scope D) (τ : Input D X) (P : X → Prop) : Prop where
  plain : Plain W τ P
  demand : ∀ {A μ}, Setting W (level A) μ → Track W (level A) τ →
      Demand W (level A) μ (Corresponds W A τ P)

theorem Testable.trivial (m : Plain W τ P)
    (h : ∀ {A B t f}, Condensed W A B t f → Based t f →
      ∀ {p q}, Linked t f τ p q → (P p ↔ P q)) : Testable W τ P :=
  ⟨m,fun s _ => (Demand.trivial s).weaken fun _ _ _ _ => h⟩

theorem Testable.congr (m : Testable W τ P) (e : ∀ p, P p ↔ Q p) : Testable W τ Q :=
  (show P=Q from funext fun p => propext (e p)) ▸ m

theorem Testable.neg (m : Testable W τ P) : Testable W τ (fun x => ¬P x) := by
  refine ⟨m.plain.neg,fun s t => (m.demand s t).weaken ?_⟩
  intro _ _ _ u _ _ c h _ _ e
  exact not_congr (u c h e)

theorem Testable.and (m : Testable W τ P) (q : Testable W τ Q) :
    Testable W τ (fun x => P x ∧ Q x) := by
  refine ⟨m.plain.and q.plain,fun s t => ((m.demand s t).and s (q.demand s t)).weaken ?_⟩
  intro _ _ _ g _ _ c h _ _ e
  exact and_congr (g.1 c h e) (g.2 c h e)

theorem Testable.or (m : Testable W τ P) (q : Testable W τ Q) :
    Testable W τ (fun x => P x ∨ Q x) := by
  refine ⟨m.plain.or q.plain,fun s t => ((m.demand s t).and s (q.demand s t)).weaken ?_⟩
  intro _ _ _ g _ _ c h _ _ e
  exact or_congr (g.1 c h e) (g.2 c h e)

theorem Testable.imp (m : Testable W τ P) (q : Testable W τ Q) :
    Testable W τ (fun x => P x → Q x) := by
  refine ⟨m.plain.imp q.plain,fun s t => ((m.demand s t).and s (q.demand s t)).weaken ?_⟩
  intro _ _ _ g _ _ c h _ _ e
  exact imp_congr (g.1 c h e) (g.2 c h e)

theorem Testable.iff (m : Testable W τ P) (q : Testable W τ Q) :
    Testable W τ (fun x => P x ↔ Q x) := by
  refine ⟨fun _ w _ _ _ l => (m.plain w l).iff (q.plain w l),fun s t => ((m.demand s t).and s (q.demand s t)).weaken ?_⟩
  intro _ _ _ g _ _ c h _ _ e
  exact iff_congr (g.1 c h e) (g.2 c h e)

theorem Refers.eq (l : Refers W τ u) (r : Refers W τ v) :
    Testable W τ (fun x => u x = v x) := by
  apply Testable.trivial (Plain.eq l.mark r.mark)
  intro A B t f c h p q e
  obtain ⟨g,w⟩ := l.link h e
  obtain ⟨j,k⟩ := r.link h e
  rw [←w,←k,c.inject g j]

theorem Refers.mem (l : Refers W τ u) (r : Refers W τ v) :
    Testable W τ (fun x => Obj.mem (u x) (v x)) := by
  apply Testable.trivial (Plain.mem l.mark r.mark)
  intro A B t f c h p q e
  obtain ⟨g,w⟩ := l.link h e
  obtain ⟨j,k⟩ := r.link h e
  rw [←w,←k,c.member g j]

theorem Refers.before (l : Refers W τ u) (r : Refers W τ v) :
    Testable W τ (fun x => Obj.before (u x) (v x)) := by
  apply Testable.trivial (Plain.before l.mark r.mark)
  intro A B t f c h p q e
  obtain ⟨g,w⟩ := l.link h e
  obtain ⟨j,k⟩ := r.link h e
  rw [←w,←k,c.order g j]

end GapStudy.ThreeSort.Local.Obj.BLBMS
