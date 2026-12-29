import Bound.Replace
/-! Safety at a fixed last label. Counterexamples are internal
tables, ranked by the canonical order. This formulation also works
in a model with nonstandard finite plays. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

variable {δ : X → Oracle D} {m n : ℕ} {U : Obj D → Obj D → Prop}
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}

variable {P H I : Obj D → Prop} {T₀ : Obj D → Obj D → Prop}

def Losing (P : Obj D → Prop) (U : Obj D → Obj D → Prop) (v : Obj D) :=
  ∀ i, before i v → ∀ x, before x v → At v i x → P x →
    ∃ j, before j i ∧ ∃ y, before y v ∧ At v j y ∧ U x y

def Safe (b : Obj D) (P : Obj D → Prop) (U : Obj D → Obj D → Prop) (x : Obj D) :=
  before x b ∧ ¬∃ v, before v b ∧ Losing P U v ∧ ∃ i, before i v ∧ At v i x

theorem Losing.start (f : ¬P x) (i : Obj D) :
    Losing P U (adj (tag D 0) (pair i x)) := by
  intro j _ y _ e h
  rcases entry_adj.mp e with t|⟨rfl,rfl⟩
  · exact (nat_zero _ t).elim
  exact (f h).elim

theorem Losing.add (m : Losing P U h) (l : At h i y) (k : U x y) :
    Losing P U (adj h (pair h x)) := by
  intro j _ z _ s v
  have e : Sub h (adj h (pair h x)) := fun _ t => (mem_adj _ _ _).mpr (.inl t)
  rcases entry_adj.mp s with f|⟨H,Z⟩
  · obtain ⟨j',w,y',_,g,u⟩ := m j f.bounds.1 z f.bounds.2 f v
    have a : At (adj h (pair h x)) j' y' := e _ g
    exact ⟨_,w,_,a.bounds.2,a,u⟩
  subst j z
  have a : At (adj h (pair h x)) i y := e _ l
  exact ⟨_,l.bounds.1,_,a.bounds.2,a,k⟩

theorem Safe.exclude (m : Safe b P U x) (q : before h b)
    (e : Losing P U h) (f : At h i x) : False :=
  m.2 ⟨h,q,e,i,f.bounds.1,f⟩

theorem Safe.now (m : Safe b P U x) (o : Admits b) : P x := by
  by_contra q
  have e := o.lt (tag_mem D 0)
  exact m.exclude (pack_adj o e (o.pack e m.1)) (Losing.start q _)
    (entry_adj.mpr (.inr ⟨rfl,rfl⟩))

theorem Safe.step (m : Safe b P U x) (o : Admits b) (t : U x y) (s : before y b) :
    Safe b P U y := by
  refine ⟨s,?_⟩
  rintro ⟨v,u,q,i,_,a⟩
  exact m.exclude (pack_adj o u (o.pack u m.1)) (q.add a t) (entry_adj.mpr (.inr ⟨rfl,rfl⟩))

theorem entry_plain (a : Mark W τ u) (l : Mark W τ v) (s : Mark W τ w) :
    Plain W τ (fun x => At (u x) (v x) (w x)) :=
  plain3 (F:=At) (fun x y z => x.entry y z) a l s

theorem inv_plain (w : W.has h) (p : Plain W (OneArg D) I) :
    Plain W (OneArg D) (fun i => ∃ x, before x h ∧ At h i x ∧ I x) :=
  Plain.some (R:=fun i x => At h i x ∧ I x) true (Mark.const w)
    ((entry_plain (Mark.const w) (Mark.id W).fst (Mark.snd _ _)).and
      (p.comp (Subst.one (Mark.snd _ _))))

theorem safe_of_invariant (s : W.has b) (p : Plain W (OneArg D) I)
    (start : I x) (l : ∀ x, I x → before x b ∧ P x)
    (step : ∀ x y, I x → U x y → before y b → I y) :
    Safe b P U x := by
  refine ⟨(l _ start).1,?_⟩
  rintro ⟨v,u,h,i,j,e⟩
  have w := Scope.lower s u
  obtain ⟨A,a,t⟩ := Scope.part_set (c:=true) w
  obtain ⟨z,_,Z⟩ := (inv_plain w p).fast.sep a
  obtain ⟨r,r₀,r₁⟩ := least z ⟨i,(Z _).mpr ⟨(t _).mpr j,_,e.bounds.2,e,start⟩⟩
  obtain ⟨_,y,d,m,f⟩ := (Z _).mp r₀
  obtain ⟨k,lt,y',g,b',e'⟩ := h r m.bounds.1 y d m (l _ f).2
  exact r₁ k lt ((Z _).mpr ⟨(t _).mpr b'.bounds.1,_,g,b',
    step _ _ f e' (Obj.trans g u)⟩)

#print axioms safe_of_invariant
end GapStudy.ThreeSort.Local.Obj.BLBMS
