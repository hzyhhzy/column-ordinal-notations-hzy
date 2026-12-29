import Bound.Register
/-! Agreement on the common domain is an internal induction, including
when the number of slots is nonstandard. No external well-foundedness
of the model's ordinals is required. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

def MatchAt (g h b i : Obj D) := ∀ x, before x b → (Ask g b i x ↔ Ask h b i x)
def AgreeAt (g h k : Obj D) :=
  ∀ b, before b k → ∀ i, before i k → k=pair b i → MatchAt g h b i

theorem agree_iff : AgreeAt g h (pair b i) ↔ MatchAt g h b i := by
  refine ⟨fun q => q _ (before_pair _ _).1 _ (before_pair _ _).2 rfl,?_⟩
  intro u c _ j _ e
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact u

theorem match_test (p : Refers W τ u) (q : Refers W τ v) (r : Refers W τ w)
    (s : Refers W τ u₁) : Testable W τ (fun x => MatchAt (u x) (v x) (w x) (u₁ x)) := by
  unfold MatchAt
  repeat' first | apply ask_test | bounded_step

theorem agree_test (p : Refers W τ u) (q : Refers W τ v) (r : Refers W τ w) :
    Testable W τ (fun x => AgreeAt (u x) (v x) (w x)) := by
  unfold AgreeAt
  repeat' first | apply match_test | bounded_step

theorem window_congr (e : ∀ c j, Prior b i c j → MatchAt g h c j) :
    Window g b i = Window h b i := by
  funext c j x; apply propext
  exact and_congr_right fun m => and_congr_right (e c j m x)

theorem Recipe.Records.compare (p : L.Records G z g) (q : L.Records G z h)
    (d : Numerical W) (s : W.has g) (t : W.has h) (l : W.has z) (o : Ordinal z)
    (m : mem b z ∨ b=z) (u : Here i) : MatchAt g h b i := by
  have k := Scope.product (Scope.adj l l) d.omega
  have F : Fast W (OneArg D) (AgreeAt g h) :=
    (plain3 (F:=AgreeAt) (fun x y z => agree_test x y z)
      (Mark.const s) (Mark.const t) (Mark.id W)).fast
  refine agree_iff.mp ((clock_well d l).induct k (F.sep k) ?_ _ (mem_clock.mpr ⟨m,u⟩))
  intro j v ih
  obtain ⟨a,n,A,N,rfl⟩ := (mem_product _ _ _).mp v
  have V := (mem_adj _ _ _).mp A
  have E : Window g a n = Window h a n := by
    apply window_congr
    intro c k e
    have R := e.clock o V
    exact agree_iff.mp (ih _ R.1 R.2)
  apply agree_iff.mpr
  intro x w
  rw [p.read V n N x w,q.read V n N x w,Body,Body,E]

theorem Recipe.Records.agree (p : L.Records G z g) (q : L.Records G c h)
    (d : Numerical W) (s : W.has g) (t : W.has h) (l : W.has z)
    (o : Ordinal z) (v : Ordinal c)
    (m : mem b z ∨ b=z) (w : mem b c ∨ b=c) (u : Here i) : MatchAt g h b i :=
  (p.shrink o m).compare (q.shrink v w) d s t
    (m.elim (Scope.down l) (fun e => e.symm ▸ l))
    (m.elim (member_ord o) (fun e => e.symm ▸ o)) (.inr rfl) u

#print axioms Recipe.Records.agree
end GapStudy.ThreeSort.Local.Obj.BLBMS
