import Bound.Names
/-! Evaluating interpreted relations on numerals commutes with
condensation: every numeral, including nonstandard ones, is fixed. -/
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
variable {C : Play W}
variable {Y : Type} {υ : Input D Y} {π : Y → X} {σ : Y → Obj D}
    {ξ η ζ : X → M.N} {P₀ : X → M.N → Prop}

theorem Refers.num_link (e : Refers W τ u) (c : Condensed W A B t f)
    (s : Based t f) {X₀ X₁ : X} (l : Linked t f τ X₀ X₁) :
    (Here (u X₀) ↔ Here (u X₁)) ∧ (Here (u X₀) → u X₀=u X₁) := by
  obtain ⟨m,r⟩ := e.link s l
  have q : Here (u X₀) ↔ Here (u X₁) := by
    unfold Here
    have Y := c.member m s.omega
    rw [s.fixed,r] at Y
    exact Y.symm
  refine ⟨q,fun k => ?_⟩
  obtain ⟨i,d⟩ := (numbers _).mp k
  exact d.symm.trans (((s.count i).2.symm.trans (congrArg f d)).trans r)

theorem Refers.on_pair (d : Numerical W) (a : Refers W τ u) (l : Refers W τ v)
    (k : Refers W τ w) : Testable W τ (fun x => Here (u x) ∧ Here (v x) ∧
      Here (w x) ∧ pack (u x) (v x) (w x)) := by
  apply Testable.trivial ((a.here d).plain.and ((l.here d).plain.and
    ((k.here d).plain.and (plain_pack d a.mark l.mark k.mark))))
  intro A B t f c s p q r
  obtain ⟨e,h⟩ := a.num_link c s r
  obtain ⟨e',h'⟩ := l.num_link c s r
  obtain ⟨e'',h''⟩ := k.num_link c s r
  rw [← e,← e',← e'']
  refine and_congr_right fun m => and_congr_right fun n =>
    and_congr_right fun t => ?_
  rw [h m,h' n,h'' t]

theorem Refers.on_rel (d : Numerical W) (a : Refers W τ u) (l : Refers W τ v)
    (m : LocalRelation W U) :
    Testable W τ (fun x => Here (u x) ∧ Here (v x) ∧ U (u x) (v x)) := by
  apply Testable.trivial ((a.here d).plain.and ((l.here d).plain.and (m a.mark l.mark)))
  intro A B t f c s p q r
  obtain ⟨e,h⟩ := a.num_link c s r
  obtain ⟨e',h'⟩ := l.num_link c s r
  rw [← e,← e']
  refine and_congr_right fun m => and_congr_right fun n => ?_
  rw [h m,h' n]

theorem NRead.two (d : Numerical W) {R : X → Obj D → Obj D → Prop}
    (m : NRead W τ ξ) (v : NRead W τ η)
    (p : Testable W (extra (extra τ)) (fun x => R x.1.1 x.1.2 x.2)) :
    Testable W τ (fun x => R x (natObj D (ξ x)) (natObj D (η x))) :=
  m.bind (R:=fun x z => R x z (natObj D (η x))) d
    (NRead.bind (R:=fun w z => R w.1 w.2 z) d v.fst p)

theorem NRead.pair (d : Numerical W) (m : NRead W τ ξ) (v : NRead W τ η) :
    NRead W τ (fun x => D.B.ar.raw.pair (ξ x) (η x)) := by
  intro Y υ ρ e σ f
  have h := NRead.two d (m.pull e) (v.pull e)
    (R:=fun t x y => Here x ∧ Here y ∧ Here (σ t) ∧ pack x y (σ t))
    (Refers.on_pair d (Refers.snd W υ).fst (Refers.snd W _) f.fst.fst)
  refine h.congr fun t => ⟨?_,?_⟩
  · rintro ⟨_,_,l,r⟩
    obtain ⟨j,g⟩ := (numbers _).mp l
    rw [←g] at r ⊢
    exact congrArg _ (pack_eq _ _ _ _ |>.mp r).symm
  intro z
  rw [z]
  exact ⟨nat_mem _ _,nat_mem _ _,nat_mem _ _,(pack_eq _ _ _ _).mpr rfl⟩

theorem NRead.rel (d : Numerical W) {Q : M.N → M.N → Prop}
    (p : ∃ R, LocalRelation W R ∧ ∀ i j, R (natObj D i) (natObj D j) ↔ Q i j)
    (m : NRead W τ ξ) (v : NRead W τ η) :
    Testable W τ (fun x => Q (ξ x) (η x)) := by
  obtain ⟨R,t,e⟩ := p
  have h := NRead.two d m v
    (R:=fun _ x y => Here x ∧ Here y ∧ R x y)
    (Refers.on_rel d (Refers.snd W τ).fst (Refers.snd W _) t)
  exact h.congr fun _ => (and_iff_right (nat_mem _ _)).trans
    ((and_iff_right (nat_mem _ _)).trans (e _ _))

theorem NRead.eq (d : Numerical W) (m : NRead W τ ξ) (v : NRead W τ η) :
    Testable W τ (fun x => ξ x=η x) :=
  NRead.rel d (Q:=Eq) ⟨Eq,fun _ _ _ _ h k => Plain.eq h k,
    fun _ _ => (nat_inj D).eq_iff⟩ m v

end GapStudy.ThreeSort.Local.Obj.BLBMS
