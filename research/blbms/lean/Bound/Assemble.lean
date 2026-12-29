import Bound.Entries
/-! Build two aligned tables simultaneously. The relation on
tables need only be local and be preserved by the indicated
synchronized insertions. -/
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
variable {t₀ : History.TrueArithmetic M}
open OneY.PairPTO.ACA (lessIndex)
open Arith (World genuine)

open _root_.BLBMS.Numeric
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {P₁ P₂ H₁ H₂ e₁ e₂ e₃ r₁ r₂ i₁ i₂ j₁ j₂ n₁ n₂ d₁ d₂ : M.N}
    {ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : X → M.N}
variable {O O' O₁ O₂ O₃ : M.N → Obj D}

local notation "𝔸" => world D t₀

variable {B₁ B₂ Z₀ : Obj D → Obj D → Prop} {A₁ A₂ : M.N → Obj D → Prop}
    {B₀ : M.N → Prop}


theorem make_tables (d : Numerical W) (ha : W.has a) (hb : W.has b)
    (la : Admits a) (lb : Admits b)
    (u : LocalTable W A₁) (v : LocalTable W A₂) (r : LocalRelation W Z₀)
    (s : PartialFn A₁) (t : PartialFn A₂)
    (pa : ∀ i y, A₁ i y → before y a) (pb : ∀ i y, A₂ i y → before y b)
    (dom : ∀ i, (∃ x, A₁ i x) ↔ ∃ y, A₂ i y)
    (n : BoundedKeys A₁) (zero : Z₀ (tag D 0) (tag D 0))
    (put : ∀ i x y h k, A₁ i x → A₂ i y → Z₀ h k →
      Z₀ (adj h (pair (natObj D i) x)) (adj k (pair (natObj D i) y))) :
    ∃ h k, before h a ∧ before k b ∧ Z₀ h k ∧ Exact h A₁ ∧ Exact k A₂ := by
  have p := build_plain d ha hb u v r
  have f : ∀ i, Here i → BuiltPair a b A₁ A₂ Z₀ i := by
    apply (well_mem d.omega).induct d.omega (p.fast.sep d.omega)
    intro i m ih
    obtain ⟨i,rfl⟩ := (numbers _).mp m
    rcases D.B.ar.pred i with rfl|⟨j,rfl⟩
    · exact ⟨_,la.lt (tag_mem _ 0),_,lb.lt (tag_mem _ 0),zero,Seen.empty _ _,Seen.empty _ _⟩
    obtain ⟨h,w,k,e,q,L,H⟩ := ih _ (nat_mem D j) ((nat_succ _ _).mpr (.inr rfl))
    by_cases yes : ∃ x, A₁ j x
    · obtain ⟨y,g⟩ := (dom j).mp yes
      obtain ⟨x,bx⟩ := yes
      exact ⟨_,pack_adj la w (la.pack (la.lt (nat_mem D j)) (pa _ _ bx)),
        _,pack_adj lb e (lb.pack (lb.lt (nat_mem D j)) (pb _ _ g)),
        put _ _ _ _ _ bx g q,L.put s bx,H.put t g⟩
    exact ⟨_,w,_,e,q,L.skip (fun _ h => yes ⟨_,h⟩),
      H.skip (fun _ h => yes ((dom j).mpr ⟨_,h⟩))⟩
  obtain ⟨N,j⟩ := n
  obtain ⟨h,w,k,e,q,L,H⟩ := f _ (nat_mem D N)
  refine ⟨_,_,w,e,q,L.entire w pa j,H.entire e pb ?_⟩
  intro i y g
  obtain ⟨x,u⟩ := (dom i).mpr ⟨_,g⟩
  exact j _ _ u

theorem make_table (d : Numerical W) (ha : W.has a) (la : Admits a)
    (u : LocalTable W A₁) (s : PartialFn A₁)
    (pa : ∀ i y, A₁ i y → before y a) (n : BoundedKeys A₁) :
    ∃ h, before h a ∧ Exact h A₁ := by
  have e : LocalRelation W (fun x y => x=y) := fun _ _ _ _ l r => Plain.eq l r
  obtain ⟨h,_,l,_,_,w,_⟩ := make_tables d ha ha la la u u e s s pa pa (fun _ => Iff.rfl)
    n rfl (fun _ _ _ _ _ l m k => by rw [s l m,k])
  exact ⟨_,l,w⟩

theorem make_hull (P : Point E g p a) (v : Equipped E)
    (u : LocalTable W A₁) (s : PartialFn A₁)
    (pa : ∀ i y, A₁ i y → InHull (Ask g) p a y) (n : BoundedKeys A₁) :
    ∃ h, InHull (Ask g) p a h ∧ Exact h A₁ := by
  have e : LocalRelation W (fun x y => InHull (Ask g) p a x ∧ x=y) := by
    intro X τ u v m k
    exact (plain4 (F:=fun g p a i => InHull (Ask g) p a i)
      (fun f => hull_test P.numbers (.full f)) (Mark.const P.table)
      (Mark.const (Scope.down P.here P.gap)) (Mark.const P.here) m).and (Plain.eq m k)
  have r := fun i y h => (pa i y h).low
  obtain ⟨h,_,_,_,l,w,_⟩ := make_tables P.numbers P.here P.here P.top P.top u u e s s r r
    (fun _ => Iff.rfl) n ⟨P.hull_tag 0,rfl⟩ (by
      intro i x y h k l m q
      exact ⟨P.insert v q.1 (P.hull_pair (P.hull_lit (P.base.lt (nat_mem _ i))) (pa _ _ l)),
        by rw [s l m,q.2]⟩)
  exact ⟨_,l.1,w⟩

#print axioms make_tables
#print axioms make_hull
end GapStudy.ThreeSort.Local.Obj.BLBMS
