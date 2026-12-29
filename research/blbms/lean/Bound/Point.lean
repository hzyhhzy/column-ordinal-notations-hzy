import Bound.Determinacy
/-! Evaluation at a single column and endpoint. These are equations,
so they support both constructing and inverting computations. -/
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

structure Grounded (E : Engine W) (g z : Obj D) : Prop where
  ordinal : Ordinal z
  here : W.has z
  table : W.has g
  numbers : Numerical W
  rule : ∀ ⦃a⦄, (mem a z ∨ a=z) → ∀ ⦃p i x⦄,
    Run (Ask g) a p i x ↔ E.Result (Ask g) a p i x
  unique : ∀ ⦃a⦄, (mem a z ∨ a=z) → UniqueAt (Ask g) a

theorem Tower.grounded (s : Tower L G K g b c) (v : Implements L E) :
    Grounded E g b :=
  ⟨s.limit.ord,s.top,s.table,s.scope.numbers,
    fun _ m _ _ _ => v.evaluates s.records m,fun _ m =>
      v.uniqueAt s.records s.scope.numbers s.table s.top s.limit.ord m⟩

theorem Grounded.down (s : Grounded E g z) (v : mem b z) : Grounded E g b :=
  ⟨member_ord s.ordinal v,Scope.down s.here v,s.table,s.numbers,
    fun _ m => s.rule (.inl <| m.elim (fun h => s.ordinal.1 _ v _ h) fun e => e.symm ▸ v),
    fun _ m => s.unique (.inl <| m.elim (fun h => s.ordinal.1 _ v _ h) fun e => e.symm ▸ v)⟩

structure Point (E : Engine W) (g p a : Obj D) : Prop extends Grounded E g a where
  base : Admits p
  top : Admits a
  gap : mem p a

noncomputable def tuple (x y : Obj D) := Node 2 (pair x y)
noncomputable def atom (n : ℕ) (i : Obj D) := Node 3 (tuple (Node 0 (tag D n)) i)

namespace Point
variable (P : Point E g p a)
include P

theorem below (l : mem x a) (t : Admits x) (r : mem p x) : Point E g p x :=
  ⟨P.toGrounded.down l,P.base,t,r⟩

theorem eval : Run (Ask g) a p i x ↔ Proves (E.op (Ask g) a) p a i x :=
  (P.rule (.inr rfl)).trans
    ((and_iff_right P.top).trans ((and_iff_right P.base).trans (and_iff_right P.gap)))

theorem code (v : Run (Ask g) a p i x) : before i p := (P.eval.mp v).guards.1

theorem det (l : Run (Ask g) a p i x) (r : Run (Ask g) a p i y) : x=y :=
  P.unique (.inr rfl) _ (earlier P.gap) _ (P.code l) _ l.low _ r.low l r

theorem lit (m : before i p) : Run (Ask g) a p (Node 0 i) x ↔ i=x :=
  P.eval.trans (proves_lit_iff P.top P.base P.gap m)

theorem arg : Run (Ask g) a p (parameter D) p :=
  P.eval.mpr (parameter_value P.top P.base P.gap)

theorem combine : Run (Ask g) a p (tuple i j) x ↔
    ∃ y z, Run (Ask g) a p i y ∧ Run (Ask g) a p j z ∧ x=pair y z := by
  rw [P.eval,tuple,proves_pair P.top P.base P.gap]
  simp only [P.eval]

theorem call : Run (Ask g) a p (atom n i) x ↔
    before x a ∧ ∃ v, Run (Ask g) a p i v ∧ E.op (Ask g) a (Node n v) x := by
  rw [atom,P.eval,proves_op P.top P.base P.gap]
  simp only [←P.eval,P.combine,P.lit (P.base.lt (tag_mem _ _))]
  constructor
  · rintro ⟨l,_,⟨_,z,rfl,h,rfl⟩,r⟩
    exact ⟨l,_,h,r⟩
  rintro ⟨l,v,h,k⟩
  exact ⟨l,_,⟨_,_,rfl,h,rfl⟩,k⟩

theorem call_at (e : Run (Ask g) a p i x) : Run (Ask g) a p (atom n i) y ↔
    before y a ∧ E.op (Ask g) a (Node n x) y := by
  rw [P.call]
  refine and_congr_right fun _ => ⟨?_,fun h => ⟨_,e,h⟩⟩
  rintro ⟨z,m,v⟩
  exact (P.det m e) ▸ v

theorem earlier_run (l : Run (Ask g) a p i x) (k : mem a b) (Q : Point E g p b) :
    Run (Ask g) b p i x :=
  (Q.rule (.inr rfl)).mpr (((P.rule (.inr rfl)).mp l).up Q.top (.inl k)
    fun _ _ _ _ _ => Iff.rfl)

theorem hull_arg : InHull (Ask g) p a p := P.arg.hull (P.code P.arg)

theorem hull_lit (h : before x p) : InHull (Ask g) p a x := by
  have t := (P.lit h).mpr rfl
  exact t.hull (P.code t)

theorem hull_pair (h : InHull (Ask g) p a x) (m : InHull (Ask g) p a y) :
    InHull (Ask g) p a (pair x y) := by
  obtain ⟨_,_,s⟩ := h
  obtain ⟨_,_,t⟩ := m
  have j := P.combine.mpr ⟨_,_,s,t,rfl⟩
  exact j.hull (P.code j)

theorem hull_call (h : InHull (Ask g) p a x) (v : before y a)
    (m : E.op (Ask g) a (Node n x) y) : InHull (Ask g) p a y := by
  obtain ⟨_,_,s⟩ := h
  have j := (P.call_at s).mpr ⟨v,m⟩
  exact j.hull (P.code j)

theorem hull_up (h : InHull (Ask g) p a x) (k : mem a b) (Q : Point E g p b) :
    InHull (Ask g) p b x := by
  obtain ⟨_,j,s⟩ := h
  exact ⟨_,j,P.earlier_run s k Q⟩

theorem supply (h : InHull (Ask g) p a q) (m : Offer E.request (Ask g) a q x) :
    ∃ y, InHull (Ask g) p a y ∧ Offer E.request (Ask g) a q y := by
  obtain ⟨y,f⟩ := pick_exists E.allowed P.numbers P.table P.here (Scope.lower P.here h.low) P.top m
  exact ⟨_,P.hull_call h (f.1.low P.top) (E.op3.mpr f),f.1⟩

end Point
end GapStudy.ThreeSort.Local.Obj.BLBMS
