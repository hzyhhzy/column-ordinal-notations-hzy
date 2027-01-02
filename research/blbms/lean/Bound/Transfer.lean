import Bound.Arithmetic
import ZThree.Prepared
import ZThree.LowArithmetic

/-! Reducing the ordinal comparison to progression on *numbers* in the
interpreted scope. This uses the representation and collapse APIs of
ZThree.WellOrder, ZThree.SetMap and ZThree.NoPath. In particular the
counterexample real in ambient_induct need not be in that scope. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open _root_.BLBMS.Number
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {R U : Obj D → Obj D → Prop} {G b : Obj D}

def Live (D : Basis M) [OrderedBasis D] (G : Obj D) (i : M.N) :=
  mem (natObj D i) G

/-- The only interface to the actual graph argument. No well-order
assertion is included among the assumptions on the test set. -/
structure Closed (W : Scope D) (G : Obj D) : Prop where
  set : W.has G
  naturals : Sub G (omegaObj D)
  step : ∀ i, Live D G i ↔ ∀ j, M.pred edgeIndex i j → Live D G j

def Uniform : Prop :=
  ∀ {M : Model} (_t : History.TrueArithmetic M) {D : Basis M} [OrderedBasis D]
    {W : Scope D} {K : Space D}, Prepared W 1 K → ∀ {G : Obj D},
    Closed W G → ∀ n i, M.pred initIndex n i → Live D G i

def Meets (U : Obj D → Obj D → Prop) (b x : Obj D) :=
  ∃ q, Here q ∧ mem q b ∧ U q x

theorem meets_test (d : Numerical W) (u : LocalRelation W U) (h : W.has b) :
    Predicate W (Meets U b) := by
  intro X τ x m
  refine exMember (Mark.const d.omega) ?_
  intro Y υ π k q t
  exact (t.mem (Mark.const h)).and (u.link t (k.mark m))

theorem useful_set (d : Numerical W) (u : LocalRelation W U) (h : W.has b) :
    ∃ G, W.has G ∧ Sub G (omegaObj D) ∧ ∀ i, Live D G i ↔ ¬Meets U b (natObj D i) := by
  obtain ⟨G,g,p⟩ := ((meets_test d u h (Mark.id W)).neg).sep d.omega
  exact ⟨_,g,fun _ m => ((p _).mp m).1,
    fun i => (p _).trans (and_iff_right (nat_mem _ _))⟩

theorem minimum (d : Numerical W) (u : LocalRelation W U) (h : W.has b)
    (x : M.N) (m : Meets U b (natObj D x)) :
    ∃ q : M.N, mem (natObj D q) b ∧ U (natObj D q) (natObj D x) ∧
      ∀ j, M.pred lessIndex j q → U (natObj D j) (natObj D x) → ¬mem (natObj D j) b := by
  have z := Scope.down d.omega (nat_mem D x)
  obtain ⟨c,k,e⟩ := (((Mark.id W).mem (Mark.const h)).and
    (u.link (Mark.id W) (Mark.const z))).sep d.omega
  obtain ⟨p,t,s,l⟩ := m
  obtain ⟨v,w,r⟩ := regular c ⟨p,(e _).mpr ⟨t,s,l⟩⟩
  obtain ⟨a,o,f⟩ := (e _).mp w
  obtain ⟨q,rfl⟩ := (numbers _).mp a
  exact ⟨q,o,f,fun j p n g =>
    r _ ((nat_lt _ _ _).mpr p) ((e _).mpr ⟨nat_mem _ j,g,n⟩)⟩

theorem progress (t : History.TrueArithmetic M) (d : Numerical W)
    (u : LocalRelation W U) (read : ∀ i j, U (natObj D i) (natObj D j) ↔
      M.pred underIndex i j) (h : W.has b)
    (bad : ∀ q, mem (natObj D q) b → ∃ j, M.pred (indexOf index) j q ∧ mem (natObj D j) b)
    (g : W.has G) (s : Sub G (omegaObj D))
    (e : ∀ i, Live D G i ↔ ¬Meets U b (natObj D i)) : Closed W G := by
  let A := Arith.model D.B.ar.raw t
  refine ⟨g,s,fun i => ⟨?_,?_⟩⟩
  · intro l j a
    apply (e j).mpr
    rintro ⟨z,p,q,r⟩
    obtain ⟨k,rfl⟩ := (numbers _).mp p
    exact (e i).mp l ⟨_,p,q,(read _ _).mpr (follow A k i j a ((read _ _).mp r))⟩
  intro l
  apply (e i).mpr
  intro m
  obtain ⟨q,v,p,w⟩ := minimum d u h i m
  have no {k : M.N} (a : mem (natObj D k) b) (f : supported A i k) : False := by
    obtain ⟨y,d,j⟩ := f
    exact (e _).mp (l _ d) ⟨_,nat_mem D k,a,(read _ _).mpr j⟩
  obtain ⟨j,r,y⟩ := bad q v
  rcases (fork A q i ((read _ _).mp p)).resolve_left (no v) j r with m|⟨a,k⟩
  · exact no y m
  exact w _ a ((read _ _).mpr k) y

theorem internal_well (p : Uniform) (t : History.TrueArithmetic M)
    (d : Prepared W 1 K)
    (read : ∀ i j, R (natObj D i) (natObj D j) ↔ M.pred (indexOf index) i j) :
    Well W (omegaObj D) R := by
  rintro b h ⟨z,v,o⟩
  by_contra! no
  have n := d.toWorking.numbers
  have bad (q) (m : mem (natObj D q) b) :
      ∃ j, M.pred (indexOf index) j q ∧ mem (natObj D j) b := by
    obtain ⟨y,k,l,w⟩ := no _ (nat_mem _ _) m
    obtain ⟨j,rfl⟩ := (numbers _).mp k
    exact ⟨j,(read _ _).mp l,w⟩
  obtain ⟨U,u,e⟩ := program_index n underIndex
  obtain ⟨G,g,s,f⟩ := useful_set n u h
  have k := progress t n u e h bad g s f
  obtain ⟨q,rfl⟩ := (numbers _).mp v
  obtain ⟨a,i,m,j⟩ := roots (Arith.model D.B.ar.raw t) q
  exact (f _).mp (p t d k a i m) ⟨_,v,o,(e _ _).mpr j⟩

/-- Read the range of an internal ranking over the complement of any
ambient real. Parameterized versions of the support lemmas allow this
even if the ambient real is not in the scope. -/
theorem bad_ranks (u : M.R) (g : Obj D) :
    Unary false 0 (fun y => ∃ i, ¬M.lower i u ∧ At g (natObj D i) y) := by
  have d : Binary false 0 (At g) :=
    ((constant g).entry (Mark.left _) (Mark.right _)).small.cost
  obtain ⟨A,k⟩ := d
  obtain ⟨U,h,t⟩ := Space.common A (counts D)
  refine ⟨U,?_⟩
  intro X Γ S ι s v a
  have y : Address Γ S ι := a id rfl
  refine zero.mpr (exN ?_)
  intro Y Δ π m i e
  have w := NatRead ((Forward.fixed t).trans (v.comp m)) (num e)
  exact ((num e).mem (Real.const u)).neg.and
    (zero.mp (k (s.comp m) ((Forward.fixed h).trans (v.comp m)) (seen_two w (y.comp m))))

theorem ambient_induct (p : Uniform) (t : History.TrueArithmetic M) (d : Prepared W 1 K) :
    Induct (Arithmetic.Reals M) (M.pred (indexOf index)) := by
  obtain ⟨R,u,e⟩ := program_index d.toWorking.numbers (indexOf index)
  have w := internal_well p t d e
  obtain ⟨f,⟨g,_,m⟩,c⟩ := collapse (r:=0) d.toWorking.schemas d.toWorking.numbers.omega u w
  rintro _ ⟨Y,rfl⟩ h q
  change M.lower q Y
  by_contra no
  obtain ⟨y,⟨i,v,l⟩,k⟩ := (bad_ranks Y g).first (zero_iff.mpr D.B.low)
    ⟨_,q,no,(m _ _).mpr ⟨nat_mem _ q,rfl⟩⟩
  obtain rfl := ((m _ _).mp l).2
  apply v
  apply h i
  intro j a
  by_contra b
  exact k _ (earlier (c.image (nat_mem _ j) (nat_mem _ i) ((e _ _).mpr a)))
    ⟨j,b,(m _ _).mpr ⟨nat_mem _ j,rfl⟩⟩

theorem Uniform.semantic (p : Uniform) : Semantic := by
  intro M m a t
  obtain ⟨A⟩ := Inner.lift_old m a
  obtain ⟨D,l,_,W,K,w⟩ := prepared_arithmetic (r:=0) A a
  exact ambient_induct p t w

#print axioms Uniform.semantic

/-- A successful internal progression argument implies both strict
ordinal comparisons for the actual standard reachable order. -/
theorem Uniform.strict (p : Uniform) :
    _root_.BLBMS.limitOf (_root_.BLBMS.wellOrderOf p.semantic.termination) < pi21Primitive ∧
    _root_.BLBMS.limitOf (_root_.BLBMS.wellOrderOf p.semantic.termination) < pi21 := p.semantic.strict

#print axioms Uniform.strict
end GapStudy.ThreeSort.Local.Obj.BLBMS
