import Bound.Channels
/-! Stabilization only for the terms over the given column. We collect
one stage of successful evaluation per term. The collecting set need
not know which terms fail at every stage. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

def Found (L : Recipe W) (G p i w : Obj D) :=
  ∃ b, before b w ∧ ∃ g, before g w ∧ Admits b ∧ mem p b ∧
    L.Records G b g ∧ ∃ x, before x b ∧ Run (Ask g) b p i x

theorem found_test (L : Recipe W) (d : Numerical W) (l : Refers W τ u)
    (q : Refers W τ v) (r : Refers W τ w) (a : Refers W τ u₁) :
    Testable W τ (fun x => Found L (u x) (v x) (w x) (u₁ x)) := by
  unfold Found
  repeat' first | apply run_test d | apply L.records_test d | apply Refers.admits d | bounded_step

theorem find_cover (L : Recipe W) (d : Prepared W 1 K) (s : W.has G) :
    ∃ S, W.has (ordinal S) ∧ Admits (ordinal S) ∧ mem (ordinal K) (ordinal S) ∧
      ∀ i, before i (ordinal K) → (∃ w, W.has w ∧ Found L G (ordinal K) i w) →
        ∃ w, before w (ordinal S) ∧ Found L G (ordinal K) i w := by
  have N := d.toWorking.numbers
  have P : LocalRelation W (Found L G (ordinal K)) :=
    fun {_ _ _ _} m l => plain4 (F:=Found L) (fun a b c e => found_test L N a b c e)
      (Mark.const s) (Mark.const d.first.1) m l
  obtain ⟨v,R,_,U⟩ := (Require.bounded (r:=0) K d.toWorking.schemas P).realize d N.omega
  obtain ⟨S,H,T,Y⟩ := high_cover (r:=0) d R.has
  refine ⟨S,H,(show FixedPos W K (ordinal S) from .inr T).allowed d.toWorking,T.2.1,?_⟩
  intro i m e
  have l := (mem_level _ _).mpr ((before_ordinal _ _).mp m)
  obtain ⟨w,u,F⟩ := U i (R.small _ l) e
  exact ⟨w,(before_ordinal _ _).mpr (Y.down u),F⟩

theorem stable_exists (L : Recipe W) (d : Prepared W 1 K) (s : W.has G)
    (det : Systematic L G) (mono : PersistentRun L G) :
    ∃ b c g, W.has b ∧ W.has g ∧ Admits b ∧ L.Records G b g ∧
      Stable (Ask g) (ordinal K) c b := by
  obtain ⟨S,H,C,P,U⟩ := find_cover L d s
  obtain ⟨A,m,V,J⟩ := higher (r:=0) d H (ordinal_ord _)
  have B := (show FixedPos W K (ordinal A) from .inr V).allowed d.toWorking
  have R : Admits (ordinal K) := ⟨(limit_iff K).mpr d.toWorking.is_limit,d.toWorking.omega_lt⟩
  have n := d.toWorking.numbers
  obtain ⟨g,l,q⟩ := L.register n d.toWorking.schemas s m B.ord
  refine ⟨_,_,_,m,l,B,q,C,P,J,?_⟩
  intro i h x _
  refine ⟨mono l m B.ord q C B R P h J (.inr rfl),?_⟩
  intro E
  have Z := before_pair (ordinal A) g
  obtain ⟨w,wS,a,aw,k,kw,F,Y,e,y,_,r⟩ :=
    U i h ⟨_,Scope.pair m l,_,Z.1,_,Z.2,B,V.2.1,q,x,E.low,E⟩
  have I := (ord_before F.ord C.ord).mp (Obj.trans aw wS)
  have D := B.ord.1 _ J _ I
  have M := Scope.lower H (Obj.trans kw wS)
  have f := (q.run e n l M m B.ord F.ord (.inl D) (.inr rfl)).mpr r
  have r' := mono l m B.ord q F C R Y h I (.inl J) f
  have t := mono l m B.ord q C B R P h J (.inr rfl) r'
  exact (det l m B.ord q B R V.2.1 h (.inr rfl) t E) ▸ r'

#print axioms stable_exists
end GapStudy.ThreeSort.Local.Obj.BLBMS
