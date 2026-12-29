import Bound.Op
/-! Terms are evaluated by certificates. An entire certificate
fits below the endpoint. No total enumeration of evaluations is
presumed to exist at this height. -/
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

def MergeVal (g s x : Obj D) :=
  ∃ i, before i s ∧ ∃ j, before j s ∧ s=pair i j ∧
    ∃ v, before v g ∧ At g i v ∧ ∃ w, before w g ∧ At g j w ∧ x=pair v w

def AppVal (U : Obj D → Obj D → Prop) (g i x : Obj D) :=
  ∃ v, before v g ∧ At g i v ∧ U v x

def Derive (U : Obj D → Obj D → Prop) (p g i x : Obj D) :=
  (i=Node 0 x ∧ before x p) ∨
  (i=Node 1 (tag D 0) ∧ x=p) ∨
    WithArg (MergeVal g) 2 i x ∨ WithArg (AppVal U g) 3 i x

def Checked (U : Obj D → Obj D → Prop) (p g : Obj D) :=
  ∀ i, before i g → ∀ x, before x g → At g i x → before i p ∧ Derive U p g i x

def Proves (U : Obj D → Obj D → Prop) (p b i x : Obj D) :=
  ∃ g, before g b ∧ At g i x ∧ Checked U p g

theorem derive_pair : Derive U p g (Node 2 (pair i j)) x ↔
    ∃ v w, At g i v ∧ At g j w ∧ x=pair v w := by
  simp only [Derive,node_eq,withArg_iff]
  simp only [show ¬(2:ℕ)=0 by decide, show ¬(2:ℕ)=1 by decide,show ¬(2:ℕ)=3 by decide,
    false_and,true_and,false_or,or_false]
  unfold MergeVal
  constructor
  · rintro ⟨_,_,_,_,e,a,_,u,b,_,v,rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    exact ⟨_,_,u,v,rfl⟩
  rintro ⟨v,w,h,k,rfl⟩
  exact ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,_,h.bounds.2,h,_,k.bounds.2,k,rfl⟩

theorem derive_apply : Derive U p g (Node 3 i) x ↔ ∃ v, At g i v ∧ U v x := by
  simp [Derive,node_eq,withArg_iff,AppVal]
  exact exists_congr fun _ => and_iff_right_of_imp fun h => h.1.bounds.2

theorem Checked.read (v : Checked U p g) (m : At g i x) : before i p ∧ Derive U p g i x :=
  v i m.bounds.1 x m.bounds.2 m

theorem Derive.larger (u : Derive U p g i x) (s : Sub g h)
    (v : ∀ z y, U z y → V z y) : Derive V p h i x := by
  rcases u with k|k|⟨z,l,rfl,⟨a,_,b,_,rfl,m,_,e,n,_,d,rfl⟩⟩|⟨z,l,rfl,w,_,q,r⟩
  · exact .inl k
  · exact .inr (.inl k)
  · exact derive_pair.mpr ⟨_,_,s _ e,s _ d,rfl⟩
  exact derive_apply.mpr ⟨_,s _ q,v _ _ r⟩

theorem Derive.agree (d : Singular U) (s : PriorAgreement i g h)
    (v : Derive U p g i x) (u : Derive U p h i y) : x=y := by
  rcases v with ⟨rfl,_⟩|⟨rfl,rfl⟩|⟨z,l,rfl,⟨a,_,b,_,rfl,m,_,e,n,_,b',rfl⟩⟩|⟨z,l,rfl,w,_,q,r⟩
  · simp [Derive,node_eq,withArg_iff] at u
    exact u.1
  · simp [Derive,node_eq,withArg_iff] at u
    exact u.symm
  · obtain ⟨v,w,A,B,rfl⟩ := derive_pair.mp u
    exact congrArg₂ pair (s _ (Obj.trans (before_pair _ _).1 l) _ _ e A)
      (s _ (Obj.trans (before_pair _ _).2 l) _ _ b' B)
  obtain ⟨v,m,f⟩ := derive_apply.mp u
  obtain rfl := s _ l _ _ q m
  exact d r f

theorem Checked.unique (t : W.has p) (s : W.has g) (w : W.has h) (d : Singular U)
    (v : Checked U p g) (u : Checked U p h) (m : At g i x) (n : At h i y) : x=y := by
  obtain ⟨a,l,c⟩ := Scope.part_set (c:=true) t
  refine (well_before l).simple l (Obj.agree_test s w) ?_
    i ((c _).mpr (v.read m).1) x m.bounds.2 y n.bounds.2 m n
  intro j _ ih x _ y _ b q
  refine Derive.agree d ?_ (v.read b).2 (u.read q).2
  intro z h r t a e
  exact ih _ ((c _).mpr (v.read a).1) h _ a.bounds.2 _ e.bounds.2 a e

theorem Proves.up (m : Proves U p b i x) (l : before b c ∨ b=c)
    (t : ∀ a z, U a z → V a z) : Proves V p c i x := by
  obtain ⟨g,h,v,k⟩ := m
  refine ⟨_,l.elim (Obj.trans h) (fun e => e ▸ h),v,?_⟩
  intro i a x u q
  have z := k i a x u q
  exact ⟨z.1,z.2.larger (Sub.refl _) t⟩

theorem Proves.unique (t : W.has p) (w : W.has b) (d : Singular U)
    (v : Proves U p b i x) (u : Proves U p b i y) : x=y := by
  obtain ⟨_,l,m,g⟩ := v
  obtain ⟨_,k,n,h⟩ := u
  exact g.unique t (Scope.lower w l) (Scope.lower w k) d h m n

theorem Proves.guards (v : Proves U p b i x) : before i p ∧ before x b := by
  obtain ⟨_,l,m,g⟩ := v
  exact ⟨(g.read m).1,Obj.trans m.bounds.2 l⟩

theorem Checked.convert (v : Checked U p g) (m : At g i x) (s : before g b) :
    Proves U p b i x := ⟨_,s,m,v⟩

end GapStudy.ThreeSort.Local.Obj.BLBMS
