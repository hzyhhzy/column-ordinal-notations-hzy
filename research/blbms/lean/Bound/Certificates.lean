import Bound.Derive
/-! Combining certificates below limit stages. -/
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

theorem pack_adj (o : Admits a) (s : before x a) (t : before y a) :
    before (adj x y) a := by
  obtain ⟨A,rfl⟩ := all_ordinals o.ord
  exact (before_ordinal _ _).mpr (in_adj ((limit_iff _).mp o.1)
    ((before_ordinal _ _).mp s) ((before_ordinal _ _).mp t))

theorem pack_join (o : Admits a) (s : before x a) (t : before y a) :
    before (union (dbl x y)) a := by
  obtain ⟨A,rfl⟩ := all_ordinals o.ord
  have v := (limit_iff _).mp o.1
  exact (before_ordinal _ _).mpr (in_union v (in_double v
    ((before_ordinal _ _).mp s) ((before_ordinal _ _).mp t)))

theorem Checked.zero (p : Obj D) : Checked U p (tag D 0) :=
  fun _ _ _ _ e => (nat_zero _ e).elim

theorem Checked.adjoin (w : Checked U p g) (e : before i p) (q : Derive U p g i x) :
    Checked U p (adj g (pair i x)) := by
  have u : Sub g (adj g (pair i x)) := fun _ k => (mem_adj _ _ _).mpr (.inl k)
  intro j _ y _ m
  rcases entry_adj.mp m with h|⟨rfl,rfl⟩
  · exact ⟨(w.read h).1,(w.read h).2.larger u fun _ _ => id⟩
  exact ⟨e,q.larger u fun _ _ => id⟩

theorem Checked.both (w : Checked U p g) (m : Checked U p h) :
    Checked U p (union (dbl g h)) := by
  intro i _ x _ q
  rcases subset_union.mp q with s|s
  · exact ⟨(w.read s).1,(w.read s).2.larger (fun _ a => subset_union.mpr (.inl a)) fun _ _ => id⟩
  exact ⟨(m.read s).1,(m.read s).2.larger (fun _ a => subset_union.mpr (.inr a)) fun _ _ => id⟩

theorem Checked.append (w : Checked U p g) (o : Admits b) (l : before p b)
    (s : before g b) (e : before i p) (m : before x b) (q : Derive U p g i x) :
    Proves U p b i x :=
  ⟨_,pack_adj o s (o.pack (Obj.trans e l) m),entry_adj.mpr (.inr ⟨rfl,rfl⟩),w.adjoin e q⟩

theorem literal (o : Admits b) (a : Admits p) (l : mem p b) (m : before x p) :
    Proves U p b (Node 0 x) x :=
  (Checked.zero p).append o (earlier l) (o.lt (tag_mem _ _)) (node_below a _ m)
    (Obj.trans m (earlier l)) (.inl ⟨rfl,m⟩)

noncomputable def parameter (D : Basis M) [OrderedBasis D] := Node 1 (tag D 0)

theorem parameter_value (o : Admits b) (a : Admits p) (l : mem p b) :
    Proves U p b (parameter D) p :=
  (Checked.zero p).append o (earlier l) (o.lt (tag_mem _ _))
    (node_below a _ (a.lt (tag_mem _ _))) (earlier l) (.inr (.inl ⟨rfl,rfl⟩))

theorem proves_pair (o : Admits b) (a : Admits p) (l : mem p b) :
    Proves U p b (Node 2 (pair i j)) z ↔
      ∃ x y, Proves U p b i x ∧ Proves U p b j y ∧ z=pair x y := by
  constructor
  · rintro ⟨g,t,m,h⟩
    obtain ⟨x,y,v,w,rfl⟩ := derive_pair.mp (h.read m).2
    exact ⟨_,_,h.convert v t,h.convert w t,rfl⟩
  rintro ⟨x,y,⟨g,s,v,w⟩,⟨h,t,m,q⟩,rfl⟩
  have X := Obj.trans v.bounds.2 s
  have Y := Obj.trans m.bounds.2 t
  exact (w.both q).append o (earlier l) (pack_join o s t)
    (node_below a _ (a.pack (w.read v).1 (q.read m).1)) (o.pack X Y)
    (derive_pair.mpr ⟨_,_,subset_union.mpr (.inl v),subset_union.mpr (.inr m),rfl⟩)

theorem proves_op (o : Admits b) (a : Admits p) (l : mem p b) :
    Proves U p b (Node 3 i) z ↔
      before z b ∧ ∃ x, Proves U p b i x ∧ U x z := by
  constructor
  · rintro ⟨g,t,m,h⟩
    obtain ⟨x,v,q⟩ := derive_apply.mp (h.read m).2
    exact ⟨Obj.trans m.bounds.2 t,_,h.convert v t,q⟩
  rintro ⟨u,x,⟨g,s,v,w⟩,h⟩
  exact w.append o (earlier l) s (node_below a _ (w.read v).1) u (derive_apply.mpr ⟨_,v,h⟩)

theorem proves_lit_iff (o : Admits b) (a : Admits p) (l : mem p b) (m : before x p) :
    Proves U p b (Node 0 x) y ↔ x=y := by
  refine ⟨?_,by rintro rfl; exact literal o a l m⟩
  rintro ⟨g,_,v,w⟩
  have q := (w.read v).2
  simp [Derive,node_eq,withArg_iff] at q
  exact q.1

#print axioms proves_op
end GapStudy.ThreeSort.Local.Obj.BLBMS
