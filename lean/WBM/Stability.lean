import Reflection
namespace Columns
open Labels

abbrev Key := Label × Nat
def Old (x y : Key) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2
theorem oldWF : WellFounded Old := by
  constructor
  rintro ⟨b,k⟩
  induction b using O.wf.induction generalizing k with
  | h b ih =>
    induction k using Nat.strongRecOn with
    | ind k jh =>
      constructor
      rintro ⟨a,r⟩ (e | ⟨eq,lt⟩)
      · exact ih a e r
      · change a=b at eq
        subst a
        exact jh r lt

def available (z : Key) (prev : ∀ y, Old y z → Label → Prop) : Rows :=
  open Classical in fun r a b => if h : Old (b,r) z then prev (b,r) h a else False

def task (z : Key) (prev : ∀ y, Old y z → Label → Prop) : Label → Prop :=
  fun a => Reflect (available z prev) z.2 a z.1

def stage : Key → Label → Prop := oldWF.fix (C:=fun _ => Label → Prop) task
def R : Rows := fun k a b => stage (b,k) a

theorem keeps_change {L M : Rows} {n x y b a k}
    (f : Keeps L n x y b a k) (ab : a<b) (h : Inside n x b) (g : Inside n y a)
    (eq : ∀ l u v, Old (v,l) (b,k) → (L l u v ↔ M l u v)) :
    Keeps M n x y b a k := by
  constructor
  · exact f.lt
  · intro r i j hi hj edge
    apply (eq _ _ _ (.inl (O.trans (g j hj) ab))).mp
    exact f.row _ _ _ hi hj ((eq _ _ _ (.inl (h _ hj))).mpr edge)
  · intro r i hi rk edge
    apply (eq _ _ _ (.inl ab)).mp
    exact f.tip r i hi rk ((eq r (x i) b (.inr ⟨rfl,rk⟩)).mpr edge)

theorem change_reflect {L M : Rows} {k a b}
    (eq : ∀ l u v, Old (v,l) (b,k) → (L l u v ↔ M l u v)) :
    Reflect L k a b → Reflect M k a b := by
  rintro ⟨ab,H⟩
  refine ⟨ab,?_⟩
  intro n x h
  obtain ⟨y,g,f,p⟩ := H n x h
  exact ⟨y,g,f,keeps_change p ab h g eq⟩

theorem relation {k : Nat} {a b : Label} : R k a b ↔ Reflect R k a b := by
  have eq : ∀ l u v, Old (v,l) (b,k) →
      (available (b,k) (fun y _ => stage y) l u v ↔ R l u v) := by
    intro l u v e
    rw [available,dif_pos e]; exact Iff.rfl
  have re : R k a b = Reflect (available (b,k) (fun y _ => stage y)) k a b := by
    change stage (b,k) a = _
    unfold stage
    rw [WellFounded.fix_eq (F:=task)]
    rfl
  rw [re]
  exact ⟨change_reflect eq,change_reflect (fun l u v e => (eq l u v e).symm)⟩

theorem order {k a b} (h : R k a b) : a < b := (relation.mp h).1

theorem consecutive {k a b c} (ab : R k a b) (bc : R k b c) : R k a c := by
  apply relation.mpr
  refine ⟨O.trans (order ab) (order bc),?_⟩
  intro n x h
  obtain ⟨y,hy,s,t⟩ := (relation.mp bc).2 n x h
  obtain ⟨z,hz,u,v⟩ := (relation.mp ab).2 n y hy
  refine ⟨z,hz,?_,?_,?_,?_⟩
  · intro i hi ia
    have e := s i hi (O.trans ia (order ab))
    exact (u i hi (e.symm ▸ ia)).trans e
  · intro i j hi hj f
    exact v.lt _ _ hi hj (t.lt _ _ hi hj f)
  · intro r i j hi hj f
    exact v.row _ _ _ hi hj (t.row _ _ _ hi hj f)
  · intro r i hi lo f
    exact v.tip _ _ hi lo (t.tip _ _ hi lo f)

theorem Gap.agree {a b} (H : Gap R a b) (k : Nat) :
    ∀ c, c<a → (R k c a ↔ R k c b) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c ca
    rw [relation,relation]
    constructor
    · rintro ⟨_,f⟩
      refine ⟨O.trans ca H.lt,?_⟩
      intro n x h
      obtain ⟨y,hy,fix,copy⟩ := H.copy h k
      obtain ⟨z,hz,keep,p⟩ := f n y hy
      refine ⟨z,hz,?_,?_,?_,?_⟩
      · intro i hi lt
        have eq := fix i hi (O.trans lt ca)
        exact (keep i hi (eq.symm ▸ lt)).trans eq
      · intro i j hi hj o
        exact p.lt _ _ hi hj (copy.lt _ _ hi hj o)
      · intro r i j hi hj o
        exact p.row _ _ _ hi hj (copy.row _ _ _ hi hj o)
      · intro r i hi lo o
        exact p.tip _ _ hi lo ((ih r lo _ (hy i hi)).mpr (copy.tip _ _ hi lo o))
    · rintro ⟨_,f⟩
      refine ⟨ca,?_⟩
      intro n x h
      obtain ⟨y,hy,fix,p⟩ := f n x (fun i hi => O.trans (h i hi) H.lt)
      refine ⟨y,hy,fix,p.lt,p.row,?_⟩
      intro r i hi lo o
      exact p.tip _ _ hi lo ((ih r lo _ (h i hi)).mp o)

theorem Gap.all_rows {a b} (H : Gap R a b) (k : Nat) : R k a b := by
  apply relation.mpr
  refine ⟨H.lt,?_⟩
  intro n x h
  obtain ⟨y,hy,fix,p⟩ := H.copy h k
  refine ⟨y,hy,fix,p.lt,p.row,?_⟩
  intro r i hi lo o
  exact (H.agree r _ (hy i hi)).mpr (p.tip _ _ hi lo o)

theorem pair : ∃ a b, ∀ k, R k a b := by
  obtain ⟨a,b,h⟩ := gap R
  exact ⟨a,b,h.all_rows⟩
end Columns
