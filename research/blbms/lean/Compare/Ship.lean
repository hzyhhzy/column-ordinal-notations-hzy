import Compare.Delivery
import BLBMS.SpecialStep
/-! Physical paste transports every decodable address, via the transferred ray even when an old root head has been replaced by its partner. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


open BTBMS (shiftVal)
variable {l δ : Nat}

def renumber (a b : Graph) (r t : Nat) :=
  shiftVal (height a r) (height b t - height a r)

theorem Paste.sends (P : Paste a b r l t d δ f) (M : Panel a b r l t d δ f)
    (l' : l≤x) (e : IsHead a x) (g : Decodes a x p) :
    Decodes b (f x) (renumber a b r t p) := by
  have s := P.sourceForm
  have X : Port a r l x := .inr (.inr (.inr l'))
  have B := P.movesHead X e
  have z := P.source.owner s.scope l' e
  have c := (e.ownerCol s.scope).bound
  obtain ⟨u,h,j⟩ := g
  have v : u∈visible a (owner a x) := by
    rcases j with a'|⟨k,y,r'⟩
    · exact a' ▸ (root_address s.scope e.bound e.kind).1
    have m := r'.origin s
    rw [e.site_eq] at m
    exact m.resolve_left (by have := e.parent_lt s.scope;omega)
  have a' : height b (f u)=renumber a b r t p := by
    rw [←h]
    exact P.moved_height v z c
  rw [←a']
  rcases j with a'|⟨k,y,r'⟩
  · exact ⟨_,rfl,.inl (by rw [P.lateEq l',(M.edges l' e).2.1,a'])⟩
  apply Decodes.of_star P.form B (P.ray X r')
  rw [P.site_head s.scope X e]
  exact (visible_mem.mp (P.moved_vis v z c)).1

theorem Paste.delivery (P : Paste a b r l t d δ f) (M : Panel a b r l t d δ f) :
    Delivery a b l δ f (renumber a b r t) := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ _ => P.sends M⟩
  · intro x h e;rw [P.lateEq h];exact P.col h e
  · intro x h e;rw [P.lateEq h];exact P.depth h e
  · intro x h e;rw [P.lateEq h,P.lateEq (Nat.le.step h)];omega
  · intro x h e _
    rw [P.lateEq h,P.toMount.past h e.bound,P.lateEq (Nat.le_trans h (Nat.le_of_lt (past_gt e.bound)))]
  · intro t x h e m
    have k := Nat.le_trans h (Nat.le_of_lt (head_mem m).1)
    rw [P.lateEq k,P.lateEq h]
    exact (P.heads h k e.bound (head_within m).bound).mpr m
  intro x y h e
  rw [P.lateEq h,P.lateEq (Nat.le_trans h (Nat.le_of_lt e))]
  omega

theorem Spread.level (P : Spread a b f) (h : x<a.length) : height b (f x)=height a x := by
  induction P generalizing x with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,ih (v.bound h),v.height h]

theorem Spread.decoded (P : Spread a b f) (e : IsHead a x) (v : Decodes a x p) :
    Decodes b (f x) p := by
  have s := P.source.toForm
  obtain ⟨u,h,j⟩ := v
  have l : u<owner a x := by
    rcases j with h|⟨k,_⟩
    · exact h ▸ e.parent_lt s.scope
    exact Nat.lt_trans k (e.parent_lt s.scope)
  have w := Nat.lt_trans l (e.ownerCol s.scope).bound
  rw [←h,←P.level w]
  rcases j with a'|⟨k,y,r'⟩
  · exact ⟨_,rfl,.inl (by rw [P.parent_head e,a'])⟩
  exact Decodes.of_star P.result.toForm (P.head e) (P.ray r')
    (by rw [P.owner_head e];exact P.lt.mpr l)

theorem Spread.delivery (P : Spread a b f) : Delivery a b 0 0 f id := by
  refine ⟨fun _ _ => P.col,fun _ _ => P.depth,?_,?_,?_,fun _ _ _ => P.lt.mpr,
    fun _ _ _ => P.decoded⟩
  · intro i _ c; exact (P.fence_col c).symm
  · intro t _ e c;rw [P.past_eq e.bound,P.fence_col c]
  intro t x _ e m
  exact (P.mem (head_within m).bound e.bound).mpr m

end BLBMS
