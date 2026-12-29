import BLBMS.Partners
namespace BLBMS
set_option autoImplicit false

def ClearPath (a : Graph) (r : Nat) := ∀ ⦃x⦄, Within a x r → ¬ marked a x

variable {a b : Graph} {r l t d e x y z h k n : Nat} {f : Nat → Nat}

theorem Opening.safe (p : Opening a r l) (s : Form a) (w : ClearPath a r) : Safe a l := by
  intro x h m
  have R := p.beginLt
  rcases Nat.lt_trichotomy x r with v|rfl|v
  · exact Nat.le_trans (Nat.le_of_not_lt fun u => w ⟨v,u⟩ m) (Nat.le_of_lt R)
  · exact (p.col.clear s m).elim
  rcases Nat.eq_or_lt_of_le p.stop with e|e
  · exact Nat.le_trans (past_le _ _) (Nat.le_of_eq e.symm)
  exact past_min h e (Nat.le_trans (p.first e)
    (past_gap v (Nat.lt_of_lt_of_le h p.inside)))

theorem Same.clearPath (p : Same a b n) (l : t < n) (q : ClearPath a t) : ClearPath b t :=
  fun _ v m => q ((p.key.within l).mpr v) ((p.mark (Nat.lt_trans v.1 l)).mpr m)

theorem ClearPath.safe (p : ClearPath a t) : Safe a t :=
  fun _ l m => Nat.le_of_not_lt fun v => p ⟨l,v⟩ m

theorem Exposed.path (p : Exposed a) (l : a.length = t+1) : ClearPath a t := by
  intro x q m
  have := p (Nat.lt_trans q.1 q.bound) m
  have := q.2; omega

theorem Paste.suffixTwin (p : Paste a b r l t d e f)
    (M : Mirrors b (l+d)) (F : ∀ y ∈ heads a r, y < l → past b y ≤ l)
    (s : ∀ x, l ≤ x → IsHead a x → marked a x → Twin a (dest a x) x)
    (L : l+d ≤ y) (K : IsHead b y) (v : marked b y)
    (J : ∀ x, l ≤ x → IsHead a x → x+d = y → Carried a b r t d x f) :
    Twin b (dest b y) y := by
  obtain ⟨x,u,g,rfl⟩ := p.late L K.bound
  have E : IsHead a x := ⟨g,(p.kind u g).symm.trans K.kind⟩
  have Q := J x u E rfl
  have m : marked a x := Q.star.symm.trans v
  have T := p.carriedTwin M F E u m (s x u E m)
  rw [p.lateEq u,← Q.fixed] at T
  exact T

theorem Paste.sound (p : Paste a b r l t d e f)
    (S : Sound a) (T : Sound (b.take (l+d))) (v : ClearPath b t)
    (F : ∀ y ∈ heads a r, y < l → past b y ≤ l)
    (J : ∀ x, l ≤ x → IsHead a x → Carried a b r t d x f) : Sound b := by
  have V := p.target.safe p.form v
  have G := Safe.end_of (b.take (l+d))
  rw [List.length_take,Nat.min_eq_left p.target.stop] at G
  have M := p.cut.mirrors T p.result G
  refine ⟨p.result,?_⟩
  intro x e _ m
  rcases Nat.lt_or_ge x (l+d) with u|u
  · exact M e (V u m) m
  exact p.suffixTwin M F (fun _ _ h => S.twin h) u e m (fun x u q _ => J x u q)

end BLBMS
