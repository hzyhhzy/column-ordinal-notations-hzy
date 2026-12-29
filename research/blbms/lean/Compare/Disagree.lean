import Compare.Overhang
/-! The first differing entry or extra column. No admissibility condition is imposed on the empty column used to mark the cut. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}

theorem PLt.parts (h : PLt (Q::X) (V::Y)) :
    QLt Q V ∨ (Q=V ∧ PLt X Y) := by
  rw [PLt,Tree.cmpCols] at h
  cases e : Tree.cmpCol compare Q V with
  | lt => exact .inl e
  | eq => rw [e] at h;exact .inr ⟨Tree.eq_of_cmpCol_eq _ e,h⟩
  | gt => rw [e] at h;contradiction

theorem QLt.parts (h : QLt ((p,H)::Q) ((q,J)::V)) :
    p<q ∨ p=q ∧ (H<J ∨ (H=J ∧ QLt Q V)) := by
  rw [QLt,Tree.cmpCol] at h
  cases e : compare p q with
  | lt => exact .inl (Nat.compare_eq_lt.1 e)
  | gt => rw [e] at h;contradiction
  | eq =>
    refine .inr ⟨Nat.compare_eq_eq.1 e,?_⟩
    rw [e] at h
    cases a : Tree.cmp compare H J with
    | lt => exact .inl a
    | eq => rw [a] at h;exact .inr ⟨Tree.eq_of_cmp_eq _ a,h⟩
    | gt => rw [a] at h;contradiction

mutual
theorem seek_cols {Z : Branch} {R X Y : List Column} {D : Stack} {o : Option Nat} {d t : Nat}
    (b : IsStd B) (s : Site B Z R X D o)
    (v : LegalCols D ((Z.pt R).num 0) o Y) (u : PickCols a d t Y)
    (f : ∀ L, PickCols a d t L → Picks a (Z.out (R++L)))
    (endcase : Picks a (Z.out (R++X++[[]])) → Alternatives a B)
    (l : PLt X Y) : Alternatives a B := by
  match Y with
  | [] => cases X <;> contradiction
  | V::Y =>
    obtain ⟨c,h,w,rest⟩ := u.first
    match X with
    | [] =>
      apply endcase
      rw [List.append_nil]
      exact f [[]] (.cons c h .nil .nil)
    | Q::X =>
      rcases l.parts with r|⟨rfl,r⟩
      · exact seek_heads (U:=[]) b s v.first.1 v.first.2.1 w
          (fun L g => f [L] (.cons c h g .nil)) r
      refine seek_cols b s.next ?_ rest ?_ ?_ r
      · rw [Branch.pt_next,after_num]
        exact v.first.2.2
      · intro L g
        simpa using f (Q::L) (.cons c h w g)
      intro g
      apply endcase
      simpa using g
termination_by sizeOf Y
decreasing_by all_goals (simp <;> omega)

theorem seek_heads {Z : Branch} {R X : List Column} {D : Stack} {o : Option Nat}
    {t j : Nat} {U Q V : Column}
    (b : IsStd B) (s : Site B Z R ((U++Q)::X) D o) (v : Begins o (U++V))
    (g : LegalHeads D ((Z.pt R).num 0) U V) (u : PickHeads a t j V)
    (f : ∀ L, PickHeads a t j L → Picks a (Z.out (R++[U++L])))
    (l : QLt Q V) : Alternatives a B := by
  match V with
  | [] => cases Q with
    | nil => contradiction
    | cons z Q => cases z;contradiction
  | (q,.node Y)::V =>
    obtain ⟨i,m,k,e,h,rest⟩ := u.first
    obtain ⟨test,w,tail⟩ := g.first
    have stop := f [(q,Tree.empty)] (.cons m k e .nil .nil)
    match Q with
    | [] => exact s.up b (p:=q) trivial v test stop
    | (p,.node I)::Q =>
      rcases l.parts with r|⟨rfl,r|⟨z,r⟩⟩
      · exact s.up b (p:=q) r v test stop
      · refine seek_cols (d:=(cell a i).depth+1) (t:=i+1) b s.child ?_ h ?_ ?_ (plt_of_lt r)
        · rw [Branch.pt_child,inside_num];exact w
        · intro L g'
          exact f [(p,.node L)] (.cons m k e g' .nil)
        exact s.overhang (std_inL b)
      have eq := Tree.node.inj z
      subst Y
      refine seek_heads (o:=o) (X:=X) (U:=U++[(p,.node I)]) b ?_ ?_ tail rest ?_ r
      · simpa using s
      · simpa using v
      intro L g'
      simpa using f ((p,.node I)::L) (.cons m k e h g')
termination_by sizeOf V
decreasing_by all_goals (simp [Tree.cols] <;> omega)
end

theorem alternatives (b : IsStd B) (v : Legal E) (u : Picks a E) (l : B<E) :
    Alternatives a B := by
  cases B with
  | node X =>
    cases E with
    | node Y =>
      exact seek_cols (Y:=Y) b (begin_site (std_inL b)) v u
        (fun _ h => h) (fun h => .inr (.inr h)) (plt_of_lt l)

#print axioms alternatives

end ScanRead
end BLBMS
