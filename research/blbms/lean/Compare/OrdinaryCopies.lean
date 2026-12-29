import Compare.CloseRoute
/-! Assemble the initial unshifted context and all copies of a positive ordinary expansion before completion. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}
open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}
variable {sd : StopData} {rd : RootData}

theorem built_picks (z : Built a b n f) (v : 0<n) (y : Picks a J) : Picks b J := by
  have u := z.trace.delivery.columns y (Nat.zero_le _)
  rw [←map_cols,treeMap_id,z.fixed v] at u
  exact u

theorem route_output (A : Ordinary.Base O) (R : Ribbon O.a O.t 0 sd.depth E.cols)
    (L : (cell O.a 0).depth=0) (h : Installed O n 0 H) :
    Picks (O.pending n) (Hole.fill ⟨E,sd.depth⟩ 0 0 H) := by
  have z := R.cut A.form.toForm A.prefix A.tv
  have d : (cell O.proto 0).depth=0 := (A.prefix.key.depth (Nat.zero_le O.t |>.trans_lt A.tv)).symm.trans L
  simp only [Installed,Nat.zero_mul,Nat.add_zero,Ordinary.target] at h
  have g := z.unshifted A.old_ok.1.1.toForm A.init h
  rw [d] at g
  cases E
  exact g

theorem ordinary_copies (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (y : Picks a E) (g : InL E) (e : stopData E=some sd) (h : rootData E=some rd)
    (b : rd.owner=true → remainder E rd≠[]) :
    Picks ((ordinaryData a).pending n) (Hole.fill ⟨E,sd.depth⟩ 0 0 (ordZ E sd rd n)) ∧
      Ordinary.Base (ordinaryData a) := by
  obtain ⟨X⟩ := E
  cases X with
  | nil => simp [stopData,stopDataBody,stopF,stopCols] at e
  | cons Q X =>
    obtain ⟨c,d,_⟩ := PickCols.first (X:=X) (Q:=Q) y
    have v : OpenRoute a (.node (Q::X)) sd .top [] (Q::X) init none 0 0 :=
      ⟨Bank.root M.ok g c,.top,begin_site g,y,by simp [height,visible,Branch.pt,Branch.path,ColAddr.num],rfl,e⟩
    have w := v.restore (n:=a.length) F M l e h (by simp) (by simp)
    obtain ⟨_,_,A⟩ := w.endAt
    have q := w.replay (by simp [height,visible]) b (n:=n)
    have z := w.tail
    simp only [Branch.pt,Branch.path,List.length_nil,Nat.sub_zero] at z
    exact ⟨route_output A.guide.toBase z d q,A.guide.toBase⟩

#print axioms ordinary_copies

end ScanRead
end BLBMS
