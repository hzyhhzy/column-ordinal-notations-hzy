import Compare.Pull
/-! The original star and the leading ordinary copy use the very same boundary, including partners at the shared column. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace Pull
variable {o : Ordinary} (T : Pull a b o f) (m : marked a o.v)
include T m

theorem via : StarRows a o.q o.v := by
  refine ⟨T.old.ok,T.was,?_⟩
  have D := Ray.direct T.old.ok.1.toForm T.was
  rw [show (cell a o.v).star=true from m,T.root,T.aim] at D
  rw [owner_equal T.donor];exact D

theorem closed : past a o.q≤o.t := by
  have q := (T.via m).via.marked_before T.old.ok.1.toForm T.was
    (by rw [T.slot,owner_equal T.donor];exact Nat.ne_of_gt T.rt)
  rwa [T.slot] at q

theorem identify (v : Rim a o.q x) :
    f (o.shift 1 x)=rebase a o.q o.v x := by
  rcases v with l|⟨e,k⟩
  · rcases Nat.eq_or_lt_of_le l with rfl|l
    · rw [StarRows.root,T.slot,owner_equal T.donor,Ordinary.shift_base,
        show o.target 0=o.t by simp [Ordinary.target],T.made.fixed T.tv]
    rw [StarRows.early l]
    rw [owner_equal T.donor] at l
    rw [Ordinary.shift_early o _ l,T.made.fixed (Nat.lt_trans l T.rv)]
  rcases Nat.eq_or_lt_of_le k with rfl|l
  · rw [(T.via m).atTop,T.shift_late 0 (Nat.le_refl _),T.fixed]
  have h := (T.via m).mapped e (Nat.le_of_lt l)
  rw [owner_equal T.donor] at e h
  rw [T.slot] at h
  have d := T.partner ((T.clip.mem (Nat.lt_trans l (Nat.lt_trans T.qv T.pos))).mp e) l
  dsimp only at d
  rw [Ordinary.shift_old o 0 (head_mem e).1 l,Nat.zero_mul,Nat.add_zero,T.made.fixed d.2.1]
  exact T.old.ok.1.partner_unique T.top
    ((T.clip.mem (Nat.lt_trans d.2.1 T.pos)).mpr d.1) h.1 (T.clip.liftStar d.2.2) h.2.2

theorem agree : Iso a o.q b o.v (TaggedBy (Rim a o.q) (rebase a o.q o.v)) := by
  have z := Nat.lt_of_le_of_lt (T.closed m) T.tv
  have v := Nat.lt_trans z T.pos
  have f₁ := (T.clip.closed T.old.ok.1.toCoherent T.target v).skeleton.simple
  have g := T.prefix
  have p : past o.a o.q<o.v := by rw [←T.clip.past_eq v];exact z
  have f₂ := (g.whole T.form.toCoherent T.done.toCoherent (T.rcol.head T.hit)
    (Nat.le_of_lt p) (by rw [←g.key.past_eq p];exact Nat.le_of_lt p)).skeleton.simple
  apply ((f₁.trans f₂ T.form.toForm).trans T.reduction T.done.toForm).limit T.old.ok.1.toForm
  rintro x y w E ⟨j,⟨k,u,v⟩,h⟩
  change x=k at u
  change k=j at v
  subst k j
  have R : Rim a o.q x := E.imp (fun p => Nat.le_of_lt p) fun p => ⟨p,w⟩
  exact ⟨R,(T.identify m R).symm.trans h⟩

theorem join : Iso a o.v b o.v (TaggedBy (fun x => x≤o.v) id) := by
  apply (((T.via m).rowIso.symm T.old.ok.1.toForm).trans (T.agree m) T.old.ok.1.toForm).limit
    T.old.ok.1.toForm
  rintro x y l _ ⟨z,⟨_,p⟩,_,q⟩
  exact ⟨l,p.symm.trans q⟩

end Pull

end BLBMS
