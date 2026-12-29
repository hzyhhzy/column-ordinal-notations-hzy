import BLBMS.SpecialCopy
/-! The supply for each special copy consists of the original
prefix followed by zero or more unmarked outer heads. -/
namespace BLBMS.Special
set_option autoImplicit false
variable {s : Special} {x y z i j k n : Nat} {a b u : Graph} {F G : Nat → Nat}
  {p q : Frame}

namespace Ready
variable (h : Ready s)
include h


theorem guard (d : Built (s.copies (k+1)) b s.v G) :
    Watch b s.slot s.e s.slot b.length := by
  induction k generalizing b G with
  | zero =>
    have EQ := h.origin d
    rw [←EQ]
    rintro y m _ i g ⟨z,q⟩
    have H := h.pre.column.head m
    have J := (q.strong (by rw [H.site_eq,owner_equal m]; omega)).2.1
    have V := head_terminal h.pre.atRoot h.pre.final m
    have E : y<s.e := Nat.lt_of_le_of_ne V (fun e => h.pre.clear (e ▸ J))
    exact ⟨_,E,Ray.stop ⟨h.pre.column,.inr m⟩⟩
  | succ k ih =>
    obtain ⟨a,F,D,V⟩ := h.earlier d
    obtain ⟨U,N,R⟩ := h.last_rep d
    have e := V.size
    rw [h.copy_len] at e
    have J := (ih D).extend V.same D.trace.result.toForm d.trace.result.toForm
    rintro y m _ i g ⟨z,q⟩
    have H : IsHead b y := (h.good d).column.head m
    have M := (q.strong (by rw [H.site_eq,owner_equal m]; omega)).2.1
    have f := Nat.lt_of_le_of_ne (head_terminal U R m) (fun e => N (e ▸ M))
    exact J m (by omega) g ⟨_,q⟩

theorem trial (h₀ : Sound s.a) (d : Built (s.copies (k+2)) b s.v G)
    (v : Built (s.copies (k+1)) a s.v F)
    (e : Earlier a b F G (s.copies (k+1)).length) :
    Weld s.parcel (s.many a) (s.many b) s.e s.slot s.e s.slot
      (fence G (s.e+(k+1)*s.width))
      (Shown s.proto s.e) (Traced (s.copies (k+2)) (s.e+(k+1)*s.width) G)
      (G ∘ leap s.e ((k+1)*s.width)) false := by
  have M := h.overlay d
  have Y := (h.guard v).extend e.same v.trace.result.toForm d.trace.result.toForm
  have S := e.size
  rw [h.copy_len] at S
  have K := d.fixed (Nat.lt_trans h.sl h.lt)
  have X := M.across
  have W := X.screen_of d.trace.result
    (by rw [K,←S];exact Y)
  have J := M.install (h.base h₀) (.inr rfl) d.done
    (fun g => (Nat.ne_of_lt (head_mem h.pre.atRoot).2.1 g).elim) W
  rw [leap_lower h.sl,K] at J
  exact ⟨J,.inr ⟨rfl,h.pre.atRoot⟩,h.good v,e.same,rfl,rfl,S⟩

theorem keep (d : Built (s.copies (k+2)) b s.v G) (e : x<s.e) :
    (G ∘ leap s.e ((k+1)*s.width)) x=x := by
  rw [Function.comp_apply,leap_lower e,d.fixed (Nat.lt_trans e h.lt)]

theorem build (v : Complete (s.copies (k+1)) b) (g : Healthy b) :
    ∃ G, Built (s.copies (k+1)) b s.v G := by
  rw [←h.proto_len]
  exact Built.make v g (h.copies _) (h.initial _) h.done

#print axioms Ready.trial
end Ready
end BLBMS.Special
