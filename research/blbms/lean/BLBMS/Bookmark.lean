import BLBMS.Color
/-! Remember the pending head just beyond a copied block. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {d : Nat} {u v' : Graph}

/-- Head i has paid for slot d in the column of x. The caller will
resume at x after the prefix ending immediately before x is complete. -/
structure Bookmark (a : Graph) (x i t d : Nat) : Prop extends Coherent a where
  head : IsHead a x
  own : owner a x = t
  mem : i ∈ heads a t
  prior : i < x
  ray : Ray a i (parent a x) d true
  ready : ∀ ⦃k⦄, Need a k → i < k

theorem Need.bookmark (p : Need a i) :
    Bookmark (fillData a i).output (fillData a i).staged.length i (owner a i) (scan a i) := by
  have L := (p.head.attached p.scope).1
  have J := Nat.lt_trans (p.head.parent_lt p.scope) L
  have w : i < i+(fillData a i).width := Nat.lt_add_of_pos_right p.width_pos
  have H := p.inflation
  rw [p.staged_len,←leap_at]
  refine ⟨p.output,H.ishead p.head,?_,?_,by rw [leap_at]; exact w,?_,fun _ k => p.after k⟩
  · rw [H.owner p.head.bound p.head.pos,leap_lower L]
  · exact (p.retains.key.mem w).mp p.stage_mem
  rw [H.parent p.head,leap_lower J]
  exact p.output_ray

theorem Bookmark.move (b : Bookmark a x i t d) (p : Need a k) (h : k < x) :
    Bookmark (fillData a k).output (x+(fillData a k).width) i t d := by
  have V := p.inflation
  have l := b.ready p
  have e := Nat.lt_trans (head_mem b.mem).1 l
  have m := Nat.lt_of_le_of_lt (b.ray.index b.toForm) l
  rw [←leap_upper (Nat.le_of_lt h)]
  refine ⟨p.output,V.ishead b.head,?_,(p.unchanged.key.mem l).mp b.mem,?_,?_,
    fun _ q => Nat.lt_trans l (p.after q)⟩
  · rw [V.owner b.head.bound b.head.pos,b.own,leap_lower e]
  · rw [leap_upper (Nat.le_of_lt h)]; omega
  have q := V.ray b.ray
  rw [leap_lower l,leap_lower m] at q
  rw [V.parent b.head]
  exact q

theorem Bookmark.progress (b : Bookmark a x i t d) (p : Need a x) :
    owner a x - scan a x < t - d := by
  have h := b.mem
  rw [←b.own] at h
  have L := partner_le p.toForm p.prior (b.head.ownerCol p.scope) h b.prior b.ray
  rw [←p.cursor.2.2] at L
  have G := b.ray.finish.before p.cursor.1 ((b.ray.finish.rank_lt p.cursor.1).mp L) p.donor_head
  have U := p.before
  have E := b.own
  omega

theorem Need.follow (p : Need a i) (s : Coherent b) (e : a <+: b) : Need b i := by
  obtain ⟨u,rfl⟩ := e
  exact s.need (mismatch_append u p.mismatch)

theorem Need.sync (p : Need a i) (q : Need b i) (e : a <+: b) :
    (fillData a i).output <+: (fillData b i).output ∧
      (fillData a i).output.length = a.length + (fillData b i).width := by
  obtain ⟨u,rfl⟩ := e
  have R : request (a++u) i = request a i := request_append p.head.bound
  have L := Nat.le_of_lt p.head.bound
  have H := q.inflation.len
  rw [←q.place,R,Fill.place_append _ u (show (request a i).i ≤ a.length from L),p.place] at H ⊢
  rw [List.length_append,List.length_map,List.length_append] at H
  exact ⟨⟨_,rfl⟩,by omega⟩

theorem Bookmark.replay (p : Inserts u v') (q : Bookmark a u.length i t d) (e : u <+: a) :
    ∃ b, Inserts a b ∧ v' <+: b ∧ Bookmark b v'.length i t d ∧
      b.length - v'.length = a.length - u.length := by
  induction p generalizing a with
  | refl => exact ⟨a,.refl _,e,q,rfl⟩
  | step h _ ih =>
    have k := h.follow q.toCoherent e
    obtain ⟨l,g⟩ := h.sync k e
    have w := q.move k h.head.bound
    rw [←g] at w
    obtain ⟨b,P,S,T,E⟩ := ih w l
    exact ⟨b,.step k P,S,T,by rw [E,k.inflation.len,g]; omega⟩

#print axioms Bookmark.replay
#print axioms Bookmark.progress
end BLBMS
