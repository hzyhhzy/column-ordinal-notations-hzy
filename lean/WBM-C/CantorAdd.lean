import AtomOrder

/-! Concatenating Cantor words. A normalized middle operand suffices for
    associativity, since all earlier or later lists can remain arbitrary. -/
namespace WBMC
open WBM

theorem add_right_zero (u) : add u [] = u := rfl

theorem add_left_zero (v) : add [] v = v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases v with
    | nil => rfl
    | cons b v => exact congrArg (a::·) ih

theorem add_prefix (u v a) :
    add u (v++[a]) = v++a::keep a u := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    simp only [List.cons_append]
    cases v with
    | nil => rfl
    | cons c v => exact congrArg (b::·) ih

theorem keep_twice {a b} (lt : word a < word b) (u) :
    keep b (keep a u)=keep b u := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    rw [show keep a (t::u) = if word t < word a then keep a u else t::u from rfl]
    split
    · rename_i p
      rw [ih,show keep b (t::u) = keep b u from by rw [keep,if_pos (List.lt_trans p lt)]]
    · rfl

theorem keep_all {v : Stack} {b} (sm : ∀ c ∈ v, word c<word b) (u) :
    keep b (v++u)=keep b u := by
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [List.cons_append,keep,if_pos (sm t (by simp))]
    exact ih (fun c h => sm c (List.mem_cons_of_mem _ h))

theorem keep_ends {a b} (ne : ¬word a < word b) (v : Stack) :
    ∃ z, ∀ u, keep b (v++a::u)=z++a::u := by
  induction v with
  | nil =>
    exact ⟨[],fun u => by simp only [List.nil_append,keep,if_neg ne]⟩
  | cons t v ih =>
    by_cases lt : word t<word b
    · obtain ⟨z,q⟩ := ih
      exact ⟨z,fun u => by rw [List.cons_append,keep,if_pos lt,q]⟩
    · exact ⟨t::v,fun u => by rw [List.cons_append,keep,if_neg lt]⟩

theorem last_segment (v : Stack) : v=[] ∨ ∃ u a, v=u++[a] := by
  induction v with
  | nil => exact .inl rfl
  | cons t v ih =>
    right
    rcases ih with rfl | ⟨u,a,rfl⟩
    · exact ⟨[],t,rfl⟩
    · exact ⟨t::u,a,rfl⟩

theorem add_at_end (u v b) (s : Normal v) :
    b::keep b (add u v) = add u (b::keep b v) := by
  rcases last_segment v with rfl | ⟨v,a,rfl⟩
  · rfl
  ·
    rw [add_prefix]
    by_cases lt : word a < word b
    · have sm : ∀ c ∈ v++[a], word c<word b := by
        intro c h
        rcases List.mem_append.mp h with m|e
        · have cmp := (under_iff (s.mem (a:=a) (by simp)) (s.mem h)).mp
            (s.split.2.2 c m a (by simp))
          rcases cmp with p|e
          · exact List.lt_trans p lt
          · exact e ▸ lt
        · obtain rfl := List.mem_singleton.mp e
          exact lt
      rw [show v++a::keep a u = (v++[a])++keep a u by simp,
          keep_all sm,keep_twice lt]
      have eq : keep b (v++[a])=[] := by
        simpa only [List.append_nil,keep] using keep_all sm []
      rw [eq]; rfl
    · obtain ⟨z,q⟩ := keep_ends lt v
      rw [q,q []]
      exact (add_prefix u (b::z) a).symm

theorem add_associative (u v w) (s : Normal v) : add (add u v) w=add u (add v w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases w with
    | nil => exact add_at_end u v b s
    | cons c w =>
      change b::add (add u v) (c::w)=add u (b::add v (c::w))
      have ok : ∃ z, add v (c::w) = c::z := by
        cases w <;> simp [add]
      obtain ⟨z,q⟩ := ok
      rw [q,add,ih,q]

end WBMC
