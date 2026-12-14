import DeltaOrder

/- Adapted from the user’s ZW-r Lean proof, Descent.lean. -/
namespace ZWDelta

variable {a b c p : Word} {X Y : Col} {s : Feed}

/-- The reflexive, transitive closure of actual nonempty-word expansions. -/
inductive Path : Word → Word → Prop
 | refl (u : Word) : Path u u
 | next {u z : Word} {t : Col} (h : Path u (z++[t])) (n : Nat) : Path u (z++write t n)

theorem Path.trans (h : Path a b) (f : Path b c) : Path a c := by
  induction f with
  | refl => exact h
  | next _ n ih => exact .next ih n

theorem Path.step (p : Word) (X n) : Path (p++[X]) (fs (p++[X]) n) := by
  rw [fs_last]
  exact .next (.refl _) _

theorem Path.trim (p a : Word) : Path (p++a) p := by
  suffices H : ∀ n (a : Word), a.length=n → Path (p++a) p from H _ _ rfl
  intro n
  induction n with
  | zero =>
    intro b eq
    rw [List.eq_nil_of_length_eq_zero eq,List.append_nil]
    exact .refl _
  | succ n ih =>
    intro b eq
    obtain ⟨v,x,rfl⟩ := to_snoc (a:=b) (by intro h;simp [h] at eq)
    rw [←List.append_assoc]
    apply (Path.step _ x 0).trans
    rw [fs_last,write_zero,List.append_nil]
    exact ih v (by simpa using eq)

def SupplyFrom (a p : Word) (s : Feed) := ∀ m, Path a (p++part s m)

theorem Path.produce (h : Path a (p++[X])) (big : 1<X.h) :
    SupplyFrom a p (supply X) := by
  intro m
  have q := h.next m
  obtain ⟨d,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right m (live_width big))
  rw [write,hk,part_more,←List.append_assoc] at q
  exact q.trans (Path.trim _ _)

theorem Reads.realize (valid : Reads s b) (open' : SupplyFrom a p s) :
    Path a (p++b) := by
  induction valid generalizing p with
  | stop => exact open' 0
  | next _ ih =>
    rw [←List.singleton_append,←List.append_assoc]
    apply ih
    intro m; simpa [part] using open' (m+1)
  | down big _ ih => exact ih (Path.produce (open' 1) big)

theorem Reads.descend (u : Reads s a) (v : Reads s b) (lt : Lex (digits b) (digits a))
    (p : Word) : Path (p++a) (p++b) := by
  induction u generalizing p b with
  | stop => cases b <;> cases lt
  | @next s tail _ ih =>
    cases b with
    | nil => rw [List.append_nil]; exact Path.trim _ _
    | cons y ys =>
      rcases first_cases lt with sm|⟨eq,t⟩
      · obtain ⟨high,sub⟩ := v.lt sm
        have c : Path (p++s 0::tail) (p++[s 0]) := by
          rw [←List.singleton_append (l:=tail),←List.append_assoc]
          exact Path.trim _ _
        exact sub.realize (c.produce high)
      · obtain ⟨rfl,rest⟩ := v.eq eq
        simpa using ih rest t (p++[s 0])
  | down big sub ih => exact ih (lower_closed big sub ⟨v,lt⟩) lt p

theorem lex_more {s t : List Nat} (l : Lex s t) (p : List Nat) :
    Lex (p++s) (p++t) := by
  induction p with
  | nil => exact l
  | cons _ _ ih => exact .cons ih

theorem fs_strict (p X n) :
    Lex (digits (fs (p++[X]) n)) (digits (p++[X])) := by
  simp only [fs_last,digits,List.map_append]
  apply lex_more
  by_cases big : 1<X.h
  · have e := supply_lt big
    unfold write
    cases n*width X with
    | zero => exact .nil
    | succ k =>
      rw [part,List.map_cons,List.map_cons]
      exact .rel (by omega)
  · simp only [write,(width_lit X).mpr (by omega),Nat.mul_zero,part,List.map_nil]
    exact .nil

theorem lex_trans {x y z : List Nat} (a : Lex x y) (b : Lex y z) : Lex x z := by
  induction a generalizing z with
  | nil => cases b <;> exact .nil
  | rel lt =>
    cases b with
    | rel sm => exact .rel (Nat.lt_trans lt sm)
    | cons => exact .rel lt
  | cons _ ih =>
    cases b with
    | rel lt => exact .rel lt
    | cons h => exact .cons (ih h)

theorem lex_irrefl (x : List Nat) : ¬Lex x x := by
  induction x with
  | nil => intro h;cases h
  | cons a tail ih =>
    intro h
    cases h with
    | rel lt => exact Nat.lt_irrefl _ lt
    | cons s => exact ih s

theorem Path.decreases (h : Path a b) : a=b ∨ Lex (digits b) (digits a) := by
  induction h with
  | refl => exact Or.inl rfl
  | @next p X _ n ih =>
    have s := fs_strict p X n
    rw [fs_last] at s
    right
    rcases ih with rfl|lt
    · exact s
    · exact lex_trans s lt

/-- On the reachable domain, lexicographic order is exactly proper
    reachability. This includes paths that delete an arbitrary suffix. -/
theorem exact_descent (u : Standard a) (v : Standard b) :
    Lex (digits b) (digits a) ↔ Path a b ∧ a≠b := by
  refine ⟨fun h => ⟨u.reads.descend v.reads h [],?_⟩,
    fun h => h.1.decreases.resolve_left h.2⟩
  intro eq;subst b;exact lex_irrefl _ h

theorem lex_compare (x y : List Nat) : Lex x y ∨ x=y ∨ Lex y x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .nil
  | cons a x ih =>
    cases y with
    | nil => exact .inr (.inr .nil)
    | cons b y =>
      by_cases lt : a<b
      · exact .inl (.rel lt)
      by_cases gt : b<a
      · exact .inr (.inr (.rel gt))
      have ab : a=b := by omega
      subst b
      rcases ih y with l|rfl|r
      · exact .inl (.cons l)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.cons r))

theorem comparable (a b : Term) : Less a b ∨ a=b ∨ Less b a := by
  rcases lex_compare a.1 b.1 with l|e|g
  · exact Or.inl l
  · exact Or.inr (.inl (Subtype.ext e))
  · exact Or.inr (.inr g)

end ZWDelta
