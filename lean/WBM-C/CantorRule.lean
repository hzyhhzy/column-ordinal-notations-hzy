import Summands

/-! The two reversals are independent: the last summand is the head
    of the stack, and its last cell is the head of the tape. -/
namespace WBMC
open WBM
noncomputable section

abbrev Stack := List Tape

inductive Term where
  | top
  | data (blocks : Stack)

def zero := Term.data []

def seed : Nat → Term
  | 0 => zero
  | 1 => .data [[]]
  | k+2 => .data [triangle (k+1) 1]

def whole (c : Cell) (t : Tape) : Prop := c.parents=[0] ∧ (t≠[] ∨ c.d=1)

/-- A child of a summand is a list of summands. At a whole cut
    it consists of the retained prefix and n *exact* copies. -/
def pieces : Tape → Nat → Stack
  | [], _ => []
  | c::t, n => open Classical in
    if whole c t then List.replicate (n+1) t else [calculate (c::t) n]

def FS : Term → Nat → Term
  | .top, n => seed n
  | .data [], _ => zero
  | .data (b::u), n => .data (pieces b n ++ u)

/-- Zero is the sole input without a descending edge. -/
def Edge (b a : Term) : Prop := a≠zero ∧ ∃ n, b=FS a n

theorem open_high (k n) :
    FS (seed (k+3)) n = .data [triangle (k+1) n] := by
  have h : ¬whole (WBM.baseCell (k+2) 0) [] := by
    intro e
    rcases e.2 with e|e
    · exact e rfl
    · change k+2=1 at e
      omega
  change Term.data (pieces (WBM.baseCell (k+2) 0::[]) n ++ []) = _
  rw [pieces,if_neg h,List.append_nil]
  exact congrArg (fun a => Term.data [a]) (WBM.open_high k n)

theorem open_low (n) :
    FS (seed 2) n = .data (List.replicate (n+1) []) := by
  change Term.data (pieces (WBM.baseCell 1 0::[]) n ++ []) = _
  rw [pieces,if_pos (show whole (WBM.baseCell 1 0) [] from ⟨rfl,.inr rfl⟩),List.append_nil]

theorem whole_cut {c t} (cut : whole c t) (u n) :
    FS (.data ((c::t)::u)) n = .data (List.replicate (n+1) t ++ u) := by
  rw [FS,pieces,if_pos cut]

theorem inner_cut {c t} (cut : ¬whole c t) (u n) :
    FS (.data ((c::t)::u)) n = .data (calculate (c::t) n::u) := by
  rw [FS,pieces,if_neg cut]; rfl

theorem cut_zero (c t u) : FS (.data ((c::t)::u)) 0 = .data (t::u) := by
  rw [FS,pieces]
  split
  · rfl
  · rw [WBM.cut_zero]; rfl

theorem cut_root (u n) : FS (.data ([]::u)) n = .data u := rfl

def Valid : Term → Prop
  | .top => True
  | .data w => ∀ b ∈ w, Ready b

theorem seed_valid (n) : Valid (seed n) := by
  match n with
  | 0 => intro x hx; cases hx
  | 1 =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ready_nil
  | k+2 =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ready_tri _ _

theorem pieces_ready {b} (h : Ready b) (n) : ∀ t ∈ pieces b n, Ready t := by
  intro w hw
  cases b with
  | nil => cases hw
  | cons c t =>
    rw [pieces] at hw
    split at hw
    · obtain rfl := (List.mem_replicate.mp hw).2
      exact h.tail
    · rename_i normal
      obtain rfl := List.mem_singleton.mp hw
      by_cases empty : t=[]
      · subst t
        obtain ⟨k,e⟩ := h.one
        cases k with
        | zero =>
          rw [triangle,triangle] at e
          have he := (List.cons.inj e).1
          subst c
          exact False.elim (normal ⟨rfl,.inr rfl⟩)
        | succ k => rw [e,WBM.open_high]; exact ready_tri _ _
      · exact ready_internal h empty (fun p => normal ⟨p,.inl empty⟩) n

theorem Valid.child {a} (ha : Valid a) (n) : Valid (FS a n) := by
  cases a with
  | top => exact seed_valid n
  | data w =>
    cases w with
    | nil => exact ha
    | cons b u =>
      intro t h
      rcases List.mem_append.mp h with e|e
      · exact pieces_ready (ha _ (by simp)) n t e
      · exact ha t (List.mem_cons_of_mem _ e)

theorem each_piece {b} (h : Ready b) (n) : ∀ t ∈ pieces b n, Move t b := by
  intro w hw
  cases b with
  | nil => cases hw
  | cons c t =>
    rw [pieces] at hw
    split at hw
    · obtain rfl := (List.mem_replicate.mp hw).2
      exact .delete h.1.1
    · obtain rfl := List.mem_singleton.mp hw
      exact single _ _ h.1 _

theorem zero_acc : Acc Edge zero := by
  exact .intro _ (fun _ e => False.elim (e.1 rfl))

/-- The older part u may have any accessible future. Only its
    accessibility matters while the right summand is expanded. -/
theorem prepend {b} (h : Acc Move b) :
    Ready b → ∀ u, Acc Edge (.data u) → Acc Edge (.data (b::u)) := by
  induction h with
  | intro b _ ih =>
    intro r u au
    constructor
    rintro _ ⟨_,n,rfl⟩
    rw [FS]
    have glue : ∀ v : Stack, (∀ t ∈ v, Move t b ∧ Ready t) →
        Acc Edge (.data (v++u)) := by
      intro v
      induction v with
      | nil => exact fun _ => au
      | cons t v prev =>
        intro all
        obtain ⟨m,s⟩ := all t (by simp)
        exact ih t m s (v++u) (prev (fun w e => all w (List.mem_cons_of_mem _ e)))
    exact glue _ (fun t e => ⟨each_piece r n t e,pieces_ready r n t e⟩)

theorem seed_acc (n) : Acc Edge (seed n) := by
  match n with
  | 0 => exact zero_acc
  | 1 => exact prepend (moves_accessible 1 0) ready_nil [] zero_acc
  | k+2 => exact prepend (moves_accessible (k+1) 1) (ready_tri k 1) [] zero_acc

theorem exact_top : Acc Edge .top := by
  constructor
  rintro _ ⟨_,n,rfl⟩
  exact seed_acc n

end
end WBMC
