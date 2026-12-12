import Stack

/-!
Combined words. The first empty physical column 0 is implicit. Physical
column i>0 is the prefix of length i of the history in chronological order.
Reversal is for efficient extension. Trim all trailing blanks when looking
at the matrix of a particular colour.
-/
namespace WBM
open Columns WBM.Control
structure Cell where
  control : Column
  parents : List Nat

abbrev Tape := List Cell
def history (A : Tape) : Word := A.map Cell.control
def Cell.d (c : Cell) := c.control.h.1
def Cell.q (c : Cell) := c.control.h.2

def wires (d : Nat) : Tape → Edges
  | [] => fun _ _ _ => False
  | c::t => fun i r u => if i=t.length+1 then c.d=d ∧ c.parents[r]?=some u
                            else wires d t i r u

def matrix (d : Nat) : Tape → Board
  | [] => ⟨0,fun _ _ _ => False⟩
  | c::t => if c.d=d then ⟨t.length+2,wires d (c::t)⟩ else matrix d t

def live (d : Nat) : Tape → List Word
  | [] => []
  | c::t => if c.d=d ∧ 2≤c.q then history (c::t)::live d t else live d t

def layer (d : Nat) (t : Tape) : Layer := ⟨live d t,matrix d t⟩
def stats : Profile Tape := ⟨List.length,layer⟩

def Left : Tape → Prop
  | [] => True
  | c::t => Left t ∧ ∀ i ∈ c.parents, i≤t.length

def Cap (n : Nat) (t : Tape) := ∀ c ∈ t, c.d ≤ n

theorem Left.bounds {t : Tape} (h : Left t) (d : Nat) :
    ∃ l, ∀ i r u, wires d t i r u → u<i ∧ r<l := by
  induction t with
  | nil =>
    exact ⟨0,fun _ _ _ e => False.elim e⟩
  | cons c t ih =>
    obtain ⟨l,b⟩ := ih h.1
    refine ⟨l+c.parents.length,?_⟩
    intro i r u edge
    rw [wires] at edge
    split at edge
    · rename_i pos
      obtain ⟨_,e⟩ := edge
      have u1 := h.2 u (List.mem_of_getElem? e)
      obtain ⟨r1,_⟩ := List.getElem?_eq_some_iff.mp e
      omega
    · obtain ⟨vi,rl⟩ := b _ _ _ edge
      exact ⟨vi,by omega⟩

theorem Left.flat {t : Tape} (h : Left t) (d : Nat) :
    Bounded (matrix d t).width (matrix d t).edges := by
  induction t with
  | nil => exact ⟨0,fun _ _ _ _ e => False.elim e⟩
  | cons c t ih =>
    rw [matrix]
    split
    · obtain ⟨l,b⟩ := h.bounds d
      exact ⟨l,fun _ _ _ _ => b _ _ _⟩
    · exact ih h.1

/-- A fresh lower-colour triangle may start from the empty context,
    skipping irrelevant columns and all the other triangles. -/
inductive Born : Word → Prop
  | empty : Born []
  | next {b w m} (prev : Born b) (add : Add b b w m true)
      (diag : Diagonal b m) : Born w

theorem Born.good {w : Word} (h : Born w) : Acc Child w := by
  suffices Rooted w from this.good
  induction h with
  | empty => exact Rooted.empty
  | next _ add diag ih => exact ih.next add diag

/-- A whole replacement of the last column. Its new columns can be
    interleaved in any order. The only requirements are on the single
    column records above and the passive matrix move below. -/
inductive Write (x : Cell) (tail : Tape) : Tape → Prop
  | erase : Write x tail tail
  | append {t: Tape} {c : Cell} (before : Write x tail t)
      (pos : 0<x.d) (cap : c.d≤x.d)
      (same : 2≤c.q → c.d=x.d → 2≤x.q ∧ Child (history (c::t)) (history (x::tail)))
      (fresh : 2≤c.q → c.d<x.d → Born (history (c::t))) :
      Write x tail (c::t)

inductive Step : Tape → Tape → Prop
  | replace {x : Cell} {t w : Tape} (write : Write x t w)
      (ok : Left w) (passive : 0<x.d → x.q<2 → Passive (matrix x.d w) (matrix x.d (x::t))) :
      Step w (x::t)

theorem Write.high {x t w} (write : Write x t w) {d} (higher : x.d<d) :
    layer d w = layer d (x::t) := by
  induction write with
  | erase =>
    simp [layer,live,matrix,Nat.ne_of_lt higher]
  | @append t' c _ _ cap _ _ ih =>
    have ne := Nat.ne_of_lt (Nat.lt_of_le_of_lt cap higher)
    simpa [layer,live,matrix,ne] using ih

theorem Write.bound {x t w} (write : Write x t w) {n} (cap : Cap n (x::t)) :
    Cap n w := by
  induction write with
  | erase => exact fun c e => cap c (by simp [e])
  | @append t' c _ _ le _ _ ih =>
    intro v e
    rcases List.mem_cons.mp e with rfl | q
    · exact Nat.le_trans le (cap x (by simp))
    · exact ih _ q

theorem Write.front {x t w} (write : Write x t w) :
    ∃ kids, live x.d w = kids ++ live x.d t ∧
      (∀ b ∈ kids, 2≤x.q ∧ Child b (history (x::t))) := by
  induction write with
  | erase => exact ⟨[],rfl,fun _ e => False.elim (List.not_mem_nil e)⟩
  | @append t' c _ _ _ same _ ih =>
    obtain ⟨kids,eq,h⟩ := ih
    rw [live]
    split
    · rename_i test
      refine ⟨_::kids,by rw [eq]; rfl,?_⟩
      intro b e
      rcases List.mem_cons.mp e with rfl|mem
      · exact same test.2 test.1
      · exact h _ mem
    · exact ⟨kids,eq,h⟩

theorem Write.preserves {x t w} (wr : Write x t w) {d} (h : Ready (live d (x::t))) :
    Ready (live d w) := by
  induction wr with
  | erase =>
    intro b e
    apply h
    rw [live]
    split
    · exact List.mem_cons_of_mem _ e
    · exact e
  | @append t' c _ _ cap same fresh ih =>
    rw [live]
    split
    · rename_i test
      intro b e
      rcases List.mem_cons.mp e with rfl|v
      · by_cases eq : c.d=x.d
        · have root : x.d=d := eq.symm.trans test.1
          obtain ⟨big,kid⟩ := same test.2 eq
          have ready := h (history (x::t)) (by rw [live,if_pos ⟨root,big⟩]; simp)
          exact ready.inv kid
        · exact (fresh test.2 (by omega)).good
      · exact ih _ v
    · exact ih

theorem keep {w a} (s : Step w a) (v : stats.Healthy a) : stats.Healthy w := by
  intro d
  cases s with
  | replace wr ok _ => exact ⟨wr.preserves (v d).1,ok.flat d⟩

theorem decrease {n w a} (s : Step w a) (bound : Cap n a) (h : stats.Healthy a) :
    Cap n w ∧ stats.Descent n w a := by
  have new := keep s h
  cases s with
  | @replace x t w wr ok passive =>
    refine ⟨wr.bound bound,stats.focus (d:=x.d) (bound _ (by simp))
      (fun _ hi => wr.high hi) ?_ ?_⟩
    · intro zero
      cases wr with
      | erase => exact Nat.lt_succ_self _
      | append _ pos _ _ _ => omega
    · intro pos
      obtain ⟨kids,eq,each⟩ := wr.front
      refine ⟨new x.d,?_⟩
      change Pop (live x.d w) (live x.d (x::t)) ∨
        live x.d w = live x.d (x::t) ∧ Passive (matrix x.d w) (matrix x.d (x::t))
      by_cases enough : 2≤x.q
      · left
        rw [eq,live,if_pos ⟨rfl,enough⟩]
        exact Pop.replace (fun b mem => (each b mem).2)
      · have nil : kids=[] := by
          cases kids with
          | nil => rfl
          | cons b s => exact False.elim (enough (each b (by simp)).1)
        rw [nil,List.nil_append] at eq
        right
        exact ⟨by simp [live,enough,eq],passive pos (by omega)⟩

theorem accessible {n t} (bound : Cap n t) (ok : Left t)
    (roots : ∀ d, ∀ w ∈ live d t, Born w) : Acc Step t := by
  apply stats.accessible Step n (Cap n) (fun _ _ => keep) (fun _ _ => decrease) _ bound
  exact fun d => ⟨fun w mem => (roots d w mem).good,ok.flat d⟩
end WBM
