import Bound.Numeric
/-! Graph vocabulary. Frame inputs to the well-formedness,
subreading, predecessor and substitution tests must be valid codes.
Testing that an event is active or last also validates its code. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def slotEFn (z : ℕ) : Event :=
  Event.slot z

theorem slotECode : Primrec slotEFn := by
  unfold slotEFn
  express

abbrev slotE (A : World) (x : A.N) :=
  readF slotECode A x

@[std_graph] theorem slotE_std (x : ℕ) :
    slotE genuine x =
      encode (Event.slot x) :=
  evalF slotECode (x)

def vertexFn (z : ℕ) : ℕ :=
  (total Event z).atV

theorem vertexCode : Primrec vertexFn := by
  unfold vertexFn
  express

abbrev vertex (A : World) (e : A.N) :=
  readF vertexCode A e

@[std_graph] theorem vertex_std (e : ℕ) :
    vertex genuine e =
      (total Event e).atV :=
  evalNat vertexCode (e)

def rowFn (z : ℕ × ℕ) : ℕ :=
  (total Event z.2).base (total Frame z.1).a

theorem rowCode : Primrec rowFn := by
  unfold rowFn
  express

abbrev row (A : World) (p e : A.N) :=
  readF rowCode A (A.raw.pair p e)

@[std_graph] theorem row_std (p e : ℕ) :
    row genuine p e =
      (total Event e).base (total Frame p).a :=
  evalNat rowCode (p,e)

def slotBitFn (z : ℕ) : Prop :=
  slotTag (total Event z) = true

theorem slotBitCode : Present slotBitFn := by
  unfold slotBitFn
  express

abbrev slotBit (A : World) (e : A.N) :=
  readP slotBitCode A e

@[std_graph] theorem slotBit_std (e : ℕ) :
    slotBit genuine e ↔
      slotTag (total Event e) = true :=
  evalP slotBitCode (e)

def sizeFn (z : ℕ) : ℕ :=
  (total Frame z).a.length

theorem sizeCode : Primrec sizeFn := by
  unfold sizeFn
  express

abbrev size (A : World) (p : A.N) :=
  readF sizeCode A p

@[std_graph] theorem size_std (p : ℕ) :
    size genuine p =
      (total Frame p).a.length :=
  evalNat sizeCode (p)

def shutFn (z : ℕ) : Prop :=
  (total Frame z).shut = true

theorem shutCode : Present shutFn := by
  unfold shutFn
  express

abbrev shut (A : World) (p : A.N) :=
  readP shutCode A p

@[std_graph] theorem shut_std (p : ℕ) :
    shut genuine p ↔
      (total Frame p).shut = true :=
  evalP shutCode (p)

def wordFn (z : ℕ) : Graph :=
  canon (total Frame z).a

theorem wordCode : Primrec wordFn := by
  unfold wordFn
  express

abbrev word (A : World) (p : A.N) :=
  readF wordCode A p

@[std_graph] theorem word_std (p : ℕ) :
    word genuine p =
      encode (canon (total Frame p).a) :=
  evalF wordCode (p)

def onRowFn (z : ℕ × ℕ) : Prop :=
  (total Frame z.1).On z.2

theorem onRowCode : Present onRowFn := by
  unfold onRowFn
  express

abbrev onRow (A : World) (p r : A.N) :=
  readP onRowCode A (A.raw.pair p r)

@[std_graph] theorem onRow_std (p r : ℕ) :
    onRow genuine p r ↔
      (total Frame p).On r :=
  evalP onRowCode (p,r)

def doneRowFn (z : ℕ × ℕ) : Prop :=
  (total Frame z.1).Closed z.2

theorem doneRowCode : Present doneRowFn := by
  unfold doneRowFn
  express

abbrev doneRow (A : World) (p r : A.N) :=
  readP doneRowCode A (A.raw.pair p r)

@[std_graph] theorem doneRow_std (p r : ℕ) :
    doneRow genuine p r ↔
      (total Frame p).Closed r :=
  evalP doneRowCode (p,r)

def insideFn (z : ℕ × ℕ) : Prop :=
  (total Frame z.1).Enter z.2

theorem insideCode : Present insideFn := by
  unfold insideFn
  express

abbrev inside (A : World) (p x : A.N) :=
  readP insideCode A (A.raw.pair p x)

@[std_graph] theorem inside_std (p x : ℕ) :
    inside genuine p x ↔
      (total Frame p).Enter x :=
  evalP insideCode (p,x)

def isColFn (z : ℕ × ℕ) : Prop :=
  IsCol (total Frame z.1).a z.2

theorem isColCode : Present isColFn := by
  unfold isColFn
  express

abbrev isCol (A : World) (p x : A.N) :=
  readP isColCode A (A.raw.pair p x)

@[std_graph] theorem isCol_std (p x : ℕ) :
    isCol genuine p x ↔
      IsCol (total Frame p).a x :=
  evalP isColCode (p,x)

def isHeadFn (z : ℕ × ℕ) : Prop :=
  IsHead (total Frame z.1).a z.2

theorem isHeadCode : Present isHeadFn := by
  unfold isHeadFn
  express

abbrev isHead (A : World) (p x : A.N) :=
  readP isHeadCode A (A.raw.pair p x)

@[std_graph] theorem isHead_std (p x : ℕ) :
    isHead genuine p x ↔
      IsHead (total Frame p).a x :=
  evalP isHeadCode (p,x)

def headsAtFn (z : ℕ × ℕ × ℕ) : Prop :=
  z.2.2 ∈ heads (total Frame z.1).a z.2.1

theorem headsAtCode : Present headsAtFn := by
  unfold headsAtFn
  express

abbrev headsAt (A : World) (p r x : A.N) :=
  readP headsAtCode A (A.raw.pair p (A.raw.pair r x))

@[std_graph] theorem headsAt_std (p r x : ℕ) :
    headsAt genuine p r x ↔
      x ∈ heads (total Frame p).a r :=
  evalP headsAtCode (p,r,x)

def markedAtFn (z : ℕ × ℕ) : Prop :=
  marked (total Frame z.1).a z.2

theorem markedAtCode : Present markedAtFn := by
  unfold markedAtFn
  express

abbrev markedAt (A : World) (p x : A.N) :=
  readP markedAtCode A (A.raw.pair p x)

@[std_graph] theorem markedAt_std (p x : ℕ) :
    markedAt genuine p x ↔
      marked (total Frame p).a x :=
  evalP markedAtCode (p,x)

def parentOfFn (z : ℕ × ℕ) : ℕ :=
  parent (total Frame z.1).a z.2

theorem parentOfCode : Primrec parentOfFn := by
  unfold parentOfFn
  express

abbrev parentOf (A : World) (p x : A.N) :=
  readF parentOfCode A (A.raw.pair p x)

@[std_graph] theorem parentOf_std (p x : ℕ) :
    parentOf genuine p x =
      parent (total Frame p).a x :=
  evalNat parentOfCode (p,x)

def ownerOfFn (z : ℕ × ℕ) : ℕ :=
  owner (total Frame z.1).a z.2

theorem ownerOfCode : Primrec ownerOfFn := by
  unfold ownerOfFn
  express

abbrev ownerOf (A : World) (p x : A.N) :=
  readF ownerOfCode A (A.raw.pair p x)

@[std_graph] theorem ownerOf_std (p x : ℕ) :
    ownerOf genuine p x =
      owner (total Frame p).a x :=
  evalNat ownerOfCode (p,x)

def destOfFn (z : ℕ × ℕ) : ℕ :=
  dest (total Frame z.1).a z.2

theorem destOfCode : Primrec destOfFn := by
  unfold destOfFn
  express

abbrev destOf (A : World) (p x : A.N) :=
  readF destOfCode A (A.raw.pair p x)

@[std_graph] theorem destOf_std (p x : ℕ) :
    destOf genuine p x =
      dest (total Frame p).a x :=
  evalNat destOfCode (p,x)

def siteOfFn (z : ℕ × ℕ) : ℕ :=
  site (total Frame z.1).a z.2

theorem siteOfCode : Primrec siteOfFn := by
  unfold siteOfFn
  express

abbrev siteOf (A : World) (p x : A.N) :=
  readF siteOfCode A (A.raw.pair p x)

@[std_graph] theorem siteOf_std (p x : ℕ) :
    siteOf genuine p x =
      site (total Frame p).a x :=
  evalNat siteOfCode (p,x)

def pastOfFn (z : ℕ × ℕ) : ℕ :=
  past (total Frame z.1).a z.2

theorem pastOfCode : Primrec pastOfFn := by
  unfold pastOfFn
  express

abbrev pastOf (A : World) (p x : A.N) :=
  readF pastOfCode A (A.raw.pair p x)

@[std_graph] theorem pastOf_std (p x : ℕ) :
    pastOf genuine p x =
      past (total Frame p).a x :=
  evalNat pastOfCode (p,x)

def atSlotFn (z : ℕ × ℕ × ℕ) : Prop :=
  Slot (total Frame z.1).a z.2.1 z.2.2

theorem atSlotCode : Present atSlotFn := by
  unfold atSlotFn
  express

abbrev atSlot (A : World) (p r x : A.N) :=
  readP atSlotCode A (A.raw.pair p (A.raw.pair r x))

@[std_graph] theorem atSlot_std (p r x : ℕ) :
    atSlot genuine p r x ↔
      Slot (total Frame p).a r x :=
  evalP atSlotCode (p,r,x)

def earlierAtFn (z : ℕ × ℕ × ℕ) : Prop :=
  slotLt z.1 z.2.1 z.2.2

theorem earlierAtCode : Present earlierAtFn := by
  unfold earlierAtFn
  express

abbrev earlierAt (A : World) (r x y : A.N) :=
  readP earlierAtCode A (A.raw.pair r (A.raw.pair x y))

@[std_graph] theorem earlierAt_std (r x y : ℕ) :
    earlierAt genuine r x y ↔
      slotLt r x y :=
  evalP earlierAtCode (r,x,y)

def rayFn (z : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ b, Ray (total Frame z.1).a z.2.1 z.2.2.1 z.2.2.2 b

theorem rayCode : Present rayFn := by
  unfold rayFn
  express

abbrev ray (A : World) (p x r y : A.N) :=
  readP rayCode A (A.raw.pair p (A.raw.pair x (A.raw.pair r y)))

@[std_graph] theorem ray_std (p x r y : ℕ) :
    ray genuine p x r y ↔
      ∃ b, Ray (total Frame p).a x r y b :=
  evalP rayCode (p,x,r,y)

def starsFn (z : ℕ × ℕ × ℕ × ℕ) : Prop :=
  Ray (total Frame z.1).a z.2.1 z.2.2.1 z.2.2.2 true

theorem starsCode : Present starsFn := by
  unfold starsFn
  express

abbrev stars (A : World) (p x r y : A.N) :=
  readP starsCode A (A.raw.pair p (A.raw.pair x (A.raw.pair r y)))

@[std_graph] theorem stars_std (p x r y : ℕ) :
    stars genuine p x r y ↔
      Ray (total Frame p).a x r y true :=
  evalP starsCode (p,x,r,y)

def nextAtFn (z : ℕ × ℕ × ℕ × ℕ) : Prop :=
  NextHead (total Frame z.1).a z.2.1 z.2.2.1 z.2.2.2

theorem nextAtCode : Present nextAtFn := by
  unfold nextAtFn
  express

abbrev nextAt (A : World) (p r x y : A.N) :=
  readP nextAtCode A (A.raw.pair p (A.raw.pair r (A.raw.pair x y)))

@[std_graph] theorem nextAt_std (p r x y : ℕ) :
    nextAt genuine p r x y ↔
      NextHead (total Frame p).a r x y :=
  evalP nextAtCode (p,r,x,y)

def gapFn (z : ℕ × ℕ) : Prop :=
  ¬BoundLeft (total Frame z.1).a z.2

theorem gapCode : Present gapFn := by
  unfold gapFn
  express

abbrev gap (A : World) (p x : A.N) :=
  readP gapCode A (A.raw.pair p x)

@[std_graph] theorem gap_std (p x : ℕ) :
    gap genuine p x ↔
      ¬BoundLeft (total Frame p).a x :=
  evalP gapCode (p,x)


def subreadFn (z : ℕ × ℕ) : Prop :=
  encode (total Frame z.1) = z.1 ∧ encode (total Frame z.2) = z.2 ∧ (total Frame z.1).Subread (total Frame z.2)

theorem subreadCode : Present subreadFn := by
  unfold subreadFn
  express

abbrev subread (A : World) (p q : A.N) :=
  readP subreadCode A (A.raw.pair p q)

@[std_graph] theorem subread_std (p q : ℕ) :
    subread genuine p q ↔
      encode (total Frame p) = p ∧ encode (total Frame q) = q ∧ (total Frame p).Subread (total Frame q) :=
  evalP subreadCode (p,q)

def previousFn (z : ℕ × ℕ × ℕ) : Prop :=
  encode (total Frame z.1) = z.1 ∧ encode (total Frame z.2.1) = z.2.1 ∧ encode (total Event z.2.2) = z.2.2 ∧ (total Frame z.1).Previous (total Frame z.2.1) (total Event z.2.2)

theorem previousCode : Present previousFn := by
  unfold previousFn
  express

abbrev previous (A : World) (p q e : A.N) :=
  readP previousCode A (A.raw.pair p (A.raw.pair q e))

@[std_graph] theorem previous_std (p q e : ℕ) :
    previous genuine p q e ↔
      encode (total Frame p) = p ∧ encode (total Frame q) = q ∧ encode (total Event e) = e ∧ (total Frame p).Previous (total Frame q) (total Event e) :=
  evalP previousCode (p,q,e)

def hiddenFn (z : ℕ × ℕ × ℕ) : Prop :=
  encode (total Frame z.1) = z.1 ∧ encode (total Frame z.2.1) = z.2.1 ∧ (total Frame z.1).Hide (total Frame z.2.1) z.2.2

theorem hiddenCode : Present hiddenFn := by
  unfold hiddenFn
  express

abbrev hidden (A : World) (p q x : A.N) :=
  readP hiddenCode A (A.raw.pair p (A.raw.pair q x))

@[std_graph] theorem hidden_std (p q x : ℕ) :
    hidden genuine p q x ↔
      encode (total Frame p) = p ∧ encode (total Frame q) = q ∧ (total Frame p).Hide (total Frame q) x :=
  evalP hiddenCode (p,q,x)

def emptyEndFn (z : ℕ) : Prop :=
  (total Frame z).Blank

theorem emptyEndCode : Present emptyEndFn := by
  unfold emptyEndFn
  express

abbrev emptyEnd (A : World) (p : A.N) :=
  readP emptyEndCode A p

@[std_graph] theorem emptyEnd_std (p : ℕ) :
    emptyEnd genuine p ↔
      (total Frame p).Blank :=
  evalP emptyEndCode (p)

def bareFn (z : ℕ × ℕ) : Prop :=
  (total Frame z.1).Bare z.2

theorem bareCode : Present bareFn := by
  unfold bareFn
  express

abbrev bare (A : World) (p x : A.N) :=
  readP bareCode A (A.raw.pair p x)

@[std_graph] theorem bare_std (p x : ℕ) :
    bare genuine p x ↔
      (total Frame p).Bare x :=
  evalP bareCode (p,x)

def starEndFn (z : ℕ × ℕ) : Prop :=
  (total Frame z.1).Star z.2

theorem starEndCode : Present starEndFn := by
  unfold starEndFn
  express

abbrev starEnd (A : World) (p x : A.N) :=
  readP starEndCode A (A.raw.pair p x)

@[std_graph] theorem starEnd_std (p x : ℕ) :
    starEnd genuine p x ↔
      (total Frame p).Star x :=
  evalP starEndCode (p,x)

def blockFn (z : ℕ × ℕ) : Frame :=
  (total Frame z.1).block z.2

theorem blockCode : Primrec blockFn := by
  unfold blockFn
  express

abbrev block (A : World) (p x : A.N) :=
  readF blockCode A (A.raw.pair p x)

@[std_graph] theorem block_std (p x : ℕ) :
    block genuine p x =
      encode ((total Frame p).block x) :=
  evalF blockCode (p,x)

def stripFn (z : ℕ × ℕ) : Frame :=
  (total Frame z.1).dropStar z.2

theorem stripCode : Primrec stripFn := by
  unfold stripFn
  express

abbrev strip (A : World) (p x : A.N) :=
  readF stripCode A (A.raw.pair p x)

@[std_graph] theorem strip_std (p x : ℕ) :
    strip genuine p x =
      encode ((total Frame p).dropStar x) :=
  evalF stripCode (p,x)

def stubFn (z : ℕ × ℕ) : Frame :=
  (total Frame z.1).bareAt z.2

theorem stubCode : Primrec stubFn := by
  unfold stubFn
  express

abbrev stub (A : World) (p x : A.N) :=
  readF stubCode A (A.raw.pair p x)

@[std_graph] theorem stub_std (p x : ℕ) :
    stub genuine p x =
      encode ((total Frame p).bareAt x) :=
  evalF stubCode (p,x)

def priorToFn (z : ℕ × ℕ) : Frame :=
  (total Frame z.1).beforeAt z.2

theorem priorToCode : Primrec priorToFn := by
  unfold priorToFn
  express

abbrev priorTo (A : World) (p x : A.N) :=
  readF priorToCode A (A.raw.pair p x)

@[std_graph] theorem priorTo_std (p x : ℕ) :
    priorTo genuine p x =
      encode ((total Frame p).beforeAt x) :=
  evalF priorToCode (p,x)


def fitFn (z : ℕ × ℕ × ℕ × ℕ) : Prop :=
  encode (total Frame z.2.1) = z.2.1 ∧ encode (total Frame z.2.2.1) = z.2.2.1 ∧ encode (total Frame z.2.2.2) = z.2.2.2 ∧ (total Ticket z.1).fit (total Frame z.2.1) (total Frame z.2.2.1) (total Frame z.2.2.2)

theorem fitCode : Present fitFn := by
  unfold fitFn
  express

abbrev fit (A : World) (d p s q : A.N) :=
  readP fitCode A (A.raw.pair d (A.raw.pair p (A.raw.pair s q)))

@[std_graph] theorem fit_std (d p s q : ℕ) :
    fit genuine d p s q ↔
      encode (total Frame p) = p ∧ encode (total Frame s) = s ∧ encode (total Frame q) = q ∧ (total Ticket d).fit (total Frame p) (total Frame s) (total Frame q) :=
  evalP fitCode (d,p,s,q)

def staysFn (z : ℕ × ℕ × ℕ) : Prop :=
  (total Ticket z.1).kept (total Frame z.2.1) z.2.2

theorem staysCode : Present staysFn := by
  unfold staysFn
  express

abbrev stays (A : World) (d p x : A.N) :=
  readP staysCode A (A.raw.pair d (A.raw.pair p x))

@[std_graph] theorem stays_std (d p x : ℕ) :
    stays genuine d p x ↔
      (total Ticket d).kept (total Frame p) x :=
  evalP staysCode (d,p,x)

def takesFn (z : ℕ × ℕ × ℕ) : Prop :=
  (total Ticket z.1).src (total Frame z.2.1) z.2.2

theorem takesCode : Present takesFn := by
  unfold takesFn
  express

abbrev takes (A : World) (d p x : A.N) :=
  readP takesCode A (A.raw.pair d (A.raw.pair p x))

@[std_graph] theorem takes_std (d p x : ℕ) :
    takes genuine d p x ↔
      (total Ticket d).src (total Frame p) x :=
  evalP takesCode (d,p,x)

def getsFn (z : ℕ × ℕ × ℕ) : Prop :=
  (total Ticket z.1).dst (total Frame z.2.1) z.2.2

theorem getsCode : Present getsFn := by
  unfold getsFn
  express

abbrev gets (A : World) (d q x : A.N) :=
  readP getsCode A (A.raw.pair d (A.raw.pair q x))

@[std_graph] theorem gets_std (d q x : ℕ) :
    gets genuine d q x ↔
      (total Ticket d).dst (total Frame q) x :=
  evalP getsCode (d,q,x)

def oldTailFn (z : ℕ × ℕ × ℕ) : Prop :=
  (total Ticket z.1).old (total Frame z.2.1) (total Event z.2.2)

theorem oldTailCode : Present oldTailFn := by
  unfold oldTailFn
  express

abbrev oldTail (A : World) (d p e : A.N) :=
  readP oldTailCode A (A.raw.pair d (A.raw.pair p e))

@[std_graph] theorem oldTail_std (d p e : ℕ) :
    oldTail genuine d p e ↔
      (total Ticket d).old (total Frame p) (total Event e) :=
  evalP oldTailCode (d,p,e)

def newTailFn (z : ℕ × ℕ × ℕ) : Prop :=
  (total Ticket z.1).new (total Frame z.2.1) (total Event z.2.2)

theorem newTailCode : Present newTailFn := by
  unfold newTailFn
  express

abbrev newTail (A : World) (d q e : A.N) :=
  readP newTailCode A (A.raw.pair d (A.raw.pair q e))

@[std_graph] theorem newTail_std (d q e : ℕ) :
    newTail genuine d q e ↔
      (total Ticket d).new (total Frame q) (total Event e) :=
  evalP newTailCode (d,q,e)

def sendFn (z : ℕ × ℕ) : ℕ :=
  (total Ticket z.1).send z.2

theorem sendCode : Primrec sendFn := by
  unfold sendFn
  express

abbrev send (A : World) (d x : A.N) :=
  readF sendCode A (A.raw.pair d x)

@[std_graph] theorem send_std (d x : ℕ) :
    send genuine d x =
      (total Ticket d).send x :=
  evalNat sendCode (d,x)

def pushFn (z : ℕ × ℕ) : Event :=
  (total Ticket z.1).push (total Event z.2)

theorem pushCode : Primrec pushFn := by
  unfold pushFn
  express

abbrev push (A : World) (d e : A.N) :=
  readF pushCode A (A.raw.pair d e)

@[std_graph] theorem push_std (d e : ℕ) :
    push genuine d e =
      encode ((total Ticket d).push (total Event e)) :=
  evalF pushCode (d,e)

def pivotFn (z : ℕ) : ℕ :=
  (total Ticket z).i

theorem pivotCode : Primrec pivotFn := by
  unfold pivotFn
  express

abbrev pivot (A : World) (d : A.N) :=
  readF pivotCode A d

@[std_graph] theorem pivot_std (d : ℕ) :
    pivot genuine d =
      (total Ticket d).i :=
  evalNat pivotCode (d)

def sourceFn (z : ℕ) : ℕ :=
  (total Ticket z).r

theorem sourceCode : Primrec sourceFn := by
  unfold sourceFn
  express

abbrev source (A : World) (d : A.N) :=
  readF sourceCode A d

@[std_graph] theorem source_std (d : ℕ) :
    source genuine d =
      (total Ticket d).r :=
  evalNat sourceCode (d)

def leftCutFn (z : ℕ) : ℕ :=
  (total Ticket z).l

theorem leftCutCode : Primrec leftCutFn := by
  unfold leftCutFn
  express

abbrev leftCut (A : World) (d : A.N) :=
  readF leftCutCode A d

@[std_graph] theorem leftCut_std (d : ℕ) :
    leftCut genuine d =
      (total Ticket d).l :=
  evalNat leftCutCode (d)

def targetFn (z : ℕ) : ℕ :=
  (total Ticket z).t

theorem targetCode : Primrec targetFn := by
  unfold targetFn
  express

abbrev target (A : World) (d : A.N) :=
  readF targetCode A d

@[std_graph] theorem target_std (d : ℕ) :
    target genuine d =
      (total Ticket d).t :=
  evalNat targetCode (d)

def rightCutFn (z : ℕ) : ℕ :=
  (total Ticket z).m

theorem rightCutCode : Primrec rightCutFn := by
  unfold rightCutFn
  express

abbrev rightCut (A : World) (d : A.N) :=
  readF rightCutCode A d

@[std_graph] theorem rightCut_std (d : ℕ) :
    rightCut genuine d =
      (total Ticket d).m :=
  evalNat rightCutCode (d)

def postFn (z : ℕ) : Prop :=
  (total Ticket z).c = true

theorem postCode : Present postFn := by
  unfold postFn
  express

abbrev post (A : World) (d : A.N) :=
  readP postCode A d

@[std_graph] theorem post_std (d : ℕ) :
    post genuine d ↔
      (total Ticket d).c = true :=
  evalP postCode (d)


#print axioms fit_std

end
end BLBMS.Numeric
