import CppStd.Ub.Part01.Common

/-!
# Shared model for Annex [ub], part 2

Construction phases of class objects, floating-point values, the enumeration
value range, allocation results, expression evaluation (sequencing) and
coroutine states, each used by several entries of the annex.
-/

namespace CppStd.Ub.Part01

/-! ## Construction and destruction phases ([class.cdtor], [class.base.init]) -/

/-- Phase of construction or destruction of an object of class type `x`, as
seen by the rules on calling member functions, forming pointers to members and
converting to base class pointers while `x` is under construction or
destruction. -/
inductive Phase where
  /-- Construction has not begun. -/
  | notStarted
  /-- Base class mem-initializers are being evaluated. -/
  | constructingBases
  /-- All base class mem-initializers have completed; members are initialized
  and the constructor body runs. -/
  | constructingMembers
  /-- Construction is complete and destruction has not begun. -/
  | constructed
  /-- The destructor body runs; members and bases still exist. -/
  | destructorBody
  /-- Base classes have been destroyed. -/
  | destroyed
  deriving Repr, DecidableEq, Inhabited

namespace Phase

/-- Construction of the object has started. -/
def constructionStarted : Phase → Bool
  | .notStarted => false
  | _ => true

/-- Destruction of the object has finished. -/
def destructionFinished : Phase → Bool
  | .destroyed => true
  | _ => false

/-- All base class mem-initializers have completed and base classes have not
yet been destroyed: a member function may be called ([class.base.init]/9,
[class.cdtor]). -/
def basesReady : Phase → Bool
  | .constructingMembers | .constructed | .destructorBody => true
  | _ => false

/-- Members and bases exist and construction has started: a pointer to a
direct member may be formed and used ([class.cdtor]/5). -/
def membersAlive : Phase → Bool
  | .constructingMembers | .constructed | .destructorBody => true
  | _ => false

end Phase

/-- An object together with the phase of its complete object. -/
structure ConstructedObject where
  /-- The object. -/
  obj : Object
  /-- Phase of the object (or of its complete object). -/
  phase : Phase
  deriving Inhabited

/-! ## Floating-point values ([basic.fundamental], [conv.fpint]) -/

/-- An abstract floating-point type: finite values of magnitude at most
`maxFinite / 2^maxExp`... represented as the bound on `|num|` in units of the
least significant position, and whether infinities are represented. -/
structure FPType where
  /-- Largest finite magnitude, as an integer multiple of the type's quantum. -/
  maxFinite : Nat
  /-- Whether the type has representations for infinity. -/
  hasInf : Bool
  deriving Repr, DecidableEq, Inhabited

/-- An abstract floating-point value: `fin num e` denotes `num / 2^e`. -/
inductive FPVal where
  /-- A finite value `num / 2^e`. -/
  | fin (num : Int) (e : Nat)
  /-- Positive infinity. -/
  | inf
  /-- Negative infinity. -/
  | ninf
  /-- Not a number. -/
  | nan
  deriving Repr, DecidableEq, Inhabited

namespace FPVal

/-- The magnitude numerator: `|num|` for finite values. -/
def magnitude (v : FPVal) : Nat :=
  match v with
  | fin n _ => n.natAbs
  | _ => 0

/-- The binary exponent of the quantum. -/
def exp (v : FPVal) : Nat :=
  match v with
  | fin _ e => e
  | _ => 0

/-- Whether a finite value lies within the range of `t`. -/
def inRange (t : FPType) (v : FPVal) : Bool :=
  match v with
  | fin n e => n.natAbs ≤ t.maxFinite * 2 ^ e
  | _ => t.hasInf

/-- The value truncated toward zero ([conv.fpint]): an integer. Infinities and
NaNs have no truncated value. -/
def trunc? : FPVal → Option Int
  | fin n e => some (n / (2 ^ e : Int))
  | _ => none

/-- Whether the conversion of `v` to the integer type `t` (width `w`) has
undefined behavior: the truncated value is not representable. -/
def fpToIntUndefined (I : Implementation) (t : Fundamental) (v : FPVal) : Bool :=
  match v.trunc? with
  | none => true
  | some n => !(I.representable t n)

/-- Whether an integer value is representable in the floating-point type `t`. -/
def intInFPRange (t : FPType) (n : Int) : Bool := n.natAbs ≤ t.maxFinite || t.hasInf

end FPVal

/-! ## Enumeration values ([dcl.enum]/8) -/

/-- Whether `v` is representable by an unsigned integer type of width `m`. -/
def inUnsignedWidth (m : Nat) (v : Int) : Bool := 0 ≤ v && v < (2 ^ m : Int)

/-- Whether `v` is representable by a signed integer type of width `m`
(two's complement). -/
def inSignedWidth (m : Nat) (v : Int) : Bool :=
  -((2 : Int) ^ (m - 1)) ≤ v && v < (2 : Int) ^ (m - 1)

/-- Whether every enumerator value fits in a hypothetical integer type of width
`m` whose signedness is that of the enumeration. -/
def enumFits (signed : Bool) (m : Nat) (values : List Int) : Bool :=
  values.all fun v => if signed then inSignedWidth m v else inUnsignedWidth m v

/-- The minimal width `M ≥ start` of the hypothetical integer type that can
represent all enumerator values ([dcl.enum]/8), searched with the given fuel. -/
def enumWidthAux (signed : Bool) (values : List Int) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 => if enumFits signed start values then start else enumWidthAux signed values (start + 1) fuel

/-- Fuel for the width search: one more than the bit length of the largest
magnitude. -/
def enumFuel (values : List Int) : Nat :=
  ((values.map (·.natAbs)).foldl Nat.max 0).log2 + 3

/-- The minimal width of the enumeration's hypothetical integer type. -/
def enumWidth (signed : Bool) (values : List Int) : Nat := enumWidthAux signed values 1 (enumFuel values)

/-- The search finds a fitting width provided some width within the fuel fits. -/
theorem enumWidth_spec (signed : Bool) (values : List Int) (start fuel k : Nat)
    (hk : start ≤ k ∧ k ≤ start + fuel ∧ enumFits signed k values = true) :
    enumFits signed (enumWidthAux signed values start fuel) values = true := by
  induction fuel generalizing start with
  | zero =>
    simp only [enumWidthAux]
    have h : k = start := by omega
    subst h
    exact hk.2.2
  | succ fuel ih =>
    simp only [enumWidthAux]
    split
    · assumption
    · rename_i hnf
      have hk' : k ≠ start := fun h => hnf (h ▸ hk.2.2)
      exact ih (start + 1) ⟨by omega, by omega, hk.2.2⟩

theorem enumWidth_pos (signed : Bool) (values : List Int) (start fuel : Nat) :
    0 < start → 0 < enumWidthAux signed values start fuel := by
  intro h0
  induction fuel generalizing start with
  | zero => exact h0
  | succ fuel ih =>
    simp only [enumWidthAux]
    split
    · omega
    · exact ih (start + 1) (by omega)

theorem enumWidth_le (signed : Bool) (values : List Int) (start fuel : Nat) :
    start ≤ enumWidthAux signed values start fuel := by
  induction fuel generalizing start with
  | zero => simp [enumWidthAux]
  | succ fuel ih =>
    simp only [enumWidthAux]
    split
    · omega
    · exact Nat.le_trans (Nat.le_succ start) (ih (start + 1))

/-- The range of values of an enumeration without fixed underlying type: the
values representable by the hypothetical integer type of minimal width. -/
def inEnumRange (signed : Bool) (values : List Int) (v : Int) : Bool :=
  let m := enumWidth signed values
  if signed then inSignedWidth m v else inUnsignedWidth m v

/-- If the enumeration is signed (has a negative enumerator) then the first
enumerator values list decides signedness. -/
def enumIsSigned (values : List Int) : Bool := values.any (fun v => v < 0)

/-! ## Allocation ([basic.stc.dynamic.allocation]) -/

/-- The result of an allocation function: the storage obtained, if any. -/
def AllocResult := Option Region

/-- Whether an allocation function's behavior satisfies the constraints of
[basic.stc.dynamic.allocation]/2–3 on returning: a non-null pointer to storage
of at least the requested size, suitably aligned. -/
def allocationSatisfies (req : Nat) (align : Nat) (res : AllocResult) : Bool :=
  match res with
  | none => false
  | some r => req ≤ r.size ∧ (align ≤ 1 || r.addr % align == 0)

/-! ## Expression evaluation and sequencing ([intro.execution]) -/

/-- Kinds of evaluations that may conflict on a memory location. -/
inductive ActionKind where
  /-- A side effect on a memory location. -/
  | sideEffect
  /-- A value computation using the value of an object. -/
  | valueComputation
  deriving Repr, DecidableEq, Inhabited

/-- An evaluation: a side effect or value computation on a memory location. -/
structure Action where
  /-- Identity. -/
  id : Nat
  /-- The memory location. -/
  loc : Nat
  /-- Kind. -/
  kind : ActionKind
  deriving Repr, DecidableEq, Inhabited

/-- The evaluations of an expression, with "sequenced before" and "potentially
concurrent" relations given by the draft's rules. -/
structure Evaluation where
  /-- The evaluations. -/
  actions : List Action
  /-- Pairs `(a, b)` with `a` sequenced before `b`. -/
  sequencedBefore : List (Nat × Nat)
  /-- Pairs `(a, b)` that are potentially concurrent. -/
  potentiallyConcurrent : List (Nat × Nat)
  deriving Repr, Inhabited

/-- `a` is sequenced before `b`. -/
def Evaluation.sb (e : Evaluation) (a b : Nat) : Bool := (a, b) ∈ e.sequencedBefore

/-- Two evaluations conflict: both are side effects on the same location, or
one is a side effect and the other a value computation using an object in the
same memory location. -/
def Action.conflict (a b : Action) : Bool :=
  a.loc == b.loc ∧ (a.kind == .sideEffect ∨ b.kind == .sideEffect)

/-- [intro.execution]/12: a side effect is unsequenced relative to another
evaluation when neither is sequenced before the other and they are not
potentially concurrent. -/
def Evaluation.unsequenced (e : Evaluation) (a b : Action) : Bool :=
  !(e.sb a.id b.id) ∧ !(e.sb b.id a.id) ∧ !((a.id, b.id) ∈ e.potentiallyConcurrent)

/-- The evaluations of `e` contain the unsequenced modification of
[intro.execution]/12. -/
def Evaluation.hasUnsequencedModification (e : Evaluation) : Bool :=
  e.actions.any fun a =>
    e.actions.any fun b =>
      a.id != b.id ∧ (a.kind == .sideEffect ∨ b.kind == .sideEffect) ∧ a.conflict b ∧
        e.unsequenced a b

/-! ## Data races ([intro.races]) -/

/-- An action in the sense of [intro.multithread]: a memory access. -/
structure MemAccess where
  /-- Identity. -/
  id : Nat
  /-- Memory location. -/
  loc : Nat
  /-- Atomic access. -/
  atomic : Bool
  /-- Modifies the location. -/
  writes : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A set of potentially concurrent accesses with a happens-before relation. -/
structure Execution where
  /-- The potentially concurrent accesses. -/
  accesses : List MemAccess
  /-- Pairs `(a, b)` with `a` happens before `b`. -/
  happensBefore : List (Nat × Nat)
  /-- Pairs that are subject to the signal-handler exception ([intro.races]/1). -/
  signalHandlerPairs : List (Nat × Nat)
  deriving Repr, Inhabited

/-- Two accesses conflict ([intro.races]/1): one modifies the location and the
other reads or modifies it. -/
def MemAccess.conflict (a b : MemAccess) : Bool :=
  a.loc == b.loc ∧ (a.writes || b.writes)

/-- The execution contains a data race. -/
def Execution.hasDataRace (x : Execution) : Bool :=
  x.accesses.any fun a =>
    x.accesses.any fun b =>
      a.id != b.id ∧ a.conflict b ∧ (!a.atomic || !b.atomic) ∧
        !((a.id, b.id) ∈ x.happensBefore) ∧ !((b.id, a.id) ∈ x.happensBefore) ∧
        !((a.id, b.id) ∈ x.signalHandlerPairs)

/-! ## Coroutines ([dcl.fct.def.coroutine]) -/

/-- State of a coroutine instance. -/
inductive CoroutineState where
  /-- Suspended at a suspension point. -/
  | suspended
  /-- Running. -/
  | running
  /-- Execution has finished. -/
  | finished
  deriving Repr, DecidableEq, Inhabited

/-- Operations on a coroutine handle ([dcl.fct.def.coroutine]). -/
inductive CoroutineOp where
  /-- `resume()` ([dcl.fct.def.coroutine.res]). -/
  | resume
  /-- `destroy()` ([dcl.fct.def.coroutine.destroy]). -/
  | destroy
  deriving Repr, DecidableEq, Inhabited

/-- Invoking `resume` or `destroy` is defined only on a suspended coroutine. -/
def coroutineOpDefined (s : CoroutineState) : Bool := s == .suspended

/-! ## Thread progress ([intro.progress]) -/

/-- Whether a loop is an infinite loop ([intro.progress]/1): its condition
eventually holds forever. -/
structure Loop where
  /-- For each iteration index, whether the condition held. -/
  cond : Nat → Bool
  /-- The condition is a constant expression ([intro.constant.expression]). -/
  isConstant : Bool

/-- The loop makes progress forever: the condition holds at some iteration. -/
def Loop.terminates (l : Loop) : Prop := ∃ n, l.cond n = false

/-- [intro.progress]/1 (forward progress): the implementation may assume the
loop terminates, or has a side effect; we model the side-effect-free case. -/
def Loop.noSideEffects : Loop → Bool := fun _ => true

end CppStd.Ub.Part01
