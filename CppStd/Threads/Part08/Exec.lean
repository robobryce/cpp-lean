import CppStd.Core

/-!
# Execution model for [saferecl]

The safe-reclamation machinery is specified in terms of the execution model of
[intro.execution] and [intro.races]: evaluations, "sequenced before",
"synchronizes with", "happens before", "strongly happens before", the
modification order of atomic objects, and data races. None of these live in
`CppStd.Core`, so this file gives the minimal vocabulary that the rest of the
unit needs. An execution is a structure whose fields are the relations together
with the closure properties that [intro.races] forces on them; concrete
executions used in checks instantiate it.

Relations are `Bool`-valued so that the checks at the end of the unit can
`decide` them.
-/

namespace CppStd.Threads.Part08

/-- An evaluation ([intro.execution]/6) of a program execution, identified
abstractly. -/
abbrev Eval := Nat

/-- A thread of execution ([intro.thread]). -/
abbrev ThreadId := Nat

/-- A memory location ([intro.memory])/atomic object ([intro.races]/5). -/
abbrev MemLoc := Nat

/-- The temporal structure of one execution. Every field except the relations
is a property the draft forces on them. -/
structure Execution where
  /-- The thread performing an evaluation. -/
  thread : Eval → ThreadId
  /-- Whether an evaluation is performed by a signal handler and by which
  handler invocation ([intro.races]/?). -/
  signalHandler : Eval → Option Nat
  /-- `A` is sequenced before `B` ([intro.seq]). -/
  sb : Eval → Eval → Bool
  /-- `A` synchronizes with `B` ([intro.races]). -/
  sw : Eval → Eval → Bool
  /-- `A` happens before `B` ([intro.races]): the transitive closure of
  "sequenced before" and "synchronizes with"; given as a relation containing
  both and transitive. -/
  hb : Eval → Eval → Bool
  /-- `A` strongly happens before `B` ([intro.races]). -/
  shb : Eval → Eval → Bool
  /-- The memory location an evaluation reads or modifies, if any. -/
  loc : Eval → Option MemLoc
  /-- Whether an evaluation modifies its location ([intro.races]: a side
  effect). -/
  modifies : Eval → Bool
  /-- Whether an evaluation is an atomic operation ([atomics.general]). -/
  isAtomic : Eval → Bool
  /-- `X` is modification-ordered before `Y`: the modification order of an
  atomic object `M` is a total order on the side effects modifying `M`
  ([intro.races]/?). -/
  mo : Eval → Eval → Bool
  /-- The modification an atomic load observes ([intro.races]: "the value of
  an atomic object ... is the value stored by some unspecified side effect"). -/
  observes : Eval → Option Eval
  /-- Sequenced before is irreflexive and transitive ([intro.execution]/?). -/
  sb_irrefl : ∀ a, sb a a = false
  sb_trans : ∀ a b c, sb a b → sb b c → sb a c
  /-- Happens before contains sequenced before and synchronizes with, is
  irreflexive and transitive ([intro.races]). -/
  sb_hb : ∀ a b, sb a b → hb a b
  sw_hb : ∀ a b, sw a b → hb a b
  hb_irrefl : ∀ a, hb a a = false
  hb_trans : ∀ a b c, hb a b → hb b c → hb a c
  /-- Strongly happens before contains sequenced before, is transitive and
  implies happens before ([intro.races]). -/
  sb_shb : ∀ a b, sb a b → shb a b
  shb_irrefl : ∀ a, shb a a = false
  shb_trans : ∀ a b c, shb a b → shb b c → shb a c
  shb_hb : ∀ a b, shb a b → hb a b
  /-- Modification order is a strict total order among the modifications of
  one atomic object. -/
  mo_sameLoc : ∀ a b, mo a b → loc a = loc b
  mo_irrefl : ∀ a, mo a a = false
  mo_trans : ∀ a b c, mo a b → mo b c → mo a c
  mo_total : ∀ a b, loc a = loc b → a ≠ b → modifies a → modifies b →
    mo a b ∨ mo b a
  /-- A load only observes a modification of the location it reads. -/
  observes_loc : ∀ a b, observes a = some b → loc a = loc b ∧ modifies b = true

namespace Execution
variable (x : Execution)

/-- [intro.races]/?: two actions are potentially concurrent if they are
performed by different threads, or they are unsequenced, at least one is
performed by a signal handler, and they are not both performed by the same
signal handler invocation. -/
def PotentiallyConcurrent (a b : Eval) : Prop :=
  x.thread a ≠ x.thread b ∨
    (x.sb a b = false ∧ x.sb b a = false ∧
      (x.signalHandler a ≠ none ∨ x.signalHandler b ≠ none) ∧
      ¬ (x.signalHandler a ≠ none ∧ x.signalHandler a = x.signalHandler b))

/-- [intro.races]: two actions are conflicting if one modifies a memory
location and the other performs a read or a write to the same location. -/
def Conflicting (a b : Eval) : Prop :=
  ∃ m, x.loc a = some m ∧ x.loc b = some m ∧ (x.modifies a ∨ x.modifies b)

/-- [intro.races]: a data race is two potentially concurrent conflicting
actions, at least one non-atomic, neither happening before the other. -/
def DataRace (a b : Eval) : Prop :=
  x.PotentiallyConcurrent a b ∧ x.Conflicting a b ∧
    (x.isAtomic a = false ∨ x.isAtomic b = false) ∧
    x.hb a b = false ∧ x.hb b a = false

/-- A set of evaluations (given by a predicate) "does not introduce a data
race involving" an object: no data race between two of them, nor between one
of them and any other evaluation. Used for the *Remarks* of `lock` and
`unlock`. -/
def NoDataRaceInvolving (ops : Eval → Bool) (m : MemLoc) : Prop :=
  ∀ a b, ops a → x.loc a = some m → ¬ x.DataRace a b

/-- `A` happens before `B`, as a `Prop`. -/
def HappensBefore (a b : Eval) : Prop := x.hb a b = true
/-- `A` strongly happens before `B`. -/
def StronglyHappensBefore (a b : Eval) : Prop := x.shb a b = true
/-- `A` is sequenced before `B`. -/
def SequencedBefore (a b : Eval) : Prop := x.sb a b = true

theorem strongly_happens_happens {a b : Eval} (h : x.StronglyHappensBefore a b) :
    x.HappensBefore a b := x.shb_hb a b h

theorem happens_trans {a b c : Eval} (h₁ : x.HappensBefore a b) (h₂ : x.HappensBefore b c) :
    x.HappensBefore a c := x.hb_trans a b c h₁ h₂

theorem strongly_happens_trans {a b c : Eval} (h₁ : x.StronglyHappensBefore a b)
    (h₂ : x.StronglyHappensBefore b c) : x.StronglyHappensBefore a c :=
  x.shb_trans a b c h₁ h₂

end Execution

end CppStd.Threads.Part08
