import CppStd.Core

/-!
# [iostreams.threadsafety] Thread safety

Draft: `source/iostreams.tex`, lines 159–185. The concurrency vocabulary of
[intro.multithread] (threads, sequenced-before, synchronizes-with,
happens-before, data race) is not in `CppStd.Core`; a minimal model of it is
defined here and owned by [intro.multithread].
-/

namespace CppStd.Iostreams.Part01

/-- Read or write access to an object. -/
inductive AccessMode where
  | read
  | write
  deriving Repr, DecidableEq, Inhabited

/-- Kind of access, as needed by [iostream.objects.overview]/7: the formatted
and unformatted input and output functions of [istream] and [ostream]. -/
inductive AccessKind where
  | formattedInput
  | unformattedInput
  | formattedOutput
  | unformattedOutput
  | other
  deriving Repr, DecidableEq, Inhabited

/-- An access to an object by a thread. -/
structure Access (Thread Obj : Type) where
  /-- The thread performing the access. -/
  thread : Thread
  /-- The object accessed. -/
  object : Obj
  /-- Read or write. -/
  mode : AccessMode
  /-- Which kind of function performed the access. -/
  kind : AccessKind
  deriving Repr

/-- The accesses related to input/output functions. -/
def Access.isIOFunction (a : Access Thread Obj) : Bool :=
  match a.kind with
  | AccessKind.formattedInput | AccessKind.unformattedInput | AccessKind.formattedOutput
    | AccessKind.unformattedOutput => true
  | AccessKind.other => false

/-- Two accesses conflict: at least one is a write (to the same object). -/
def Access.conflict (a b : Access Thread Obj) : Prop :=
  a.mode = AccessMode.write ∨ b.mode = AccessMode.write

/-- A model of threads and their synchronization ([intro.multithread],
[intro.races]). -/
structure ThreadModel where
  /-- Threads. -/
  Thread : Type
  /-- Objects that can be accessed. -/
  Obj : Type
  /-- Sequenced-before within one thread ([intro.sequenced]). -/
  sb : Access Thread Obj → Access Thread Obj → Prop
  /-- Sequenced accesses are performed by the same thread. -/
  sb_same_thread : ∀ a b, sb a b → a.thread = b.thread
  /-- Synchronizes-with ([intro.multithread]/2), the sources named in
  [intro.multithread] and extended by [iostreams.threadsafety]/2. -/
  sw : Access Thread Obj → Access Thread Obj → Prop

/-- Happens-before ([intro.multithread]/7): the transitive closure of
sequenced-before and synchronizes-with. -/
inductive ThreadModel.HB (m : ThreadModel) : Access m.Thread m.Obj → Access m.Thread m.Obj → Prop
  | sb {a b} (h : m.sb a b) : m.HB a b
  | sw {a b} (h : m.sw a b) : m.HB a b
  | trans {a b c} (h₁ : m.HB a b) (h₂ : m.HB b c) : m.HB a c

/-- Happens-before is transitive and includes both generating relations. -/
theorem ThreadModel.HB.trans' (m : ThreadModel) {a b c} (h₁ : m.HB a b) (h₂ : m.HB b c) : m.HB a c :=
  .trans h₁ h₂

theorem ThreadModel.HB.sb' (m : ThreadModel) {a b} (h : m.sb a b) : m.HB a b := .sb h

theorem ThreadModel.HB.sw' (m : ThreadModel) {a b} (h : m.sw a b) : m.HB a b := .sw h

/-- A data race ([intro.races]/21): two conflicting accesses to the same
object by different threads that are not ordered by happens-before. -/
def ThreadModel.Race (m : ThreadModel) (a b : Access m.Thread m.Obj) : Prop :=
  a.object = b.object ∧ a.thread ≠ b.thread ∧ a.conflict b ∧ ¬ m.HB a b ∧ ¬ m.HB b a

/-- No access races with an access it is ordered with. -/
theorem ThreadModel.not_race_of_hb (m : ThreadModel) {a b} (h : m.HB a b) : ¬ m.Race a b := by
  unfold ThreadModel.Race
  rintro ⟨_, _, _, h', _⟩
  exact h' h

/-- A race is symmetric. -/
theorem ThreadModel.Race.symm {m : ThreadModel} {a b} (h : m.Race a b) : m.Race b a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₁.symm, fun e => h₂ e.symm, h₃.symm, h₅, h₄⟩

/-- An access never races with itself. -/
theorem ThreadModel.Race.irrefl {m : ThreadModel} {a} : ¬ m.Race a a := by
  intro h
  exact h.2.1 rfl

/-- Two conflicting accesses to the same object by different threads that
do not race are ordered by happens-before. -/
theorem ThreadModel.hb_or_hb_of_not_race (m : ThreadModel) {a b : Access m.Thread m.Obj}
    (hobj : a.object = b.object) (hthr : a.thread ≠ b.thread) (hc : a.conflict b)
    (h : ¬ m.Race a b) : m.HB a b ∨ m.HB b a := by
  by_cases h₁ : m.HB a b
  · exact Or.inl h₁
  by_cases h₂ : m.HB b a
  · exact Or.inr h₂
  · exact absurd ⟨hobj, hthr, hc, h₁, h₂⟩ h

/-- [iostreams.threadsafety]/1 (note): data races result in undefined
behavior ([intro.multithread]). The behavior class of a program with respect
to its accesses. -/
def RaceBehavior (hasRace : Bool) : BehaviorClass :=
  if hasRace then BehaviorClass.undefined else BehaviorClass.defined

theorem RaceBehavior_race : RaceBehavior true = BehaviorClass.undefined := by
  simp [RaceBehavior]

theorem RaceBehavior_noRace : RaceBehavior false = BehaviorClass.defined := by
  simp [RaceBehavior]

/-- A program with a data race has undefined behavior. -/
theorem RaceBehavior.of_race {m : ThreadModel} {a b : Access m.Thread m.Obj} (_h : m.Race a b) :
    RaceBehavior true = BehaviorClass.undefined := RaceBehavior_race

/-- [iostreams.threadsafety]/1: concurrent access to a stream object, stream
buffer object, or C library stream by multiple threads *may* result in a data
race unless otherwise specified. The "unless otherwise specified" exceptions
are collected in a specification: a pair of accesses that is protected by
some other rule is guaranteed not to race. -/
structure NoRaceGuarantee (m : ThreadModel) where
  /-- Pairs of accesses covered by an explicit rule (e.g. [iostream.objects.overview]/7). -/
  isProtected : Access m.Thread m.Obj → Access m.Thread m.Obj → Prop
  /-- Protected pairs do not race. -/
  noRace : ∀ a b, isProtected a b → ¬ m.Race a b

/-- [iostreams.threadsafety]/2: if one thread makes a library call *a* that
writes a value to a stream and, as a result, another thread reads this value
from the stream through a library call *b* such that this does not result in
a data race, then *a*'s write synchronizes with *b*'s read. -/
structure LibrarySyncRule (m : ThreadModel) where
  /-- *a*: a library call writing a value to a stream. -/
  isLibraryWrite : Access m.Thread m.Obj → Prop
  /-- *b*: a library call reading a value from a stream. -/
  isLibraryRead : Access m.Thread m.Obj → Prop
  /-- The value read by the second access is the value written by the first. -/
  resultsFrom : Access m.Thread m.Obj → Access m.Thread m.Obj → Prop
  /-- The synchronizes-with edge guaranteed by the paragraph. -/
  library_sync : ∀ a b, isLibraryWrite a → isLibraryRead b → a.object = b.object →
    resultsFrom b a → ¬ m.Race a b → m.sw a b

variable {m : ThreadModel} (rule : LibrarySyncRule m)

/-- Under the rule, the write *a* happens before the read *b*. -/
theorem LibrarySyncRule.hb_of_library {a b : Access m.Thread m.Obj}
    (ha : rule.isLibraryWrite a) (hb : rule.isLibraryRead b) (ho : a.object = b.object)
    (hr : rule.resultsFrom b a) (hn : ¬ m.Race a b) : m.HB a b :=
  .sw (rule.library_sync a b ha hb ho hr hn)

/-- The value written by *a* is visible to every access sequenced after the
read *b* in *b*'s thread: those accesses also happen after *a*. -/
theorem LibrarySyncRule.visible_after_read {a b c : Access m.Thread m.Obj}
    (ha : rule.isLibraryWrite a) (hb : rule.isLibraryRead b) (ho : a.object = b.object)
    (hr : rule.resultsFrom b a) (hn : ¬ m.Race a b) (hseq : m.sb b c) : m.HB a c :=
  (rule.hb_of_library ha hb ho hr hn).trans (.sb hseq)

/-- Consequently such a later access does not race with *a*. -/
theorem LibrarySyncRule.noRace_after_read {a b c : Access m.Thread m.Obj}
    (ha : rule.isLibraryWrite a) (hb : rule.isLibraryRead b) (ho : a.object = b.object)
    (hr : rule.resultsFrom b a) (hn : ¬ m.Race a b) (hseq : m.sb b c) : ¬ m.Race a c :=
  m.not_race_of_hb (rule.visible_after_read ha hb ho hr hn hseq)

/-- [iostream.objects.overview]/7: the protected pairs for a synchronized
standard iostream object: accesses through its formatted and unformatted
input and output functions. -/
def IOFunctionPairs (m : ThreadModel) (isStandardSynchronized : m.Obj → Prop) :
    Access m.Thread m.Obj → Access m.Thread m.Obj → Prop :=
  fun a b => isStandardSynchronized a.object ∧ a.object = b.object ∧
    a.isIOFunction = true ∧ b.isIOFunction = true

/-- [iostream.objects.overview]/7: concurrent access to a synchronized
standard iostream object's formatted and unformatted input and output
functions by multiple threads does not result in a data race. -/
structure StandardIOConcurrency (m : ThreadModel) where
  /-- Synchronized standard iostream objects ([ios.members.static]). -/
  isStandardSynchronized : m.Obj → Prop
  /-- The guarantee. -/
  noRace : NoRaceGuarantee m
  protected_is_io : ∀ a b, noRace.isProtected a b → IOFunctionPairs m isStandardSynchronized a b
  io_is_protected : ∀ a b, IOFunctionPairs m isStandardSynchronized a b → noRace.isProtected a b

/-- Two accesses through the I/O functions of the same synchronized standard
iostream object never race. -/
theorem StandardIOConcurrency.no_race (m : ThreadModel) {c : StandardIOConcurrency m} {a b : Access m.Thread m.Obj}
    (hs : c.isStandardSynchronized a.object) (ho : a.object = b.object)
    (ha : a.isIOFunction = true) (hb : b.isIOFunction = true) : ¬ m.Race a b :=
  c.noRace.noRace a b (c.io_is_protected a b ⟨hs, ho, ha, hb⟩)

/-- Hence the behavior with respect to such accesses is defined. -/
theorem StandardIOConcurrency.defined (m : ThreadModel) {c : StandardIOConcurrency m}
    {a b : Access m.Thread m.Obj} (hs : c.isStandardSynchronized a.object)
    (ho : a.object = b.object) (ha : a.isIOFunction = true) (hb : b.isIOFunction = true) :
    ¬ ∃ a' b' : Access m.Thread m.Obj, a' = a ∧ b' = b ∧ m.Race a' b' := by
  rintro ⟨_, _, rfl, rfl, h⟩
  exact c.no_race m hs ho ha hb h

/-- [iostream.objects.overview]/7 (note): unsynchronized concurrent use
of these objects and streams by multiple threads can result in interleaved
characters. `Interleave2 a b out` says that `out` interleaves the characters
of `a` and `b` (neither consuming nor duplicating a character). -/
inductive Interleave2 (α : Type) : List α → List α → List α → Prop where
  /-- Both streams are exhausted. -/
  | nil : Interleave2 α [] [] []
  /-- The next output character comes from the first stream. -/
  | left {c : α} {a' b out : List α} : Interleave2 α a' b out → Interleave2 α (c :: a') b (c :: out)
  /-- The next output character comes from the second stream. -/
  | right {c : α} {a b' out : List α} : Interleave2 α a b' out → Interleave2 α a (c :: b') (c :: out)

/-- An interleaving contains exactly the characters of both streams. -/
theorem Interleave2.length_eq {α : Type} {a b out : List α} (h : Interleave2 α a b out) :
    out.length = a.length + b.length := by
  induction h with
  | nil => rfl
  | left _ ih => simp [ih]; omega
  | right _ ih => simp [ih]; omega

/-- Every interleaving of exhausted streams is empty. -/
theorem Interleave2.nil_of_nil {α : Type} {out : List α} (h : Interleave2 α [] [] out) : out = [] := by
  cases h with
  | nil => rfl

/-- [iostream.objects.overview]/7 (note): the output of two unsynchronized
threads writing `"ab"` and `"cd"` can be interleaved as `"acbd"`. -/
example : Interleave2 Char ['a', 'b'] ['c', 'd'] ['a', 'c', 'b', 'd'] :=
  .left (.right (.left (.right .nil)))

/-- ... and also in the non-interleaved order. -/
example : Interleave2 Char ['a', 'b'] ['c', 'd'] ['a', 'b', 'c', 'd'] :=
  .left (.left (.right (.right .nil)))

end CppStd.Iostreams.Part01
