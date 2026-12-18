import CppStd.Diagnostics.Part01.BasicStacktrace

/-!
# Introductory paragraphs, notes and recommended practices

Content for paragraphs that state the scope of a subclause, the data an
introduction gives, a note or a recommended practice: [diagnostics.general]/1,
[syserr.general]/1 and the recommended practice of /2, [stacktrace.general]/1,3,
the note in [stacktrace.entry.query]/1, [stacktrace.basic.overview]/1,
[stacktrace.basic.obs]/1 and the recommended practice of
[stacktrace.basic.nonmem]/3. Requirement tables owned by other clauses
([container.reqmts], [iterator.concept.random.access],
[random.access.iterators]) are given minimal local definitions.
-/

namespace CppStd.Diagnostics.Part01

/-! ## [diagnostics.general]/1: what the Clause describes -/

/-- [diagnostics.general]/1-2: the kinds of exceptional condition the
components of this Clause are for, as paragraph 2 lists them: "reporting
several kinds of exceptional conditions" (`reportExceptionalConditions`,
`<stdexcept>`), "documenting program assertions" (`documentAssertions`,
`<cassert>`), "a global variable for error number codes"
(`errorNumberVariable`, `<cerrno>`), "obtaining stacktraces"
(`obtainStacktraces`, `<stacktrace>`) and the system error support of the
table (`systemErrorSupport`, `<system_error>`). -/
inductive Purpose where
  /-- `std.exceptions`: reporting several kinds of exceptional conditions -/
  | reportExceptionalConditions
  /-- `assertions`: documenting program assertions -/
  | documentAssertions
  /-- `errno`: a global variable for error number codes -/
  | errorNumberVariable
  /-- `syserr`: system error support -/
  | systemErrorSupport
  /-- `stacktrace`: obtaining stacktraces -/
  | obtainStacktraces
  deriving Repr, DecidableEq

/-- [diagnostics.general]/1-2: the purpose of each component the Clause
describes. The debugging support listed in the table belongs to Clause
[debugging] and has no purpose stated in this Clause. -/
def Purpose.ofHeader : Header → Option Purpose
  | .stdexcept => some .reportExceptionalConditions
  | .cassert => some .documentAssertions
  | .cerrno => some .errorNumberVariable
  | .systemError => some .systemErrorSupport
  | .stacktrace => some .obtainStacktraces
  | .debugging => none

/-- [diagnostics.general]/1: a component of this Clause is one whose
header is listed in the summary table of paragraph 2. -/
def DiagnosticsLibrary.describes (h : Header) : Prop := h ∈ summaryTable.map (·.header)

/-- [diagnostics.general]/1-2: the components the Clause describes are the
rows of the summary table; each one named in the prose of paragraph 2 has
a stated purpose, and only the debugging support of the table has none in
this Clause. -/
theorem DiagnosticsLibrary.describes_iff_hasPurpose (h : Header) :
    DiagnosticsLibrary.describes h ↔ h = .debugging ∨ (Purpose.ofHeader h).isSome := by
  unfold DiagnosticsLibrary.describes
  cases h <;> simp [summaryTable, Purpose.ofHeader]

/-- [diagnostics.general]/1: the uses the Clause's components may be put
to: detecting error conditions, and reporting them. -/
inductive Use where
  /-- detect an error condition -/
  | detect
  /-- report an error condition -/
  | report
  deriving Repr, DecidableEq

/-- [diagnostics.general]/1: which of the two uses each component
supports. Exception classes, the error number variable, system error support
and stacktraces report error conditions detected by the program or by the
implementation; assertions detect and report violations of program
assertions; debugging support detects and reports program state. -/
def Use.ofHeader : Header → List Use
  | .stdexcept => [.report]
  | .cassert => [.detect, .report]
  | .cerrno => [.report]
  | .systemError => [.report]
  | .stacktrace => [.report]
  | .debugging => [.detect, .report]

/-- [diagnostics.general]/1: every component of the Clause may be used to
report error conditions. -/
theorem Use.ofHeader_report (h : Header) : Use.report ∈ Use.ofHeader h := by
  cases h <;> decide

/-- [diagnostics.general]/1: every purpose stated in paragraph 2 belongs
to exactly one described component. -/
theorem Purpose.ofHeader_injective {h₁ h₂ : Header} {p : Purpose}
    (h : Purpose.ofHeader h₁ = some p ∧ Purpose.ofHeader h₂ = some p) : h₁ = h₂ := by
  cases h₁ <;> cases h₂ <;> cases p <;> simp [Purpose.ofHeader] at h ⊢

/-! ## [syserr.general]/1: what [syserr] describes -/

/-- [syserr.general]/1: the origins of the error conditions that the
components of [syserr] report: the operating system, or other low-level
application program interfaces. -/
inductive ErrorOrigin where
  /-- errors of the operating system -/
  | operatingSystem
  /-- errors of other low-level application program interfaces -/
  | lowLevelApi
  deriving Repr, DecidableEq

/-- [syserr.general]/1: the users that may use the components: the
standard library itself and C++ programs ("may": use is permitted, not
required). -/
inductive SysErrUser where
  /-- the standard library -/
  | standardLibrary
  /-- a C++ program -/
  | cppProgram
  deriving Repr, DecidableEq

/-- [system.error.syn]: the components of `<system_error>`. -/
inductive SysErrComponent where
  /-- `error_category` -/
  | errorCategory
  /-- `error_code` -/
  | errorCode
  /-- `error_condition` -/
  | errorCondition
  /-- `system_error` -/
  | systemError
  deriving Repr, DecidableEq

/-- [syserr.general]/1: the `error_category` through which error
conditions originating from a given source are reported: the category
object that defines the values and messages for that origin
([syserr.errcat.overview]). -/
structure ErrorOrigins where
  /-- the category of the errors of each origin -/
  categoryOf : ErrorOrigin → CatAddr
  /-- different origins are reported through different categories, so
  that an `error_code` identifies its origin -/
  categoryOf_injective : ∀ o₁ o₂, categoryOf o₁ = categoryOf o₂ → o₁ = o₂

/-- [syserr.general]/1: an `error_code` reports an error condition
originating from `o` when its category is the category of that origin;
`ev` is the error value. -/
def ErrorOrigins.codeReports (O : ErrorOrigins) (o : ErrorOrigin) (ev : Int) : ErrorCode :=
  ⟨ev, O.categoryOf o⟩

/-- [syserr.general]/1: an `error_code` carries the error value and the
category identifying the origin of an error condition. -/
def ErrorOrigins.originOfCode (O : ErrorOrigins) (ec : ErrorCode) : Option ErrorOrigin :=
  if O.categoryOf .operatingSystem = ec.cat then some .operatingSystem
  else if O.categoryOf .lowLevelApi = ec.cat then some .lowLevelApi else none

/-- [syserr.general]/1: the two origins have different categories. -/
theorem ErrorOrigins.categoryOf_ne (O : ErrorOrigins) :
    O.categoryOf .operatingSystem ≠ O.categoryOf .lowLevelApi := fun h =>
  absurd (O.categoryOf_injective _ _ h) (by simp)

/-- [syserr.general]/1: an error reported through its category is
recognized as originating there. -/
theorem ErrorOrigins.originOfCode_codeReports (O : ErrorOrigins) (o : ErrorOrigin) (ev : Int) :
    O.originOfCode (O.codeReports o ev) = some o := by
  unfold ErrorOrigins.originOfCode ErrorOrigins.codeReports
  cases o
  · simp
  · simp [O.categoryOf_ne]

/-- [syserr.general]/1: a `system_error` object reports an error condition
originating from `o` when its `code()` does. -/
def ErrorOrigins.systemErrorReports (O : ErrorOrigins) (o : ErrorOrigin) (se : SystemError) :
    Prop := se.code = O.codeReports o se.code.val

/-- [syserr.syserr.members]/1-3: a `system_error` constructed from an
`error_code` reports the error that code denotes. -/
theorem ErrorOrigins.systemErrorReports_ofArgs (O : ErrorOrigins) (o : ErrorOrigin)
    (args : SystemErrorArgs) (obj : SystemError) (hc : obj.code = args.code)
    (h : args.code = O.codeReports o args.code.val) :
    O.systemErrorReports o obj := by
  unfold ErrorOrigins.systemErrorReports
  rw [hc, h]
  rfl

/-! ## [syserr.general]/2: recommended practice -/

/-- An identifier for a library other than the C++ standard library whose
error state (e.g. the `errno`-like state of a C library) an implementation
also maintains. -/
abbrev LibraryId := Nat

/-- [syserr.general]/2 (Recommended practice): the error states other
libraries provide, one per library. -/
abbrev OtherLibStates := LibraryId → Int

/-- [syserr.general]/2: the error state an implementation maintains: the
value of `errno` per thread and the error states of other libraries. -/
structure ErrorStates where
  /-- `errno` ([errno.general]) -/
  errno : ErrnoState
  /-- error states provided by other libraries -/
  other : OtherLibStates

/-- A component of [syserr], viewed as a computation that may read the
error states and produces a result and the resulting states. -/
abbrev SysErrComputation (α : Type) := ErrorStates → α × ErrorStates

/-- [syserr.general]/2: "Components described in [syserr] do not change
the value of `errno`". -/
def PreservesErrnoState {α : Type} (op : SysErrComputation α) : Prop :=
  ∀ s, (op s).2.errno = s.errno

/-- [syserr.general]/2 (Recommended practice): "Implementations should
leave the error states provided by other libraries unchanged". -/
def LeavesOtherStatesUnchanged {α : Type} (op : SysErrComputation α) : Prop :=
  ∀ s, (op s).2.other = s.other

/-- [syserr.general]/2: an implementation that follows the recommended
practice satisfies both properties for every component. -/
def FollowsRecommendedPractice {α : Type} (op : SysErrComputation α) : Prop :=
  PreservesErrnoState op ∧ LeavesOtherStatesUnchanged op

/-- [syserr.general]/2: a component specified without reference to any
error state (as every component of [syserr] in this formalization is) is
run against the states unchanged. -/
def withErrorStates {α : Type} (result : α) : SysErrComputation α := fun s => (result, s)

/-- [syserr.general]/2: a state-independent component preserves `errno`
and leaves other libraries' states unchanged. -/
theorem withErrorStates_followsRecommendedPractice {α : Type} (result : α) :
    FollowsRecommendedPractice (withErrorStates result) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- [syserr.general]/2: sequencing components that each preserve `errno`
and leave other states unchanged does so as well: a standard library
composed of such components follows the recommended practice. -/
theorem FollowsRecommendedPractice.bind {α β : Type} {f : SysErrComputation α}
    {g : α → SysErrComputation β} (hf : FollowsRecommendedPractice f)
    (hg : ∀ a, FollowsRecommendedPractice (g a)) :
    FollowsRecommendedPractice (fun s => g (f s).1 (f s).2) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have h1 := hf.1 s
    have h2 := ((hg (f s).1).1 (f s).2)
    rw [← h1, ← h2]
  · have h1 := hf.2 s
    have h2 := ((hg (f s).1).2 (f s).2)
    rw [← h1, ← h2]

/-- [syserr.general]/2: a component that writes another library's error
state does not follow the recommended practice. -/
theorem not_followsRecommendedPractice_of_writesOther {α : Type} (result : α) (lib : LibraryId)
    (op : SysErrComputation α)
    (h : ∀ s, op s = (result, { s with other := fun l => if l = lib then 1 else s.other l })) :
    ¬ FollowsRecommendedPractice op := by
  intro hf
  have := congrFun (hf.2 ⟨fun _ => 0, fun _ => 0⟩) lib
  simp only [h] at this
  simp at this

/-! ## [stacktrace.general]/1: what [stacktrace] describes -/

/-- [stacktrace.general]/1: the two uses the components of [stacktrace]
may be put to: storing the stacktrace of the current thread of execution
(`basic_stacktrace::current`), and querying information about the stored
stacktrace at runtime (the observers, the `stacktrace_entry` queries and
the textual descriptions). -/
inductive StacktraceUse where
  /-- store the stacktrace of the current thread of execution -/
  | store
  /-- query information about the stored stacktrace at runtime -/
  | query
  deriving Repr, DecidableEq

/-- [stacktrace.syn]: the components of `<stacktrace>` described by the
subclause. -/
inductive StacktraceComponent where
  /-- `stacktrace_entry`: a stacktrace entry -/
  | stacktraceEntry
  /-- `basic_stacktrace<Allocator>` and its alias `stacktrace` -/
  | basicStacktrace
  deriving Repr, DecidableEq

/-- [stacktrace.general]/1, [stacktrace.entry.overview]/1: a
`stacktrace_entry` holds no stacktrace; it is only queried. -/
def StacktraceComponent.uses : StacktraceComponent → List StacktraceUse
  | .stacktraceEntry => [.query]
  | .basicStacktrace => [.store, .query]

/-- [stacktrace.general]/1: the stacktraces of the current evaluation in
each thread of execution; a thread of execution has its own invocation
sequence, hence its own stacktrace. -/
abbrev ThreadStacktraces := ThreadId → Stacktrace

/-- [stacktrace.basic.cons]/1: the capture context of thread `t` for an
implementation that obtains the stacktrace of the current evaluation of
`t` and never fails to initialize `frames_`. -/
def CaptureContext.ofThread (S : ThreadStacktraces) (t : ThreadId) (sizeWidth : Nat) :
    CaptureContext where
  stack := S t
  initFails := fun _ => false
  sizeWidth := sizeWidth
  hardened := false

/-- [stacktrace.general]/1: `basic_stacktrace::current(alloc)` evaluated on
thread `t` stores the stacktrace of the current evaluation of that
thread. -/
theorem BasicStacktrace.current_ofThread_stores {A : Type} (S : ThreadStacktraces)
    (t : ThreadId) (sizeWidth : Nat) (alloc : A) :
    (BasicStacktrace.current (CaptureContext.ofThread S t sizeWidth) alloc).frames = S t := by
  simp [BasicStacktrace.current, CaptureContext.ofThread]

/-- [stacktrace.general]/1: the information about a stored stacktrace that
`basic_stacktrace` provides at runtime. -/
inductive StacktraceQuery where
  /-- `size()`: the number of stored entries -/
  | size
  /-- `empty()` -/
  | empty
  /-- `at(i)` / `operator[](i)`: the `i`-th stored entry -/
  | entry (i : Nat)
  /-- `get_allocator()` -/
  | allocator
  deriving Repr, DecidableEq

/-- [stacktrace.basic.obs]: the answer type of each query. -/
def StacktraceQuery.Answer (A : Type) : StacktraceQuery → Type
  | .size => Nat
  | .empty => Bool
  | .entry _ => AtResult
  | .allocator => A

/-- [stacktrace.general]/1: the queries a `basic_stacktrace<Allocator>`
supports: each returns the information about the stored stacktrace. -/
def BasicStacktrace.query {A : Type} (st : BasicStacktrace A) : (q : StacktraceQuery) → q.Answer A
  | .size => st.size
  | .empty => st.empty
  | .entry i => st.at i
  | .allocator => st.getAllocator

/-- [stacktrace.general]/1: querying the stored entries yields the stored
stacktrace: the `i`-th entry, when `i` is in range, is the `i`-th element of
`frames_`. -/
theorem BasicStacktrace.query_entry {A : Type} (st : BasicStacktrace A) (i : Nat)
    (h : i < st.frames.length) : st.query (.entry i) = .value (st.frames[i]'h) := by
  simp only [BasicStacktrace.query]
  have := (List.getElem?_eq_some_getElem_iff (h := h)).mpr trivial
  simp only [BasicStacktrace.at]
  rw [this]

/-! ## [stacktrace.general]/3: approximate representation -/

/-- [stacktrace.general]/3-4: the evaluations represented by the entries of
a stacktrace, in stacktrace order: an empty entry represents nothing, a
non-empty entry `f` represents the evaluation `evalOf f`. -/
def Stacktrace.evalsOf {Eval : Type} (evalOf : Nat → Eval) : Stacktrace → List Eval
  | [] => []
  | e :: t => match e.repr with
    | none => Stacktrace.evalsOf evalOf t
    | some f => evalOf f :: Stacktrace.evalsOf evalOf t

/-- Lists of optional values and lists of values with the same values (the
`none`s carry no value) and equal length are pointwise equal. -/
theorem List.eq_map_some_of_filterMap {α : Type} : ∀ (l : List (Option α)) (m : List α),
    l.filterMap id = m → l.length = m.length → l = m.map some := by
  intro l
  induction l with
  | nil => intro m h hl; cases m <;> simp_all
  | cons a t ih =>
    intro m h hl
    cases m with
    | nil => cases a <;> simp_all
    | cons b bs =>
      simp only [List.length_cons] at hl
      cases a with
      | none =>
        simp only [List.filterMap_cons, id_eq] at h
        have hlen := List.length_filterMap_le id t
        rw [h] at hlen
        simp only [List.length_cons] at hlen
        omega
      | some c =>
        simp only [List.filterMap_cons, id_eq] at h
        rw [List.cons.injEq] at h
        simp only [List.map_cons, h.1]
        rw [ih _ h.2 (by omega)]

/-- `(xs.map some).filterMap id` is `xs`. -/
theorem List.filterMap_id_map_some {α : Type} (xs : List α) :
    (xs.map some).filterMap id = xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- The represented evaluations are the values of the per-entry
representations of [stacktrace.general]/4. -/
theorem Stacktrace.evalsOf_eq {Eval : Type} (evalOf : Nat → Eval) (l : Stacktrace) :
    Stacktrace.evalsOf evalOf l = (l.map (fun e => e.repr.map evalOf)).filterMap id := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rw [Stacktrace.evalsOf, List.map_cons, List.filterMap_cons]
    cases e.repr with
    | none => exact ih
    | some f => simp only [Option.map_some, id_eq]; rw [ih]

/-- The represented evaluations of a stacktrace are no more than its
entries. -/
theorem Stacktrace.evalsOf_length_le {Eval : Type} (evalOf : Nat → Eval) (l : Stacktrace) :
    (Stacktrace.evalsOf evalOf l).length ≤ l.length := by
  induction l with
  | nil => simp [Stacktrace.evalsOf]
  | cons e t ih =>
    rw [Stacktrace.evalsOf]
    cases e.repr with
    | none => simpa using Nat.le_trans ih (Nat.le_succ _)
    | some f => simp only [List.length_cons]; omega

/-- [stacktrace.general]/3: "A stacktrace is an approximate representation
of an invocation sequence". The draft gives no criterion for
approximation; this is the weakest reading of *representation*: the
evaluations the entries represent are evaluations of the invocation
sequence, in invocation order, with entries possibly missing and empty
entries carrying no information. -/
def Stacktrace.RepresentsApproximately {Eval : Type} (evalOf : Nat → Eval) (st : Stacktrace)
    (xs : List Eval) : Prop := List.Sublist (Stacktrace.evalsOf evalOf st) xs

/-- [stacktrace.general]/3: an exact representation is approximate. -/
theorem Stacktrace.RepresentsExactly.approximately {Eval : Type} {evalOf : Nat → Eval}
    {st : Stacktrace} {xs : List Eval} (h : st.RepresentsExactly evalOf xs) :
    st.RepresentsApproximately evalOf xs := by
  have h1 : Stacktrace.evalsOf evalOf st = xs := by
    rw [Stacktrace.evalsOf_eq, h]
    induction xs with
    | nil => rfl
    | cons a t ih => simp
  unfold Stacktrace.RepresentsApproximately
  rw [h1]
  exact List.Sublist.refl xs

/-- A stacktrace without empty entries represents as many evaluations as
it has entries. -/
theorem Stacktrace.evalsOf_length_eq {Eval : Type} {evalOf : Nat → Eval} {l : Stacktrace}
    (h : ∀ e ∈ l, e.repr ≠ none) : (Stacktrace.evalsOf evalOf l).length = l.length := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨r⟩
    have ht : ∀ e' ∈ t, e'.repr ≠ none := fun e' he' => h e' (List.mem_cons_of_mem _ he')
    cases r with
    | none => exact (h _ (List.mem_cons_self ..) rfl).elim
    | some f => simp only [Stacktrace.evalsOf, List.length_cons, ih ht]

/-- [stacktrace.general]/3: an approximate representation with one
non-empty entry per evaluation is exact: the approximation can only drop
evaluations or add empty entries. -/
theorem Stacktrace.RepresentsApproximately.exactly {Eval : Type} {evalOf : Nat → Eval}
    {st : Stacktrace} {xs : List Eval} (h : st.RepresentsApproximately evalOf xs)
    (hne : ∀ e ∈ st, e.repr ≠ none) (hl : st.length = xs.length) :
    st.RepresentsExactly evalOf xs := by
  unfold Stacktrace.RepresentsApproximately at h
  unfold Stacktrace.RepresentsExactly
  have hx : Stacktrace.evalsOf evalOf st = xs :=
    List.Sublist.eq_of_length h (by rw [Stacktrace.evalsOf_length_eq hne, hl])
  rw [Stacktrace.evalsOf_eq] at hx
  have hl' : (List.map (fun e => e.repr.map evalOf) st).length = xs.length := by
    rw [List.length_map]; exact hl
  exact List.eq_map_some_of_filterMap _ _ hx hl'

/-- An empty entry makes the represented evaluations fewer than the
entries. -/
theorem Stacktrace.evalsOf_lt_of_mem_empty {Eval : Type} {evalOf : Nat → Eval} {l : Stacktrace}
    {e : StacktraceEntry} (he : e ∈ l) (hnone : e.repr = none) :
    (Stacktrace.evalsOf evalOf l).length < l.length := by
  induction l with
  | nil => cases he
  | cons a t ih =>
    rw [Stacktrace.evalsOf]
    rcases List.mem_cons.mp he with h | h
    · rw [h] at hnone
      simp only [hnone, List.length_cons]
      exact Nat.lt_succ_of_le (Stacktrace.evalsOf_length_le evalOf t)
    · have := ih h
      cases a.repr with
      | none => simp only [List.length_cons]; omega
      | some f => simp only [List.length_cons]; omega

/-- The represented evaluations, computed from the per-entry
representations of [stacktrace.general]/4. -/
theorem Stacktrace.evalsOf_filterMap {Eval : Type} (evalOf : Nat → Eval) (l : Stacktrace) :
    (l.filterMap (·.repr)).map evalOf = Stacktrace.evalsOf evalOf l := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨r⟩
    cases r with
    | none => exact ih
    | some f =>
      simp only [List.filterMap_cons, List.map_cons, Stacktrace.evalsOf]
      rw [ih]

/-- [stacktrace.general]/4: "A stacktrace entry represents an evaluation in
a stacktrace": in a stacktrace representing `xs`, every non-empty entry
represents an evaluation of `xs`. -/
theorem Stacktrace.RepresentsApproximately.mem {Eval : Type} {evalOf : Nat → Eval}
    {st : Stacktrace} {xs : List Eval} (h : st.RepresentsApproximately evalOf xs)
    {e : StacktraceEntry} (he : e ∈ st) {f : Nat} (hf : e.repr = some f) :
    evalOf f ∈ xs := by
  unfold Stacktrace.RepresentsApproximately at h
  have h1 : f ∈ st.filterMap (·.repr) := (List.mem_filterMap).mpr ⟨e, he, hf⟩
  have h2 : evalOf f ∈ (st.filterMap (·.repr)).map evalOf :=
    List.mem_map_of_mem (f := evalOf) h1
  rw [Stacktrace.evalsOf_filterMap] at h2
  exact List.Sublist.mem h2 h

/-- [stacktrace.general]/3: a stacktrace without empty entries that
approximates an invocation sequence has at most as many entries as the
sequence has evaluations. -/
theorem Stacktrace.RepresentsApproximately.length_le {Eval : Type} {evalOf : Nat → Eval}
    {st : Stacktrace} {xs : List Eval} (h : st.RepresentsApproximately evalOf xs)
    (hne : ∀ e ∈ st, e.repr ≠ none) : st.length ≤ xs.length := by
  unfold Stacktrace.RepresentsApproximately at h
  rw [← Stacktrace.evalsOf_length_eq hne]
  exact List.Sublist.length_le h

#guard Stacktrace.evalsOf (fun n => n * 10)
    [StacktraceEntry.empty, ⟨some 3⟩, ⟨some 4⟩, ⟨some 5⟩] = [30, 40, 50]

example : Stacktrace.RepresentsApproximately (fun n => n)
    [⟨some 3⟩, StacktraceEntry.empty, ⟨some 5⟩] [1, 2, 3, 4, 5] := by
  show ([3, 5].Sublist [1, 2, 3, 4, 5])
  decide

example : ¬ Stacktrace.RepresentsApproximately (fun n => n) [⟨some 3⟩, ⟨some 3⟩] [3, 4] := by
  show ¬ ([3, 3].Sublist [3, 4])
  decide

example : Stacktrace.RepresentsApproximately (fun n => n) [⟨some 3⟩, StacktraceEntry.empty] [3] := by
  show ([3].Sublist [3])
  decide

/-- An approximation may carry an empty entry that an exact representation
would not have. -/
example : ¬ Stacktrace.RepresentsExactly (fun n => n) [⟨some 3⟩, StacktraceEntry.empty] [3] := by
  unfold Stacktrace.RepresentsExactly
  decide

example : Stacktrace.RepresentsExactly (fun n => n)
    [⟨some 3⟩, ⟨some 4⟩] [3, 4] := by
  refine Stacktrace.RepresentsApproximately.exactly (evalOf := fun n => n) ?_
    (fun e he => by
      simp only [List.mem_cons] at he
      rcases he with rfl | h | rfl | h <;> simp_all) (by decide)
  show ([3, 4].Sublist [3, 4])
  decide

/-! ## [stacktrace.entry.query]/1: the note on errors -/

/-- [stacktrace.entry.query]/1 (Note): the kinds of error a
`stacktrace_entry` query can encounter: a memory allocation error, or any
other error (e.g. the information not being obtainable from the
implementation). -/
inductive QueryError where
  /-- memory for the internal data structures or the result cannot be
  allocated -/
  | memoryAllocation
  /-- any other error -/
  | other
  deriving Repr, DecidableEq

/-- [stacktrace.entry.query]/1 (Note): how a query function treats an
error: a memory allocation error throws `bad_alloc` ([stacktrace.entry.query]/2-6);
any other error is treated as "no information available": the query
returns the no-information value `noInfo` and does not throw. -/
def queryOutcome {α : Type} (err : Option QueryError) (info noInfo : α) : QueryResult α :=
  match err with
  | some .memoryAllocation => .badAlloc
  | some .other => .value noInfo
  | none => .value info

/-- [stacktrace.entry.query]/1: a query throws exactly on a memory
allocation error. -/
theorem queryOutcome_throws_iff {α : Type} (err : Option QueryError) (info noInfo : α) :
    queryOutcome err info noInfo = .badAlloc ↔ err = some .memoryAllocation := by
  cases err with
  | none => simp [queryOutcome]
  | some e => cases e <;> simp [queryOutcome]

/-- [stacktrace.entry.query]/1: another error yields the no-information
value. -/
theorem queryOutcome_other {α : Type} (info noInfo : α) :
    queryOutcome (some .other) info noInfo = .value noInfo := rfl

/-- [stacktrace.entry.query]/1: without error the information is
returned. -/
theorem queryOutcome_none {α : Type} (info noInfo : α) :
    queryOutcome none info noInfo = .value info := rfl

/-- [stacktrace.entry.query]/1,3-4: `source_file()` has the shape the note
requires: it throws only on allocation failure; when the entry is empty or
no file information is available (another kind of error), it returns the
no-information value, an empty string. -/
theorem StacktraceEntryImpl.sourceFile_eq_queryOutcome (I : StacktraceEntryImpl)
    (allocFails : Bool) (e : StacktraceEntry) :
    I.sourceFile allocFails e =
      queryOutcome
        (if allocFails then some .memoryAllocation
        else if e.repr.isNone || (I.fileKind e).isNone then some .other else none)
        (match e.repr, I.fileKind e with
          | some f, some k => (I.sourceInfo f).file k
          | _, _ => []) [] := by
  cases allocFails with
  | true => simp [sourceFile, queryOutcome]
  | false =>
    rcases e with ⟨r⟩
    cases r with
    | none => simp [sourceFile, queryOutcome]
    | some f =>
      cases hk : I.fileKind ⟨some f⟩ with
      | none => simp [sourceFile, queryOutcome, hk]
      | some k => simp [sourceFile, queryOutcome, hk]

/-- [stacktrace.entry.query]/1,5-6: `source_line()` has the shape the note
requires; its no-information value is 0. -/
theorem StacktraceEntryImpl.sourceLine_eq_queryOutcome (I : StacktraceEntryImpl)
    (allocFails : Bool) (e : StacktraceEntry) :
    I.sourceLine allocFails e =
      queryOutcome
        (if allocFails then some .memoryAllocation
        else if e.repr.isNone || (I.fileKind e).isNone then some .other else none)
        (match e.repr, I.fileKind e with
          | some f, some k => if I.lineAvailable e then (I.sourceInfo f).line k else 0
          | _, _ => 0) 0 := by
  cases allocFails with
  | true => simp [sourceLine, queryOutcome]
  | false =>
    rcases e with ⟨r⟩
    cases r with
    | none => simp [sourceLine, queryOutcome]
    | some f =>
      cases hk : I.fileKind ⟨some f⟩ with
      | none => simp [sourceLine, queryOutcome, hk]
      | some k => simp [sourceLine, queryOutcome, hk]

/-- The no-information value of a query result: the returned value, or the
default value (an empty string for a description, 0 for a line number) when
`bad_alloc` was thrown. -/
def QueryResult.noInfoValue [Inhabited α] : QueryResult α → α
  | .value a => a
  | .badAlloc => default

/-- [stacktrace.entry.query]/1-2: `description()` under an error: another
error is treated as "no information available" (an empty string, no
throw); with no such error the implementation's result stands. -/
def StacktraceEntryImpl.descriptionWith (I : StacktraceEntryImpl) (err : Option QueryError)
    (e : StacktraceEntry) : QueryResult CppString :=
  queryOutcome err (I.description e).noInfoValue []

/-- [stacktrace.entry.query]/1: another error makes `description()` return
an empty string instead of throwing. -/
theorem StacktraceEntryImpl.descriptionWith_other (I : StacktraceEntryImpl)
    (e : StacktraceEntry) : I.descriptionWith (some .other) e = .value [] := rfl

/-- [stacktrace.entry.query]/1: `description()` throws only for a memory
allocation error, and never on another error. -/
theorem StacktraceEntryImpl.descriptionWith_throws_iff (I : StacktraceEntryImpl)
    (e : StacktraceEntry) (err : Option QueryError) :
    I.descriptionWith err e = .badAlloc ↔ err = some .memoryAllocation := by
  rw [descriptionWith]
  exact queryOutcome_throws_iff err _ _

/-! ## [stacktrace.basic.overview]/1: container requirements -/

/-- [container.reqmts], [container.rev.reqmts], [container.alloc.reqmts],
[sequence.reqmts]: the operations of the container requirement tables, as
members of a class `X` that claims to be a reversible, allocator-aware
sequence container (the type definitions `value_type`, `reference`,
`const_reference`, `iterator`, `difference_type`, `size_type` and the
comparison `operator==` are covered by the synopsis and
[stacktrace.basic.cmp]). -/
inductive ContainerOp where
  /-- `X()` -/
  | defaultCtor
  /-- `X(a)`, `X u = a` -/
  | copyCtor
  /-- `X(&& a)` -/
  | moveCtor
  /-- `X::~X()` -/
  | dtor
  /-- `a = b` -/
  | copyAssign
  /-- `a = std::move(b)` -/
  | moveAssign
  /-- `X(alloc)` -/
  | ctorAlloc
  /-- `X(b, alloc)` -/
  | copyCtorAlloc
  /-- `X(std::move(b), alloc)` -/
  | moveCtorAlloc
  /-- `a.get_allocator()` -/
  | getAllocator
  /-- `a.swap(b)`, `swap(a, b)` -/
  | swap
  /-- `begin()`, `end()`, `cbegin()`, `cend()` -/
  | begin | end | cbegin | cend
  /-- `rbegin()`, `rend()`, `crbegin()`, `crend()` -/
  | rbegin | rend | crbegin | crend
  /-- `a.size()`, `a.empty()`, `a.max_size()` -/
  | size | empty | maxSize
  /-- `a == b`, `a <=> b` -/
  | eq | cmp
  /-- `a[n]`, `a.at(n)` (const) -/
  | index | at
  /-- `a.front()`, `a.back()` (const) -/
  | front | back
  /-- mutable sequence operations: `front()`, `back()`, `operator[]` on a
  non-const container -/
  | frontMut | backMut | indexMut
  /-- `emplace_front(args...)`, `push_front(t)`, `pop_front()` -/
  | emplaceFront | pushFront | popFront
  /-- `emplace_back(args...)`, `push_back(t)`, `pop_back()` -/
  | emplaceBack | pushBack | popBack
  /-- `emplace(p, args...)`, `insert(p, t)`, `erase(p)` -/
  | emplace | insert | erase
  /-- `clear()`, `resize(n)` -/
  | clear | resize
  deriving Repr, DecidableEq

/-- [container.rev.reqmts], [sequence.reqmts]: the operations a container
provides for const-qualified objects, i.e. that can be called on a
`const X&`. -/
def ContainerOp.isConstQualified : ContainerOp → Bool
  | .defaultCtor | .copyCtor | .moveCtor | .dtor | .copyAssign | .moveAssign | .ctorAlloc
    | .copyCtorAlloc | .moveCtorAlloc | .swap | .frontMut | .backMut | .indexMut
    | .emplaceFront | .pushFront | .popFront | .emplaceBack | .pushBack | .popBack
    | .emplace | .insert | .erase | .clear | .resize => false
  | _ => true

/-- The operations the paragraph names as supported besides the
const-qualified ones: move (constructor and assignment), assignment (copy
and move) and `swap`, together with the construction, destruction and
allocator-related operations every container has. -/
def ContainerOp.isLifecycle : ContainerOp → Bool
  | .defaultCtor | .copyCtor | .moveCtor | .dtor | .copyAssign | .moveAssign | .ctorAlloc
    | .copyCtorAlloc | .moveCtorAlloc | .swap => true
  | _ => false

/-- [container.seq.reqmts]: the mutable operations of a sequence container
that modify the sequence (`front`, `back`, `operator[]` on a non-const
object, the `emplace`/`insert`/`erase`/`push`/`pop`/`clear`/`resize`
family). -/
def ContainerOp.isMutableSequenceOp : ContainerOp → Bool
  | .frontMut | .backMut | .indexMut | .emplaceFront | .pushFront | .popFront
    | .emplaceBack | .pushBack | .popBack | .emplace | .insert | .erase | .clear | .resize => true
  | _ => false

/-- [stacktrace.basic.overview]/1: the operations of the container
requirement tables that `basic_stacktrace` supports: operations defined
for const-qualified sequence containers, and move, assignment and swap. -/
def ContainerOp.supportedByStacktrace : ContainerOp → Bool :=
  fun op => op.isConstQualified || op.isLifecycle

/-- [stacktrace.basic.overview]/1: exactly the mutable sequence operations
of a sequence container are not supported, and every const-qualified
operation is. -/
theorem ContainerOp.supportedByStacktrace_iff (op : ContainerOp) :
    op.supportedByStacktrace = true ↔ op.isMutableSequenceOp = false := by
  cases op <;> decide

/-- [stacktrace.basic.overview]/1: no operation defined only for
non-const-qualified sequence containers is supported. -/
theorem ContainerOp.not_supported_of_not_const {op : ContainerOp}
    (h : op.isConstQualified = false) (hl : op.isLifecycle = false) :
    op.supportedByStacktrace = false := by
  simp [supportedByStacktrace, h, hl]

/-- [stacktrace.basic.overview]/1: `insert`, `erase`, `push_back` and the
mutable `operator[]` are not supported; `at`, `operator[]`, `begin`,
`swap` and move assignment are. -/
example : ContainerOp.insert.supportedByStacktrace = false ∧
    ContainerOp.erase.supportedByStacktrace = false ∧
    ContainerOp.pushBack.supportedByStacktrace = false ∧
    ContainerOp.indexMut.supportedByStacktrace = false ∧
    ContainerOp.resize.supportedByStacktrace = false ∧
    ContainerOp.at.supportedByStacktrace = true ∧ ContainerOp.index.supportedByStacktrace = true ∧
    ContainerOp.begin.supportedByStacktrace = true ∧ ContainerOp.crbegin.supportedByStacktrace = true ∧
    ContainerOp.swap.supportedByStacktrace = true ∧
    ContainerOp.moveAssign.supportedByStacktrace = true := by decide

/-- [container.reqmts]: the comparison the container requirements ask for:
`a <=> b` is the lexicographical three-way comparison of the elements
(the semantic of `lexCompareThreeWay`). -/
def ContainerComparison (cmp : StacktraceEntry → StacktraceEntry → Ordering) (x y : Stacktrace) :
    Ordering := lexCompareThreeWay cmp x y

/-- [stacktrace.basic.overview]/1: "the semantics of comparison functions
are different from those required for a container": for a container, a
longer sequence whose first element is greater compares greater; a
`basic_stacktrace` compares it less because it is longer. -/
theorem stacktraceCmp_differs_from_container (cmp : StacktraceEntry → StacktraceEntry → Ordering)
    (_x _y : Stacktrace) (a b : StacktraceEntry) (h : cmp a b = .gt) :
    ContainerComparison cmp [a] [b, b] = .gt ∧ stacktraceCmp cmp [a] [b, b] = .lt := by
  refine ⟨?_, stacktraceCmp_shorter cmp _ _ (by simp)⟩
  simp only [ContainerComparison, lexCompareThreeWay, h]
  simp [Ordering.then]

/-- [stacktrace.basic.overview]/1, [stacktrace.basic.cmp]/2: the
stacktrace comparison is nevertheless a strict total order consistent
with `==`, as the container requirements demand of the comparison
functions' *form*. -/
theorem stacktraceCmp_containerForm (I : StacktraceEntryImpl) {A B : Type}
    (x : BasicStacktrace A) (y : BasicStacktrace B) :
    (x.cmp I y = .eq ↔ x.eq y = true) ∧ (x.cmp I y).swap = y.cmp I x :=
  ⟨BasicStacktrace.cmp_eq_iff I x y, BasicStacktrace.cmp_swap I x y⟩

/-! ## [stacktrace.basic.obs]/1: `const_iterator` as a random access iterator -/

/-- [iterator.concept.random.access], [random.access.iterators]
(Cpp17RandomAccessIterator): the operations of a random access iterator
with value type `V`, modelled with the difference type `Int` (a signed
integer-like type), together with the laws the requirements place on them.
`advance` is `i += n` (giving `i + n` and `n + i`), `retreat` is
`i -= n` (giving `i - n`), `distance` is `j - i`. -/
structure RandomAccessIterator (It V : Type) where
  /-- `*i` -/
  deref : It → V
  /-- `++i` -/
  next : It → It
  /-- `--i` -/
  prev : It → It
  /-- `i += n`, whose value is `i + n` -/
  advance : It → Int → It
  /-- `i -= n`, whose value is `i - n` -/
  retreat : It → Int → It
  /-- `j - i` -/
  distance : It → It → Int
  /-- `i < j` -/
  lt : It → It → Bool
  /-- [random.access.iterators]: `i += 0` is `i`. -/
  advance_zero : ∀ i, advance i 0 = i
  /-- [random.access.iterators]: `(i += n) += m` is `i += (n + m)`. -/
  advance_add : ∀ i n m, advance (advance i n) m = advance i (n + m)
  /-- [random.access.iterators]: `i += n` applies `++i` `n` times for
  `n ≥ 0`. -/
  advance_succ : ∀ i n, advance i (n + 1) = next (advance i n)
  /-- [random.access.iterators]: `i -= n` applies `--i` `n` times for
  `n ≥ 0`. -/
  retreat_pred : ∀ i n, retreat i (n + 1) = prev (retreat i n)
  /-- [random.access.iterators]: `i -= n` is `i += -n`. -/
  retreat_eq : ∀ i n, retreat i n = advance i (-n)
  /-- [random.access.iterators]: `(i + n) - i` is `n`. -/
  distance_advance : ∀ i n, distance i (advance i n) = n
  /-- [iterator.concept.random.access]: `b - a` is the `n` with
  `a + n == b`. -/
  advance_distance : ∀ i j, advance i (distance i j) = j
  /-- [random.access.iterators]: `i < j` iff `j - i` is positive. -/
  lt_iff : ∀ i j, lt i j = true ↔ 0 < distance i j

/-- [random.access.iterators]: `i[n]` is `*(i + n)`. -/
def RandomAccessIterator.derefAt (R : RandomAccessIterator It V) (i : It) (n : Int) : V :=
  R.deref (R.advance i n)

/-- [stacktrace.basic.obs]/1: `const_iterator`, the implementation-defined
type of which the synopsis says it models `random_access_iterator`: a
position, with the signed difference type of a random access iterator. -/
structure StIterator where
  /-- the position in `frames_` -/
  pos : Int
  deriving Repr, DecidableEq

/-- [stacktrace.basic.obs]/1: the positions `StIter` of the synopsis are
the non-negative positions of `StIterator`. -/
def StIterator.ofStIter (n : StIter) : StIterator := ⟨n⟩

/-- Every position is the position of an iterator. -/
theorem StIterator.ofStIter_pos (n : StIter) : (StIterator.ofStIter n).pos = n := rfl

/-- [stacktrace.basic.obs]/1: for a `basic_stacktrace`, `const_iterator`
models `random_access_iterator` and meets the Cpp17RandomAccessIterator
requirements with the value type `const_reference` (`const stacktrace_entry&`;
a dereference outside `[0, size())` has no value). -/
def BasicStacktrace.iterator {A : Type} (st : BasicStacktrace A) :
    RandomAccessIterator StIterator (Option StacktraceEntry) where
  deref i := st.frames[i.pos.toNat]?
  next i := ⟨i.pos + 1⟩
  prev i := ⟨i.pos - 1⟩
  advance i n := ⟨i.pos + n⟩
  retreat i n := ⟨i.pos - n⟩
  distance i j := j.pos - i.pos
  lt i j := i.pos < j.pos
  advance_zero i := by simp
  advance_add i n m := by simp [Int.add_assoc]
  advance_succ i n := by simp [Int.add_assoc]
  retreat_pred i n := by simp [Int.sub_sub]
  retreat_eq i n := by simp [Int.sub_eq_add_neg]
  distance_advance i n := by show i.pos + n - i.pos = n; omega
  advance_distance := fun i ⟨jp⟩ => by
    rw [StIterator.mk.injEq]
    show i.pos + (jp - i.pos) = jp
    omega
  lt_iff i j := by simp

/-- [stacktrace.basic.obs]/1,3-4: `begin()` and `end()` as `const_iterator`
values; dereferencing the end iterator yields no element, dereferencing
`begin() + n` for `n < size()` yields `frames_[n]`. -/
theorem BasicStacktrace.iterator_end {A : Type} (st : BasicStacktrace A) :
    st.iterator.deref ⟨st.end⟩ = none := by
  unfold BasicStacktrace.iterator
  simp [BasicStacktrace.end]

/-- [stacktrace.basic.obs]/1, [random.access.iterators]: `begin()[n]` is
`frames_[n]` for `n` in range. -/
theorem BasicStacktrace.iterator_derefAt_begin {A : Type} (st : BasicStacktrace A) (n : Nat)
    (h : n < st.size) : st.iterator.derefAt ⟨st.begin⟩ n = some st.frames[n] := by
  unfold RandomAccessIterator.derefAt BasicStacktrace.iterator
  simp only [BasicStacktrace.begin]
  have h' : n < st.frames.length := h
  have hk : ((0 : Nat) : Int) + ((n : Nat) : Int) = ((n : Nat) : Int) := by simp
  have hidx : st.frames[Int.toNat (((0 : Nat) : Int) + ((n : Nat) : Int))]? = st.frames[n]? := by
    rw [hk, Int.toNat_natCast]
  rw [hidx]
  exact (List.getElem?_eq_some_getElem_iff h').mpr trivial

/-- [stacktrace.basic.obs]/1, [stacktrace.basic.obs]/8: `end() - begin()`
is `size()`. -/
theorem BasicStacktrace.iterator_distance {A : Type} (st : BasicStacktrace A) :
    st.iterator.distance ⟨st.begin⟩ ⟨st.end⟩ = st.size := by
  unfold BasicStacktrace.iterator
  simp [BasicStacktrace.begin, BasicStacktrace.end, BasicStacktrace.size]

/-- [stacktrace.basic.obs]/1, [stacktrace.basic.obs]/13: `begin() + n` is
in range iff `n < size()`. -/
theorem BasicStacktrace.iterator_lt_end {A : Type} (st : BasicStacktrace A) (n : Int) :
    st.iterator.lt (st.iterator.advance ⟨st.begin⟩ n) ⟨st.end⟩ = true ↔ n < st.size := by
  unfold BasicStacktrace.iterator
  simp only [BasicStacktrace.begin, BasicStacktrace.end, BasicStacktrace.size, Int.ofNat_zero,
    Int.zero_add, decide_eq_true_eq]

/-! ## [stacktrace.basic.nonmem]/3: recommended practice for `to_string` -/

/-- [string.view.find]: `needle` occurs in `hay` (as a substring; equivalently,
`string_view(hay).find(needle) != npos`). -/
structure Mentions (needle hay : CppString) : Prop where
  /-- `needle` is a substring of `hay` -/
  occurs : needle <:+: hay

/-- [stacktrace.basic.nonmem]/2-3 (Recommended practice): the description of
a stacktrace entry provided by `to_string(f)` should provide information
about the contained evaluation and include information from
`f.source_file()` and `f.source_line()`: the file name `source_file()`
returns (when it returns one), the decimal rendering of the line number
`source_line()` returns (when it returns a nonzero one) and the
description `description()` gives (when nonempty) occur in the text. -/
def RecommendedEntryDescription (I : StacktraceEntryImpl) (T : StacktraceText) : Prop :=
  (∀ f s, I.sourceFile false f = .value s → s ≠ [] → Mentions s (T.entryToString f)) ∧
  (∀ f n, I.sourceLine false f = .value n → n ≠ 0 → Mentions (decimal n) (T.entryToString f)) ∧
  (∀ f d, I.description f = .value d → d ≠ [] → Mentions d (T.entryToString f))

/-- [string.view.find]: mentioning is `string_view(hay).find(needle) != npos`. -/
theorem Mentions.iff_find {needle hay : CppString} :
    Mentions needle hay ↔ find hay needle ≠ none :=
  ⟨fun h => (find_ne_npos_iff hay needle).mpr h.occurs, fun h => ⟨(find_ne_npos_iff hay needle).mp h⟩⟩

/-- A string that prefixes `hay` is mentioned in it. -/
theorem Mentions.of_prefix {needle hay : CppString} (h : needle <+: hay) : Mentions needle hay :=
  ⟨List.IsPrefix.isInfix h⟩

/-- A string that suffixes `hay` is mentioned in it. -/
theorem Mentions.of_suffix {needle hay : CppString} (h : needle <:+ hay) : Mentions needle hay :=
  ⟨List.IsSuffix.isInfix h⟩

/-- A string that occurs in `hay` as a substring is mentioned in it. -/
theorem Mentions.of_infix {needle hay : CppString} (h : needle <:+: hay) : Mentions needle hay :=
  ⟨h⟩

/-- A nonempty string is mentioned in the string it prefixes, followed by
more characters. -/
theorem Mentions.of_append {needle rest : CppString} : Mentions needle (needle ++ rest) :=
  ⟨List.infix_append_left (l₁ := needle) (l₂ := rest)⟩

/-- Mentioning is a substring relation: text appended to `hay` does not
destroy a mention. -/
theorem Mentions.appendRight {needle hay rest : CppString} (h : Mentions needle hay) :
    Mentions needle (hay ++ rest) :=
  ⟨h.occurs.trans (List.infix_append_left (l₁ := hay) (l₂ := rest))⟩

/-- Mentioning is a substring relation: text prepended to `hay` does not
destroy a mention. -/
theorem Mentions.appendLeft {needle pre hay : CppString} (h : Mentions needle hay) :
    Mentions needle (pre ++ hay) :=
  ⟨h.occurs.trans (List.infix_append_right (l₁ := pre) (l₂ := hay))⟩

/-- Mentioning is reflexive. -/
theorem Mentions.refl (x : CppString) : Mentions x x := ⟨List.infix_rfl⟩

/-- The file name is mentioned in the recommended text `file ":" line ":" d`
(left-associative `++`, as written). -/
theorem Mentions.file (s l d : CppString) : Mentions s (s ++ lit ":" ++ l ++ lit ":" ++ d) :=
  Mentions.appendRight (rest := d)
    (Mentions.appendRight (rest := lit ":")
      (Mentions.appendRight (rest := l) (Mentions.of_append (needle := s) (rest := lit ":"))))

/-- The line number is mentioned in the recommended text `x ":" line ":" d`. -/
theorem Mentions.line (n : Nat) (x d : CppString) :
    Mentions (decimal n) (x ++ lit ":" ++ decimal n ++ lit ":" ++ d) :=
  Mentions.appendRight (rest := d)
    (Mentions.appendRight (rest := lit ":")
      (Mentions.appendLeft (pre := x ++ lit ":") (Mentions.refl (decimal n))))

/-- The description is mentioned in the recommended text `x ":" d`. -/
theorem Mentions.description (d x : CppString) : Mentions d (x ++ lit ":" ++ d) :=
  ⟨(List.suffix_append (x ++ lit ":") d).isInfix⟩

/-- [stacktrace.basic.nonmem]/3: a recommended description exists: for
example one that lists the source file, the line and the description, each
when available. -/
def recommendedText (I : StacktraceEntryImpl) : StacktraceText where
  entryToString f :=
    (I.sourceFile false f).noInfoValue ++ lit ":" ++ decimal (I.sourceLine false f).noInfoValue ++
      lit ":" ++ (I.description f).noInfoValue
  stacktraceToString st := st.foldr (fun f acc => (I.sourceFile false f).noInfoValue ++ lit "\n" ++ acc) []

/-- The recommended description of an entry. -/
theorem recommendedText_entryToString (I : StacktraceEntryImpl) (f : StacktraceEntry) :
    (recommendedText I).entryToString f =
      (I.sourceFile false f).noInfoValue ++ lit ":" ++ decimal (I.sourceLine false f).noInfoValue ++
        lit ":" ++ (I.description f).noInfoValue := rfl

/-- [stacktrace.basic.nonmem]/3: the recommended description follows the
recommended practice: the file name is a prefix, the line number follows
the separating colon, and the description is a suffix of the text. -/
theorem recommendedText_recommended (I : StacktraceEntryImpl) :
    RecommendedEntryDescription I (recommendedText I) := by
  refine ⟨fun f s hs hs' => ?_, fun f n hn hn' => ?_, fun f d hd hd' => ?_⟩
  · rw [recommendedText_entryToString, hs]
    simp only [QueryResult.noInfoValue]
    exact Mentions.file s _ _
  · rw [recommendedText_entryToString, hn]
    simp only [QueryResult.noInfoValue]
    exact Mentions.line n _ _
  · rw [recommendedText_entryToString, hd]
    simp only [QueryResult.noInfoValue]
    exact Mentions.description d _

/-- [stacktrace.basic.nonmem]/3: the no-information values contribute nothing
to the recommended description: for an empty entry the text is `":0:"`
followed by whatever `description()` says (unspecified). -/
example (I : StacktraceEntryImpl) :
    (recommendedText I).entryToString StacktraceEntry.empty =
      lit ":0:" ++ (I.description StacktraceEntry.empty).noInfoValue := by
  rw [recommendedText_entryToString]
  rw [I.empty_source.1, I.empty_source.2]
  simp [QueryResult.noInfoValue, decimal]
  rfl

/-- [stacktrace.basic.nonmem]/3: a description that mentions neither the
file nor the line does not follow the recommended practice. -/
theorem not_recommended_of_ignoresSource (I : StacktraceEntryImpl) (T : StacktraceText)
    (f : StacktraceEntry) (s : CppString) (hs : I.sourceFile false f = .value s) (hs' : s ≠ [])
    (hm : ¬ Mentions s (T.entryToString f)) : ¬ RecommendedEntryDescription I T := by
  rintro ⟨h, _, _⟩
  exact hm (h f s hs hs')

/-! ## [stacktrace.basic.nonmem]/5-6: stream insertion and stream state -/

/-- [ostream]: the state of an output stream that matters for inserting a
string: the characters written and whether the stream is in the `good`
state. -/
structure Ostream where
  /-- characters inserted so far -/
  out : CppString
  /-- `os.good()` -/
  good : Bool
  deriving Repr, DecidableEq

/-- [ostream.inserters.character]: `os << sv` for a `string_view`: appends
the characters; a string insertion sets no stream state (the model's
streams never fail). -/
def Ostream.insertString (os : Ostream) (s : CppString) : Ostream :=
  ⟨os.out ++ s, os.good⟩

/-- [stacktrace.basic.nonmem]/5: `os << f`: equivalent to
`return os << to_string(f)`. -/
def Ostream.insertEntry (T : StacktraceText) (os : Ostream) (f : StacktraceEntry) : Ostream :=
  os.insertString (StacktraceEntry.streamInsert T f)

/-- [stacktrace.basic.nonmem]/6: `os << st`: equivalent to
`return os << to_string(st)`. -/
def Ostream.insertStacktrace {A : Type} (T : StacktraceText) (os : Ostream)
    (st : BasicStacktrace A) : Ostream := os.insertString (st.streamInsert T)

/-- [stacktrace.basic.nonmem]/5: inserting a `stacktrace_entry` and
inserting its `to_string` yield the same stream state. -/
theorem Ostream.insertEntry_eq_toString (T : StacktraceText) (os : Ostream)
    (f : StacktraceEntry) : os.insertEntry T f = os.insertString (T.entryToString f) := rfl

/-- [stacktrace.basic.nonmem]/6: inserting a `basic_stacktrace` and
inserting its `to_string` yield the same stream state. -/
theorem Ostream.insertStacktrace_eq_toString {A : Type} (T : StacktraceText) (os : Ostream)
    (st : BasicStacktrace A) : os.insertStacktrace T st = os.insertString (st.toString T) := rfl

/-- [stacktrace.basic.nonmem]/6, [stacktrace.basic.cmp]/1: stacktraces that
compare equal leave the stream in the same state. -/
theorem Ostream.insertStacktrace_congr {A B : Type} (T : StacktraceText) (os : Ostream)
    (x : BasicStacktrace A) (y : BasicStacktrace B) (h : x.eq y = true) :
    os.insertStacktrace T x = os.insertStacktrace T y := by
  simp only [insertStacktrace]
  rw [BasicStacktrace.toString_congr T x y h]

example (I : StacktraceEntryImpl) :
    ((⟨[], true⟩ : Ostream).insertEntry (recommendedText I) ⟨some 1⟩).out =
      (I.sourceFile false ⟨some 1⟩).noInfoValue ++ lit ":" ++
        decimal (I.sourceLine false ⟨some 1⟩).noInfoValue ++ lit ":" ++
        (I.description ⟨some 1⟩).noInfoValue := rfl
