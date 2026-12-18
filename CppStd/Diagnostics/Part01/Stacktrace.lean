import CppStd.Diagnostics.Part01.SysErrFmt

/-!
# [stacktrace] Stacktrace: general, `stacktrace_entry`
-/

namespace CppStd.Diagnostics.Part01

/-! ## [stacktrace.general] -/

/-- [stacktrace.general]/2: `xs` is the *invocation sequence* of the
evaluation `x₀`: a sequence `(x₀, …, xₙ)` of evaluations such that, for
`i ≥ 0`, `xᵢ` is within the function invocation `xᵢ₊₁`
([intro.execution]); `within x y` is that relation. -/
def IsInvocationSequence {Eval : Type} (within : Eval → Eval → Prop) (x₀ : Eval) :
    List Eval → Prop
  | [] => False
  | [x] => x = x₀
  | x :: y :: rest => x = x₀ ∧ within x y ∧ IsInvocationSequence within y (y :: rest)

/-- [stacktrace.general]/2: an invocation sequence starts with the current
evaluation. -/
theorem IsInvocationSequence.head_eq {Eval : Type} {within : Eval → Eval → Prop} {x₀ : Eval}
    {xs : List Eval} (h : IsInvocationSequence within x₀ xs) : xs.head? = some x₀ := by
  match xs, h with
  | [x], h => simp [IsInvocationSequence] at h; simp [h]
  | x :: y :: rest, h => simp [IsInvocationSequence] at h; simp [h.1]

/-- [stacktrace.general]/2: every suffix of an invocation sequence is the
invocation sequence of its first element (the caller's sequence). -/
theorem IsInvocationSequence.tail {Eval : Type} {within : Eval → Eval → Prop} {x₀ y : Eval}
    {rest : List Eval} (h : IsInvocationSequence within x₀ (x₀ :: y :: rest)) :
    IsInvocationSequence within y (y :: rest) := h.2.2

/-- [stacktrace.general]/4, [stacktrace.entry.overview]/1: an object of
type `stacktrace_entry` is either empty, or represents a stacktrace entry.
A natural number identifies the represented stacktrace entry. The derived equality
is `operator==` ([stacktrace.entry.cmp]/1). -/
structure StacktraceEntry where
  /-- The stacktrace entry represented, or `none` if empty. -/
  repr : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- [stacktrace.general]/3: a *stacktrace* consists of stacktrace
entries. -/
abbrev Stacktrace := List StacktraceEntry

/-- [stacktrace.general]/3-4: a stacktrace is an approximate representation
of an invocation sequence, each stacktrace entry representing an
evaluation. `evalOf` gives the evaluation a non-empty entry represents; a
stacktrace `st` is an *exact* representation of `xs` when its entries
represent the evaluations of `xs` in order. (The draft only requires an
approximation, so this is the ideal an implementation approaches, not a
requirement.) -/
def Stacktrace.RepresentsExactly {Eval : Type} (evalOf : Nat → Eval) (st : Stacktrace)
    (xs : List Eval) : Prop :=
  st.map (fun e => e.repr.map evalOf) = xs.map some

/-- [stacktrace.general]/3: an exact representation has one entry per
evaluation of the invocation sequence, none of them empty. -/
theorem Stacktrace.RepresentsExactly.length_eq {Eval : Type} {evalOf : Nat → Eval}
    {st : Stacktrace} {xs : List Eval} (h : st.RepresentsExactly evalOf xs) :
    st.length = xs.length := by
  have := congrArg List.length h
  simpa using this

/-! ## [stacktrace.entry] Class `stacktrace_entry` -/

/-- [stacktrace.entry.cons]/1: `stacktrace_entry()`. *Postconditions*:
`*this` is empty. -/
def StacktraceEntry.empty : StacktraceEntry := ⟨none⟩

/-- [stacktrace.entry.overview]/1: whether the object is empty. -/
def StacktraceEntry.isEmpty (e : StacktraceEntry) : Bool := e.repr.isNone

/-- [stacktrace.entry.cons]/1: the postcondition of the default
constructor. -/
theorem StacktraceEntry.empty_isEmpty : StacktraceEntry.empty.isEmpty = true := rfl

/-- [stacktrace.entry.obs]/3: `explicit operator bool()`: `false` if and
only if `*this` is empty. -/
def StacktraceEntry.toBool (e : StacktraceEntry) : Bool := e.repr.isSome

/-- [stacktrace.entry.obs]/3 -/
theorem StacktraceEntry.toBool_eq_false_iff (e : StacktraceEntry) :
    e.toBool = false ↔ e.isEmpty = true := by
  cases e with | mk r => cases r <;> simp [toBool, isEmpty]

/-- [stacktrace.entry.cmp]/1: `operator==`: `true` if and only if `x` and
`y` represent the same stacktrace entry or both are empty. -/
def StacktraceEntry.eq (x y : StacktraceEntry) : Bool := x == y

/-- [stacktrace.entry.cmp]/1 -/
theorem StacktraceEntry.eq_iff (x y : StacktraceEntry) :
    x.eq y = true ↔
      (∃ f, x.repr = some f ∧ y.repr = some f) ∨ (x.isEmpty = true ∧ y.isEmpty = true) := by
  cases x with | mk a => cases y with | mk b =>
    cases a <;> cases b <;> simp [StacktraceEntry.eq, isEmpty] <;> exact eq_comm

/-- [cmp.concept], [stacktrace.entry.overview]/2: the laws of a three-way
comparison `cmp` yielding `strong_ordering` that is consistent with the
equality of the abstract state: a strict total order. -/
structure StrongOrder {α : Type} (cmp : α → α → Ordering) : Prop where
  /-- `(x <=> y) == 0` iff `x == y` (substitutability). -/
  eq_iff : ∀ x y, cmp x y = .eq ↔ x = y
  /-- `(x <=> y)` and `(y <=> x)` are opposite. -/
  swap : ∀ x y, (cmp x y).swap = cmp y x
  /-- `<` is transitive. -/
  lt_trans : ∀ x y z, cmp x y = .lt → cmp y z = .lt → cmp x z = .lt

/-- A `StrongOrder` is reflexive. -/
theorem StrongOrder.refl {α : Type} {cmp : α → α → Ordering} (h : StrongOrder cmp) (x : α) :
    cmp x x = .eq := (h.eq_iff x x).mpr rfl

/-- In a `StrongOrder`, `greater` is `less` with the operands swapped. -/
theorem StrongOrder.gt_iff {α : Type} {cmp : α → α → Ordering} (h : StrongOrder cmp) (x y : α) :
    cmp x y = .gt ↔ cmp y x = .lt := by
  rw [← h.swap x y]; cases cmp x y <;> simp [Ordering.swap]

/-- [cpp.predefined]: the source location that lexically contains the
expression or statement whose evaluation an entry represents: the
*presumed* name and line (as affected by `#line`) and the *actual* ones. -/
structure SourceInfo where
  /-- presumed name of the source file -/
  presumedFile : CppString
  /-- presumed (1-based) line number -/
  presumedLine : Nat
  /-- actual name of the source file -/
  actualFile : CppString
  /-- actual (1-based) line number -/
  actualLine : Nat

/-- [stacktrace.entry.query]/3,5: which of the two names `source_file`
reports. -/
inductive SourceNameKind where
  | presumed
  | actual
  deriving Repr, DecidableEq

/-- The file name of the given kind. -/
def SourceInfo.file (i : SourceInfo) : SourceNameKind → CppString
  | .presumed => i.presumedFile
  | .actual => i.actualFile

/-- The line number of the given kind. -/
def SourceInfo.line (i : SourceInfo) : SourceNameKind → Nat
  | .presumed => i.presumedLine
  | .actual => i.actualLine

/-- [stacktrace.entry.query]/2,4,6: outcome of a query function: a value,
or `bad_alloc` thrown because memory for the internal data structures or
the resulting string cannot be allocated. By the note in
[stacktrace.entry.query]/1 all other errors are treated as "no information
available" and do not throw, so there is no other failure. -/
inductive QueryResult (α : Type) where
  /-- normal return -/
  | value (a : α)
  /-- `throw bad_alloc` -/
  | badAlloc
  deriving Repr, DecidableEq

/-- [stacktrace.entry]: the implementation-defined and unspecified aspects
of `stacktrace_entry`. -/
structure StacktraceEntryImpl where
  /-- [stacktrace.entry.overview]: `native_handle_type`,
  implementation-defined. -/
  NativeHandle : Type
  /-- [stacktrace.entry.obs]/1-2: `native_handle()`; its semantics are
  implementation-defined. Being a function of the object's value, successive
  invocations for an unchanged object return identical values. -/
  nativeHandle : StacktraceEntry → NativeHandle
  /-- [cpp.predefined]: source information of the evaluation represented
  by a non-empty entry. -/
  sourceInfo : Nat → SourceInfo
  /-- Line numbers are 1-based. -/
  presumedLine_pos : ∀ f, 1 ≤ (sourceInfo f).presumedLine
  /-- Line numbers are 1-based. -/
  actualLine_pos : ∀ f, 1 ≤ (sourceInfo f).actualLine
  /-- Width of `uint_least32_t` ([cstdint.syn]): at least 32. -/
  uintLeast32Width : Nat
  /-- `uint_least32_t` has at least 32 bits. -/
  uintLeast32Width_ge : 32 ≤ uintLeast32Width
  /-- [stacktrace.entry.query]/2: `description()`: a description of the
  evaluation represented by the entry, or an empty string (the content is
  unspecified); or `bad_alloc`. -/
  description : StacktraceEntry → QueryResult CppString
  /-- [stacktrace.entry.query]/3: which name (presumed or actual)
  `source_file` reports for the entry, or `none` when no information is
  available (then the result is an empty string). -/
  fileKind : StacktraceEntry → Option SourceNameKind
  /-- An empty entry has no source information. -/
  fileKind_empty : fileKind StacktraceEntry.empty = none
  /-- [stacktrace.entry.query]/5: whether line information is available
  (otherwise `source_line` returns 0). -/
  lineAvailable : StacktraceEntry → Bool
  /-- [stacktrace.entry.overview]: `operator<=>`. -/
  cmp : StacktraceEntry → StacktraceEntry → Ordering
  /-- [stacktrace.entry.overview]/2: `stacktrace_entry` models
  `three_way_comparable<strong_ordering>`, consistently with `==`
  ([stacktrace.entry.cmp]/1). -/
  cmp_strong : StrongOrder cmp

/-- [stacktrace.entry.obs]/2: successive invocations of `native_handle`
for an unchanged object return identical values. -/
theorem StacktraceEntryImpl.nativeHandle_stable (I : StacktraceEntryImpl)
    (e₁ e₂ : StacktraceEntry) (h : e₁ = e₂) : I.nativeHandle e₁ = I.nativeHandle e₂ := by
  rw [h]

/-- [stacktrace.entry.query]/2: `description()` returns a description of
the evaluation represented by `*this`, or an empty string; it throws
`bad_alloc` only. The content of the description is unspecified. -/
def StacktraceEntryImpl.descriptionOf (I : StacktraceEntryImpl) (e : StacktraceEntry) :
    QueryResult CppString := I.description e

/-- [stacktrace.entry.query]/3-4: `source_file()`: the presumed or actual
name of the source file that lexically contains the expression or statement
whose evaluation is represented by `*this`, or an empty string; throws
`bad_alloc` when `allocFails`. -/
def StacktraceEntryImpl.sourceFile (I : StacktraceEntryImpl) (allocFails : Bool)
    (e : StacktraceEntry) : QueryResult CppString :=
  if allocFails then .badAlloc
  else match e.repr, I.fileKind e with
    | some f, some k => .value ((I.sourceInfo f).file k)
    | _, _ => .value []

/-- [stacktrace.entry.query]/5-6: `source_line()`: 0, or a 1-based line
number that lexically relates to the evaluation represented by `*this`: the
presumed line number if `source_file` returns the presumed name, the actual
one if it returns the actual name; throws `bad_alloc` when `allocFails`. -/
def StacktraceEntryImpl.sourceLine (I : StacktraceEntryImpl) (allocFails : Bool)
    (e : StacktraceEntry) : QueryResult Nat :=
  if allocFails then .badAlloc
  else match e.repr, I.fileKind e with
    | some f, some k => .value (if I.lineAvailable e then (I.sourceInfo f).line k else 0)
    | _, _ => .value 0

/-- [stacktrace.entry.query]/5: a nonzero `source_line()` is the line of
the same kind (presumed/actual) as the name `source_file()` returns. -/
theorem StacktraceEntryImpl.sourceLine_consistent (I : StacktraceEntryImpl)
    (e : StacktraceEntry) {n : Nat} (h : I.sourceLine false e = .value n) (hn : n ≠ 0) :
    ∃ f k, e.repr = some f ∧ I.sourceFile false e = .value ((I.sourceInfo f).file k) ∧
      n = (I.sourceInfo f).line k ∧ 1 ≤ n := by
  cases e with | mk r =>
  cases r with
  | none => simp [sourceLine] at h; omega
  | some f =>
    cases hk : I.fileKind ⟨some f⟩ with
    | none => simp [sourceLine, hk] at h; omega
    | some k =>
      simp only [sourceLine, hk, Bool.false_eq_true, ite_false, QueryResult.value.injEq] at h
      refine ⟨f, k, rfl, by simp [sourceFile, hk], ?_⟩
      split at h
      · subst h
        refine ⟨rfl, ?_⟩
        cases k
        · exact I.presumedLine_pos f
        · exact I.actualLine_pos f
      · omega

/-- [stacktrace.entry.query]/3,5: an empty entry reports an empty file
name and line 0. -/
theorem StacktraceEntryImpl.empty_source (I : StacktraceEntryImpl) :
    I.sourceFile false .empty = .value [] ∧ I.sourceLine false .empty = .value 0 := by
  simp [sourceFile, sourceLine, StacktraceEntry.empty]

/-- [stacktrace.entry.query]/2,4,6: the only exception a query throws is
`bad_alloc`, and only on allocation failure. -/
theorem StacktraceEntryImpl.source_no_throw (I : StacktraceEntryImpl) (e : StacktraceEntry) :
    I.sourceFile false e ≠ .badAlloc ∧ I.sourceLine false e ≠ .badAlloc := by
  constructor
  · simp only [sourceFile, Bool.false_eq_true, ite_false]; split <;> simp
  · simp only [sourceLine, Bool.false_eq_true, ite_false]; split <;> simp

/-- Sort key of the reference `<=>`: empty first, then by entry. -/
def StacktraceEntry.key (e : StacktraceEntry) : Nat :=
  match e.repr with
  | none => 0
  | some f => f + 1

/-- The sort key determines the entry. -/
theorem StacktraceEntry.key_injective {x y : StacktraceEntry} (h : x.key = y.key) : x = y := by
  cases x with | mk a => cases y with | mk b =>
    cases a <;> cases b <;> simp [key] at h <;> simp [h]

/-- [stacktrace.entry.overview]/2: a three-way comparison meeting the
requirement exists: comparing by `key`. -/
theorem StacktraceEntry.key_strongOrder :
    StrongOrder (fun x y : StacktraceEntry => compare x.key y.key) where
  eq_iff x y := by
    simp only [Nat.compare_eq_eq]
    exact ⟨key_injective, fun h => by rw [h]⟩
  swap x y := by simp [Nat.compare_swap]
  lt_trans x y z := by simp only [Nat.compare_eq_lt]; omega

end CppStd.Diagnostics.Part01
