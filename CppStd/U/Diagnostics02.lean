import CppStd.Core

/-!
# [debugging] Debugging

Formalization of draft `source/diagnostics.tex`, lines 2509–2604:
[debugging], [debugging.general], [debugging.syn], [debugging.utility].

The subclause specifies three functions. Two of them have
implementation-defined semantics (`breakpoint`, and the default version of
`is_debugger_present`), so the model is parameterized by an `Implementation`
that supplies them over an abstract program-execution state `σ`. The third,
`breakpoint_if_debugging`, is defined by the draft in terms of the other two
and is therefore an executable function here. `is_debugger_present` is
replaceable, so the program may supply the version that is actually called.
-/

namespace CppStd.Diagnostics02

/-! ## Execution vocabulary needed by the subclause -/

/-- How an invocation of a function completes. Owned by [intro.abstract],
[except.throw] and [support.start.term]; minimal local definition for
[debugging.utility], whose functions are all `noexcept` and one of which
(`breakpoint`, [debugging.utility]/1 note) can end the program abnormally. -/
inductive Completion (σ : Type) (α : Type) where
  /-- Normal return with a result and the execution state after the call. -/
  | returns (value : α) (state : σ)
  /-- Exit via an exception, with the state at the throw. -/
  | throws (state : σ)
  /-- Execution of the program ends (e.g. `std::terminate`, or abnormal
  termination). -/
  | ends
  deriving Repr, DecidableEq

namespace Completion

/-- [debugging.syn]: sequencing of a continuation after a call that returns;
a throw or program end propagates ([except.throw], minimal local model). -/
def bind {σ α β : Type} (c : Completion σ α) (k : α → σ → Completion σ β) : Completion σ β :=
  match c with
  | returns a s => k a s
  | throws s => throws s
  | ends => ends

/-- [debugging.syn]: every function of the header is declared `noexcept`.
Owned by [except.spec]/5: if an exception escapes a function with a
non-throwing exception specification, `std::terminate` is invoked. -/
def enforceNoexcept {σ α : Type} : Completion σ α → Completion σ α
  | throws _ => ends
  | c => c

/-- Whether the completion is an exit via an exception. -/
def isThrow {σ α : Type} : Completion σ α → Bool
  | throws _ => true
  | _ => false

/-- [debugging.syn]: a `noexcept` function never exits via an exception. -/
theorem enforceNoexcept_not_throw {σ α : Type} (c : Completion σ α) :
    (enforceNoexcept c).isThrow = false := by
  cases c <;> rfl

/-- [debugging.syn]: `noexcept` enforcement is idempotent. -/
theorem enforceNoexcept_idem {σ α : Type} (c : Completion σ α) :
    enforceNoexcept (enforceNoexcept c) = enforceNoexcept c := by
  cases c <;> rfl

/-- [debugging.syn]: a completion that is not a throw is unchanged by
`noexcept` enforcement. -/
theorem enforceNoexcept_of_not_throw {σ α : Type} (c : Completion σ α)
    (h : c.isThrow = false) : enforceNoexcept c = c := by
  cases c <;> first | rfl | cases h

end Completion

/-- A function definition over execution states `σ` returning `α`: a
precondition and a body. Used for the implementation-supplied default and
for program-supplied replacement definitions of `is_debugger_present`
([debugging.utility]/3–5). Preconditions are owned by
[structure.specifications]/3. -/
structure Definition (σ : Type) (α : Type) where
  /-- States in which the function may be called. -/
  pre : σ → Bool
  /-- Result of executing the body. -/
  body : σ → Completion σ α

namespace Definition

/-- [debugging.utility]/3 (*Required behavior*): "This function has no
preconditions." Required behavior constrains both the implementation's
default and any replacement supplied by the program
([structure.specifications]/3). -/
def NoPreconditions {σ α : Type} (d : Definition σ α) : Prop :=
  ∀ s, d.pre s = true

/-- Behavior class of calling a definition in state `s`: violating a
precondition is undefined behavior ([structure.specifications]/3,
[res.on.required]); otherwise the call is defined. -/
def callClass {σ α : Type} (d : Definition σ α) (s : σ) : BehaviorClass :=
  if d.pre s then .defined else .undefined

/-- [debugging.utility]/3: a definition meeting the required behavior can be
called in every state without undefined behavior. -/
theorem callClass_defined_of_noPreconditions {σ α : Type} (d : Definition σ α)
    (h : d.NoPreconditions) (s : σ) : d.callClass s = .defined := by
  simp [callClass, h s]

/-- [debugging.utility]/3, converse: a definition that is callable without
undefined behavior in every state has no preconditions. -/
theorem noPreconditions_iff_always_defined {σ α : Type} (d : Definition σ α) :
    d.NoPreconditions ↔ ∀ s, d.callClass s = .defined := by
  constructor
  · exact d.callClass_defined_of_noPreconditions
  · intro h s
    have := h s
    unfold callClass at this
    cases hp : d.pre s
    · simp [hp] at this
    · rfl

end Definition

/-! ## [debugging.syn] Header `<debugging>` synopsis -/

/-- [debugging.syn]: the functions declared by header `<debugging>`. -/
inductive Function where
  /-- `void breakpoint() noexcept;` -/
  | breakpoint
  /-- `void breakpoint_if_debugging() noexcept;` -/
  | breakpointIfDebugging
  /-- `bool is_debugger_present() noexcept;` -/
  | isDebuggerPresent
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of a header synopsis ([debugging.syn]). -/
structure Declaration where
  /-- Enclosing namespace. -/
  «namespace» : String
  /-- Declared name. -/
  name : String
  /-- Return type. -/
  returnType : Fundamental
  /-- Parameter types. -/
  params : List Fundamental
  /-- Whether the exception specification is non-throwing. -/
  isNoexcept : Bool
  /-- Whether the declaration is a freestanding item
  ([freestanding.item]/3). -/
  freestanding : Bool
  deriving Repr, DecidableEq

/-- [debugging.syn]: the declaration of each function, as written in the
synopsis. The leading comment `// all freestanding` makes every declaration
a freestanding item ([freestanding.item]/3). -/
def Function.declaration : Function → Declaration
  | .breakpoint =>
    { «namespace» := "std", name := "breakpoint", returnType := .void,
      params := [], isNoexcept := true, freestanding := true }
  | .breakpointIfDebugging =>
    { «namespace» := "std", name := "breakpoint_if_debugging", returnType := .void,
      params := [], isNoexcept := true, freestanding := true }
  | .isDebuggerPresent =>
    { «namespace» := "std", name := "is_debugger_present", returnType := .bool,
      params := [], isNoexcept := true, freestanding := true }

/-- [debugging.syn]: the functions in synopsis order. -/
def Function.all : List Function :=
  [.breakpoint, .breakpointIfDebugging, .isDebuggerPresent]

/-- [debugging.syn]: the synopsis of header `<debugging>`, in order. -/
def synopsis : List Declaration := Function.all.map Function.declaration

/-- [debugging.syn]: the function type of a declaration, in the shared type
vocabulary ([dcl.fct]). -/
def Declaration.type (d : Declaration) : CppType :=
  .function (QualType.unqual (.fundamental d.returnType))
    (d.params.map fun p => QualType.unqual (.fundamental p))
    false {} none d.isNoexcept

/-- [debugging.syn]: `Function.all` lists every function. -/
theorem Function.mem_all (f : Function) : f ∈ Function.all := by
  cases f <;> decide

/-- [debugging.syn]: "all freestanding" — every declaration of the header is
a freestanding item. -/
theorem synopsis_all_freestanding : ∀ d ∈ synopsis, d.freestanding = true := by decide

/-- [debugging.syn]: every function of the header is `noexcept`. -/
theorem synopsis_all_noexcept : ∀ d ∈ synopsis, d.isNoexcept = true := by decide

/-- [debugging.syn]: every function of the header is in namespace `std` and
takes no parameters. -/
theorem synopsis_all_std_nullary :
    ∀ d ∈ synopsis, d.«namespace» = "std" ∧ d.params = [] := by decide

/-- [debugging.syn]: the declared names are pairwise distinct. -/
theorem Function.declaration_name_injective (f g : Function)
    (h : f.declaration.name = g.declaration.name) : f = g := by
  cases f <;> cases g <;> first | rfl | (revert h; decide)

#guard synopsis.map (·.name) = ["breakpoint", "breakpoint_if_debugging", "is_debugger_present"]
#guard synopsis.map (·.returnType) = [.void, .void, .bool]
#guard synopsis.length = 3

/-- [debugging.syn]: `breakpoint` and `breakpoint_if_debugging` have type
`void() noexcept`. -/
example : Function.breakpoint.declaration.type =
    .function (QualType.unqual (.fundamental .void)) [] false {} none true := rfl

/-- [debugging.syn]: `is_debugger_present` has type `bool() noexcept`. -/
example : Function.isDebuggerPresent.declaration.type =
    .function (QualType.unqual (.fundamental .bool)) [] false {} none true := rfl

/-! ## [debugging.utility] Utility -/

/-- [debugging.utility]/5: which functions of the header are replaceable
([term.replaceable.function]). Only `is_debugger_present` is. -/
def Function.isReplaceable : Function → Bool
  | .isDebuggerPresent => true
  | _ => false

/-- [debugging.utility]/5: `is_debugger_present` is the unique replaceable
function of the header. -/
theorem Function.isReplaceable_iff (f : Function) :
    f.isReplaceable = true ↔ f = .isDebuggerPresent := by
  cases f <;> simp [Function.isReplaceable]

/-- How the semantics of each function are determined
([debugging.utility]/1, /2, /4): the semantics of `breakpoint` and the
default semantics of `is_debugger_present` are implementation-defined;
`breakpoint_if_debugging` is fully specified by its *Effects*. -/
def Function.semanticsClass : Function → BehaviorClass
  | .breakpoint => .implementationDefined
  | .breakpointIfDebugging => .defined
  | .isDebuggerPresent => .implementationDefined

/-- The implementation-defined choices of [debugging.utility], over the
implementation's notion of program-execution state `σ`. -/
structure Implementation (σ : Type) where
  /-- [debugging.utility]/1: "The semantics of this function are
  implementation-defined." (`breakpoint`). The draft imposes no constraint
  beyond the `noexcept` of the declaration, which `breakpoint` below
  enforces. -/
  breakpointSemantics : σ → Completion σ Unit
  /-- [debugging.utility]/4 (*Default behavior*): the implementation-defined
  default version of `is_debugger_present`. -/
  defaultIsDebuggerPresent : Definition σ Bool
  /-- [debugging.utility]/3: the default version meets the required
  behavior: it has no preconditions. -/
  default_noPreconditions : defaultIsDebuggerPresent.NoPreconditions

/-- The linkage specification of a declaration ([dcl.link]); minimal local
definition for [debugging.utility]/5. -/
inductive LanguageLinkage where
  | cpp | c | other (name : String)
  deriving Repr, DecidableEq

/-- The properties of a program's declaration of a replacement function that
[term.replaceable.function] (owned by [dcl.fct.def.replace]/1) constrains;
needed for [debugging.utility]/5. -/
structure ReplacementDeclaration where
  /-- Whether the declaration is `inline`. -/
  isInline : Bool
  /-- Whether the declaration is attached to the global module. -/
  attachedToGlobalModule : Bool
  /-- Its language linkage. -/
  languageLinkage : LanguageLinkage
  /-- Its return type. -/
  returnType : Fundamental
  /-- Whether it would be valid as a redeclaration of the declaration in the
  standard library header (decided by [basic.link] and [dcl.fct], outside
  this subclause). -/
  validRedeclaration : Bool
  deriving Repr, DecidableEq

/-- [debugging.utility]/5 with [dcl.fct.def.replace]/1: the conditions a
declaration of a replacement for `is_debugger_present` shall meet: not
inline, attached to the global module, C++ language linkage, the same return
type as the replaceable function (`bool`), and valid as a redeclaration of
the declaration in `<debugging>`. -/
def ReplacementDeclaration.ok (d : ReplacementDeclaration) : Bool :=
  !d.isInline && d.attachedToGlobalModule && d.languageLinkage == .cpp &&
  d.returnType == Function.isDebuggerPresent.declaration.returnType &&
  d.validRedeclaration

/-- [debugging.utility]/5 with [dcl.fct.def.replace]/1: a replacement
declaration violating the conditions makes the program ill-formed, "no
diagnostic is required". -/
def ReplacementDeclaration.conformance (d : ReplacementDeclaration) : Conformance :=
  if d.ok then .wellFormed else .illFormedNDR

/-- [debugging.utility]/5 with [dcl.fct.def.replace]/1, as a `Requirement`. -/
def ReplacementDeclaration.requirement (d : ReplacementDeclaration) : Requirement :=
  { holds := d.ok = true, onViolation := .illFormedNDR }

/-- [debugging.utility]/5: a violating replacement declaration is never
diagnosable-ill-formed; the only outcomes are well-formed or IFNDR. -/
theorem ReplacementDeclaration.conformance_ne_illFormed (d : ReplacementDeclaration) :
    d.conformance ≠ .illFormed := by
  unfold ReplacementDeclaration.conformance; split <;> decide

/-- [debugging.utility]/5: a well-formed replacement declaration returns
`bool`. -/
theorem ReplacementDeclaration.returnType_of_ok (d : ReplacementDeclaration)
    (h : d.ok = true) : d.returnType = .bool := by
  simp [ReplacementDeclaration.ok, Function.declaration] at h
  exact h.1.2

/-- [debugging.utility]/5: a replacement function for `is_debugger_present`
supplied by the program: its declaration and its definition. -/
structure Replacement (σ : Type) where
  /-- The program's declaration. -/
  declaration : ReplacementDeclaration
  /-- The program's definition. -/
  definition : Definition σ Bool

/-- [debugging.utility]/3, /5: what the draft requires of a replacement: the
declaration rules of [dcl.fct.def.replace]/1 and the *Required behavior* of
`is_debugger_present` (no preconditions). -/
structure Replacement.Valid {σ : Type} (r : Replacement σ) : Prop where
  /-- [dcl.fct.def.replace]/1. -/
  declaration_ok : r.declaration.ok = true
  /-- [debugging.utility]/3. -/
  noPreconditions : r.definition.NoPreconditions

/-- A program, as far as [debugging.utility] is concerned: it may supply a
replacement for `is_debugger_present` ([debugging.utility]/5). The
one-definition rule ([basic.def.odr], [dcl.fct.def.replace]/1 note) allows
at most one, hence `Option`. -/
structure Program (σ : Type) where
  /-- The replacement function, if the program provides one. -/
  replacement : Option (Replacement σ)

/-- [debugging.utility]/5: translation-time status of the program with
respect to its replacement, if any. -/
def Program.conformance {σ : Type} (P : Program σ) : Conformance :=
  match P.replacement with
  | none => .wellFormed
  | some r => r.declaration.conformance

/-- [debugging.utility]/5: a program that supplies no replacement is
well-formed as far as this subclause is concerned. -/
theorem Program.conformance_none {σ : Type} :
    (Program.mk (σ := σ) none).conformance = .wellFormed := rfl

section Semantics
variable {σ : Type} (I : Implementation σ) (P : Program σ)

/-- [debugging.utility]/5 with [dcl.fct.def.replace]/1: "The replacement
function is used instead of the default version supplied by the
implementation." The definition of `is_debugger_present` in effect for the
program. -/
def isDebuggerPresentDefinition : Definition σ Bool :=
  match P.replacement with
  | some r => r.definition
  | none => I.defaultIsDebuggerPresent

/-- [debugging.utility]/1: `void breakpoint() noexcept;` — the
implementation-defined semantics, under the `noexcept` of the declaration
([debugging.syn]). -/
def breakpoint (s : σ) : Completion σ Unit :=
  (I.breakpointSemantics s).enforceNoexcept

/-- [debugging.utility]/3–5: `bool is_debugger_present() noexcept;` — a call
executes the definition in effect (replacement if the program supplies one,
otherwise the implementation-defined default), under `noexcept`. -/
def isDebuggerPresent (s : σ) : Completion σ Bool :=
  ((isDebuggerPresentDefinition I P).body s).enforceNoexcept

/-- [debugging.utility]/2: `void breakpoint_if_debugging() noexcept;` —
*Effects*: equivalent to `if (is_debugger_present()) breakpoint();`. -/
def breakpointIfDebugging (s : σ) : Completion σ Unit :=
  ((isDebuggerPresent I P s).bind fun present s' =>
    if present then breakpoint I s' else .returns () s').enforceNoexcept

/-- [debugging.utility]/3: behavior class of a call to
`is_debugger_present` in state `s`. -/
def isDebuggerPresentCallClass (s : σ) : BehaviorClass :=
  (isDebuggerPresentDefinition I P).callClass s

/-- [debugging.utility]/5: with no replacement the default version is
called. -/
theorem isDebuggerPresentDefinition_default (h : P.replacement = none) :
    isDebuggerPresentDefinition I P = I.defaultIsDebuggerPresent := by
  simp [isDebuggerPresentDefinition, h]

/-- [debugging.utility]/5: a replacement, when supplied, is used instead of
the default version. -/
theorem isDebuggerPresentDefinition_replaced (r : Replacement σ)
    (h : P.replacement = some r) :
    isDebuggerPresentDefinition I P = r.definition := by
  simp [isDebuggerPresentDefinition, h]

/-- [debugging.utility]/3: if the program's replacement (if any) meets the
required behavior, the definition in effect has no preconditions. -/
theorem isDebuggerPresentDefinition_noPreconditions
    (h : ∀ r, P.replacement = some r → r.Valid) :
    (isDebuggerPresentDefinition I P).NoPreconditions := by
  unfold isDebuggerPresentDefinition
  cases hr : P.replacement with
  | none => exact I.default_noPreconditions
  | some r => exact (h r hr).noPreconditions

/-- [debugging.utility]/3: under the same hypothesis, calling
`is_debugger_present` is never undefined behavior, in any state. -/
theorem isDebuggerPresentCallClass_defined
    (h : ∀ r, P.replacement = some r → r.Valid) (s : σ) :
    isDebuggerPresentCallClass I P s = .defined :=
  Definition.callClass_defined_of_noPreconditions _
    (isDebuggerPresentDefinition_noPreconditions I P h) s

/-- [debugging.syn]: `breakpoint` never exits via an exception. -/
theorem breakpoint_not_throw (s : σ) : (breakpoint I s).isThrow = false :=
  Completion.enforceNoexcept_not_throw _

/-- [debugging.syn]: `is_debugger_present` never exits via an exception,
whatever the replacement does. -/
theorem isDebuggerPresent_not_throw (s : σ) : (isDebuggerPresent I P s).isThrow = false :=
  Completion.enforceNoexcept_not_throw _

/-- [debugging.syn]: `breakpoint_if_debugging` never exits via an
exception. -/
theorem breakpointIfDebugging_not_throw (s : σ) :
    (breakpointIfDebugging I P s).isThrow = false :=
  Completion.enforceNoexcept_not_throw _

/-- [debugging.utility]/2: the outer `noexcept` of `breakpoint_if_debugging`
adds nothing to the equivalent code, since both callees are `noexcept`. -/
theorem breakpointIfDebugging_eq (s : σ) :
    breakpointIfDebugging I P s =
      (isDebuggerPresent I P s).bind fun present s' =>
        if present then breakpoint I s' else .returns () s' := by
  unfold breakpointIfDebugging
  apply Completion.enforceNoexcept_of_not_throw
  unfold isDebuggerPresent
  cases (isDebuggerPresentDefinition I P).body s with
  | returns b s' =>
    cases b
    · rfl
    · exact breakpoint_not_throw I s'
  | throws _ => rfl
  | ends => rfl

/-- [debugging.utility]/2: if `is_debugger_present()` returns `true`,
`breakpoint_if_debugging()` behaves as `breakpoint()` called in the state
left by that query. -/
theorem breakpointIfDebugging_of_present (s s' : σ)
    (h : isDebuggerPresent I P s = .returns true s') :
    breakpointIfDebugging I P s = breakpoint I s' := by
  rw [breakpointIfDebugging_eq, h]; rfl

/-- [debugging.utility]/2: if `is_debugger_present()` returns `false`,
`breakpoint_if_debugging()` returns without calling `breakpoint()`; its only
effects are those of the query. -/
theorem breakpointIfDebugging_of_absent (s s' : σ)
    (h : isDebuggerPresent I P s = .returns false s') :
    breakpointIfDebugging I P s = .returns () s' := by
  rw [breakpointIfDebugging_eq, h]; rfl

/-- [debugging.utility]/2: if the call to `is_debugger_present()` ends the
program (e.g. a replacement that throws through `noexcept`),
`breakpoint_if_debugging()` does too and `breakpoint()` is not called. -/
theorem breakpointIfDebugging_of_ends (s : σ)
    (h : isDebuggerPresent I P s = .ends) :
    breakpointIfDebugging I P s = .ends := by
  rw [breakpointIfDebugging_eq, h]; rfl

/-- [debugging.utility]/2: `breakpoint_if_debugging` is determined by the
other two functions — implementations and programs that agree on
`breakpoint` and `is_debugger_present` agree on it. -/
theorem breakpointIfDebugging_congr (I' : Implementation σ) (P' : Program σ)
    (hb : ∀ s, breakpoint I s = breakpoint I' s)
    (hq : ∀ s, isDebuggerPresent I P s = isDebuggerPresent I' P' s) (s : σ) :
    breakpointIfDebugging I P s = breakpointIfDebugging I' P' s := by
  rw [breakpointIfDebugging_eq, breakpointIfDebugging_eq, hq]
  congr 1
  funext present s'
  rw [hb]

/-- [debugging.utility]/2, /5: because the *Effects* call
`is_debugger_present()`, replacing that function changes
`breakpoint_if_debugging`: with a replacement that always returns `true`
without side effects, it is `breakpoint`. -/
theorem breakpointIfDebugging_replaced_true (r : Replacement σ)
    (h : P.replacement = some r) (hr : ∀ s, r.definition.body s = .returns true s) :
    breakpointIfDebugging I P = breakpoint I := by
  funext s
  apply breakpointIfDebugging_of_present
  simp [isDebuggerPresent, isDebuggerPresentDefinition, h, hr, Completion.enforceNoexcept]

/-- [debugging.utility]/2, /5: with a replacement that always returns
`false` without side effects, `breakpoint_if_debugging` does nothing. -/
theorem breakpointIfDebugging_replaced_false (r : Replacement σ)
    (h : P.replacement = some r) (hr : ∀ s, r.definition.body s = .returns false s) :
    breakpointIfDebugging I P = fun s => .returns () s := by
  funext s
  apply breakpointIfDebugging_of_absent
  simp [isDebuggerPresent, isDebuggerPresentDefinition, h, hr, Completion.enforceNoexcept]

end Semantics

/-! ## A sample implementation following the notes of [debugging.utility]

The notes are not normative; this instance shows that the parameters can be
instantiated as the notes intend and checks the specified functions on it. -/

namespace Sample

/-- Sample execution state for the notes of [debugging.utility]/1 and /4:
whether a debugger is tracing the program, and how many times execution has
been halted and then resumed by the debugger. -/
structure State where
  /-- A debugger is tracing the program. -/
  traced : Bool
  /-- Number of halts handed to the debugger and resumed. -/
  halts : Nat
  deriving Repr, DecidableEq

/-- Sample implementation following the notes: `breakpoint` halts and is
resumed "as if the function was not invoked" when a debugger is present
([debugging.utility]/1 note; the halt is recorded only in the debugger-side
counter), and ends the program abnormally otherwise; the default
`is_debugger_present` is an immediate, uncached query
([debugging.utility]/4 note). -/
def impl : Implementation State where
  breakpointSemantics s :=
    if s.traced then .returns () { s with halts := s.halts + 1 } else .ends
  defaultIsDebuggerPresent := { pre := fun _ => true, body := fun s => .returns s.traced s }
  default_noPreconditions := fun _ => rfl

/-- A program without a replacement ([debugging.utility]/5). -/
def plain : Program State := { replacement := none }

/-- A well-formed replacement declaration ([dcl.fct.def.replace]/1). -/
def goodDecl : ReplacementDeclaration :=
  { isInline := false, attachedToGlobalModule := true, languageLinkage := .cpp,
    returnType := .bool, validRedeclaration := true }

/-- A program replacing `is_debugger_present` with a function that always
returns `v` ([debugging.utility]/5). -/
def replacing (v : Bool) : Program State :=
  { replacement := some
      { declaration := goodDecl
        definition := { pre := fun _ => true, body := fun s => .returns v s } } }

/-- A program whose replacement exits via an exception; the `noexcept` of
[debugging.syn] turns this into program termination. -/
def throwing : Program State :=
  { replacement := some
      { declaration := goodDecl
        definition := { pre := fun _ => true, body := fun s => .throws s } } }

/-- The replacement of `replacing v` satisfies [debugging.utility]/3 and
[dcl.fct.def.replace]/1. -/
theorem replacing_valid (v : Bool) :
    ∀ r, (replacing v).replacement = some r → r.Valid := by
  intro r h
  cases h
  exact ⟨rfl, fun _ => rfl⟩

-- [debugging.utility]/1, /4: the sample semantics.
#guard breakpoint impl ⟨true, 0⟩ = .returns () ⟨true, 1⟩
#guard breakpoint impl ⟨false, 0⟩ = .ends
#guard isDebuggerPresent impl plain ⟨true, 3⟩ = .returns true ⟨true, 3⟩
#guard isDebuggerPresent impl plain ⟨false, 3⟩ = .returns false ⟨false, 3⟩

-- [debugging.utility]/2: `if (is_debugger_present()) breakpoint();`
#guard breakpointIfDebugging impl plain ⟨true, 0⟩ = .returns () ⟨true, 1⟩
#guard breakpointIfDebugging impl plain ⟨false, 0⟩ = .returns () ⟨false, 0⟩

-- [debugging.utility]/5: the replacement is used instead of the default.
#guard isDebuggerPresent impl (replacing true) ⟨false, 0⟩ = .returns true ⟨false, 0⟩
#guard breakpointIfDebugging impl (replacing false) ⟨true, 0⟩ = .returns () ⟨true, 0⟩
#guard breakpointIfDebugging impl (replacing true) ⟨false, 0⟩ = .ends
#guard breakpointIfDebugging impl (replacing true) ⟨true, 4⟩ = .returns () ⟨true, 5⟩

-- [debugging.syn]: `noexcept`.
#guard isDebuggerPresent impl throwing ⟨true, 0⟩ = .ends
#guard breakpointIfDebugging impl throwing ⟨true, 0⟩ = .ends

-- [debugging.utility]/5, [dcl.fct.def.replace]/1: replacement declarations.
#guard goodDecl.conformance = .wellFormed
#guard (replacing true).conformance = .wellFormed
#guard plain.conformance = .wellFormed
#guard ({ goodDecl with isInline := true }).conformance = .illFormedNDR
#guard ({ goodDecl with attachedToGlobalModule := false }).conformance = .illFormedNDR
#guard ({ goodDecl with languageLinkage := .c }).conformance = .illFormedNDR
#guard ({ goodDecl with returnType := .int }).conformance = .illFormedNDR
#guard ({ goodDecl with validRedeclaration := false }).conformance = .illFormedNDR

end Sample

end CppStd.Diagnostics02
