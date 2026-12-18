import CppStd.Core
import CppStd.Diagnostics.Part02.General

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

namespace CppStd.Diagnostics.Part02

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

/-! ## [debugging.general] General

[debugging.general]/1: "Subclause [debugging] describes functionality to introspect
and interact with the execution of the program." The scope paragraph is captured as
the data it states: what the subclause covers (the header `<debugging>` and its
functions), which kinds of functionality it describes (`Capability`), and which
facility provides which kind; and, from the note, how a program tracing the
execution (a `Tracer`) determines the semantics of the facilities. -/

/-- [debugging.general]/1: the scope of subclause [debugging], as data: the
header whose contents the subclause describes ([debugging.syn]), the
functionality it describes (one entry per function of the header), and the
kinds of functionality it describes. -/
structure Scope where
  /-- The header whose contents the subclause describes. -/
  header : String
  /-- The functionality described: the functions of the header. -/
  facilities : List Function
  /-- The kinds of functionality described. -/
  capabilities : List Capability
  deriving Repr, DecidableEq

/-- [debugging.general]/1, [debugging.syn]: subclause [debugging] describes
header `<debugging>`, whose functionality introspects and interacts with the
execution of the program. -/
def debuggingScope : Scope where
  header := "<debugging>"
  facilities := Function.all
  capabilities := Capability.all

/-- [debugging.general]/1 with [debugging.syn]: the functionality the
subclause describes is exactly the synopsis of the header. -/
theorem debuggingScope_synopsis :
    debuggingScope.facilities.map Function.declaration = synopsis := rfl

/-- [debugging.general]/1 with [debugging.syn]: every facility in scope is
declared in namespace `std`, takes no arguments, is `noexcept`, and is a
freestanding item. -/
theorem debuggingScope_declarations_ok :
    ∀ d ∈ debuggingScope.facilities.map Function.declaration,
      d.«namespace» = "std" ∧ d.params = [] ∧ d.isNoexcept = true ∧ d.freestanding = true := by
  intro d hd
  have h1 := synopsis_all_std_nullary d hd
  have h2 := synopsis_all_noexcept d hd
  have h3 := synopsis_all_freestanding d hd
  exact ⟨h1.1, h1.2, h2, h3⟩

/-- [debugging.general]/1: the subclause describes both kinds of
functionality, introspection and interaction. -/
theorem debuggingScope_capabilities : debuggingScope.capabilities = Capability.all := rfl

/-- [debugging.general]/1: which of the two kinds of functionality each
facility of the header provides. `breakpoint` interacts with the execution;
`is_debugger_present` introspects it; `breakpoint_if_debugging`, being
equivalent to `if (is_debugger_present()) breakpoint();` ([debugging.utility]/2),
does both. -/
def Function.capabilities : Function → Capability → Bool
  | .breakpoint, .interact => true
  | .breakpoint, _ => false
  | .isDebuggerPresent, .introspect => true
  | .isDebuggerPresent, _ => false
  | .breakpointIfDebugging, _ => true

/-- [debugging.general]/1: the functions each facility is specified in terms
of. Only `breakpoint_if_debugging` has an *Effects* clause that calls other
functions of the header ([debugging.utility]/2). -/
def Function.callees : Function → List Function
  | .breakpointIfDebugging => [.isDebuggerPresent, .breakpoint]
  | _ => []

/-- [debugging.general]/1: every facility in scope provides at least one of
the kinds of functionality the subclause describes. -/
theorem debuggingScope_facility_provides (f : Function)
    (hf : f ∈ debuggingScope.facilities) :
    ∃ c ∈ debuggingScope.capabilities, f.capabilities c = true := by
  cases f
  · exact ⟨.interact, Capability.mem_all _, rfl⟩
  · exact ⟨.introspect, Capability.mem_all _, rfl⟩
  · exact ⟨.introspect, Capability.mem_all _, rfl⟩

/-- [debugging.general]/1: every capability provided by a facility in scope is
one of the kinds of functionality the subclause describes. -/
theorem debuggingScope_capabilities_subset :
    ∀ f ∈ debuggingScope.facilities, ∀ c, f.capabilities c = true → c ∈ debuggingScope.capabilities := by
  intro f hf c hc
  cases c
  · simp only [debuggingScope_capabilities, Capability.all]
    cases f <;> cases hc <;> decide
  · simp only [debuggingScope_capabilities, Capability.all]
    cases f <;> cases hc <;> decide

/-- [debugging.general]/1: conversely, each kind of functionality in scope is
provided by some facility of the subclause. -/
theorem debuggingScope_capability_provided (c : Capability)
    (hc : c ∈ debuggingScope.capabilities) :
    ∃ f ∈ debuggingScope.facilities, f.capabilities c = true := by
  cases c
  · exact ⟨.isDebuggerPresent, Function.mem_all _, rfl⟩
  · exact ⟨.breakpoint, Function.mem_all _, rfl⟩

/-- [debugging.general]/1: `breakpoint_if_debugging` is the only facility
that both introspects and interacts with the execution. -/
theorem capabilities_both_iff (f : Function) :
    f.capabilities .introspect = true ∧ f.capabilities .interact = true ↔
      f = Function.breakpointIfDebugging := by
  cases f <;> simp [Function.capabilities]

/-- [debugging.general]/1 with [debugging.syn]: a facility that interacts
with the execution returns nothing (`void`): the interaction consists in
what happens to the execution, not in a value handed back to the caller. -/
theorem capabilities_interact_returnType (f : Function)
    (h : f.capabilities .interact = true) : f.declaration.returnType = .void := by
  cases f <;> simp [Function.capabilities] at h <;> rfl

/-- [debugging.general]/1 with [debugging.syn]: `is_debugger_present` is the
only facility that returns information about the execution. -/
theorem capabilities_introspect_only_iff (f : Function) :
    (f.capabilities .introspect = true ∧ f.capabilities .interact = false) ↔
      f.declaration.returnType = .bool := by
  cases f <;> simp [Function.capabilities, Function.declaration] <;> rfl

/-- [debugging.general]/1, [debugging.utility]/2: the kinds of functionality
`breakpoint_if_debugging` provides are exactly those of the facilities its
*Effects* clause calls: it introspects because it calls
`is_debugger_present()` and interacts because it calls `breakpoint()`. -/
theorem breakpointIfDebugging_capabilities_eq_callees (c : Capability) :
    Function.breakpointIfDebugging.capabilities c =
      (Function.breakpointIfDebugging.callees.any fun g => g.capabilities c) := by
  cases c <;> decide

/-- [debugging.general]/1: the execution of a facility in state `s`, as the
`Completion` of its call; `void` results are generalized away so that the
facilities can be compared uniformly. -/
def facilitySemantics (I : Implementation σ) (P : Program σ) (f : Function) (s : σ) :
    Completion σ (match f with
      | .breakpoint => Unit
      | .breakpointIfDebugging => Unit
      | .isDebuggerPresent => Bool) :=
  match f with
  | .breakpoint => breakpoint I s
  | .breakpointIfDebugging => breakpointIfDebugging I P s
  | .isDebuggerPresent => isDebuggerPresent I P s

/-- [debugging.general]/1 with [debugging.utility]/2: the behavior of
`breakpoint_if_debugging` is determined by the facilities it is specified in
terms of, so two implementations and programs that agree on those agree on
every facility of the header. -/
theorem facilities_congr {σ : Type} (I : Implementation σ) (P : Program σ) (I' : Implementation σ) (P' : Program σ)
    (hb : ∀ s, breakpoint I s = breakpoint I' s)
    (hq : ∀ s, isDebuggerPresent I P s = isDebuggerPresent I' P' s) :
    ∀ (f : Function) (s : σ), facilitySemantics I P f s = facilitySemantics I' P' f s := by
  intro f s
  cases f
  · exact hb s
  · exact breakpointIfDebugging_congr I P I' P' hb hq s
  · exact hq s

/-! ### The tracing program of the note

[debugging.general]/1 note: "The facilities provided by the debugging
functionality interact with a program that could be tracing the execution of
a C++ program, such as a debugger." Every tracer yields an implementation
whose facilities interact with it exactly as the notes of [debugging.utility]/1
and /4 describe. -/

/-- [debugging.utility]/1 note: a handoff to the tracing program, as the
completion of the call that handed execution to it: resumption is a normal
return and termination is the end of the program. -/
def Handoff.toCompletion {σ : Type} : Handoff σ → Completion σ Unit
  | .resume s => .returns () s
  | .terminate => .ends

/-- [debugging.general]/1 note: a handoff completion never exits via an
exception, so `noexcept` enforcement leaves it unchanged. -/
theorem Handoff.toCompletion_not_throw {σ : Type} (h : Handoff σ) :
    (h.toCompletion).isThrow = false := by
  cases h <;> rfl

/-- [debugging.general]/1 note with [debugging.utility]/1 and /4 notes: the
implementation in which the facilities interact with the tracing program
`t`. `breakpoint` ends the program when no tracer is present, and otherwise
hands execution to the tracer; the default `is_debugger_present` is the
tracer's immediate, uncached query, leaving the state unchanged. -/
def Tracer.toImplementation {σ : Type} (t : Tracer σ) : Implementation σ where
  breakpointSemantics s := if t.present s then (t.handoff s).toCompletion else .ends
  defaultIsDebuggerPresent := { pre := fun _ => true, body := fun s => .returns (t.query s) s }
  default_noPreconditions := fun _ => rfl

/-- [debugging.utility]/1 note with [debugging.general]/1 note: under a
tracer-derived implementation, `breakpoint` hands execution to the tracer
when it is present and otherwise ends the program. -/
theorem breakpoint_toImplementation {σ : Type} (t : Tracer σ) (s : σ) :
    breakpoint t.toImplementation s =
      if t.present s then (t.handoff s).toCompletion else .ends := by
  simp only [breakpoint, Tracer.toImplementation]
  split
  · rw [Completion.enforceNoexcept_of_not_throw _ (Handoff.toCompletion_not_throw _)]
  · rfl

/-- [debugging.utility]/1 note: "If there is no debugger present, execution
of the program can end abnormally" — with no tracer present, `breakpoint`
ends the program. -/
theorem breakpoint_toImplementation_absent {σ : Type} (t : Tracer σ) (s : σ)
    (h : t.present s = false) : breakpoint t.toImplementation s = .ends := by
  rw [breakpoint_toImplementation, h]; rfl

/-- [debugging.utility]/1 note: when the tracer terminates the program, so
does `breakpoint`. -/
theorem breakpoint_toImplementation_terminate {σ : Type} (t : Tracer σ) (s : σ)
    (h : t.present s = true) (ht : t.handoff s = .terminate) :
    breakpoint t.toImplementation s = .ends := by
  rw [breakpoint_toImplementation, h, ht]; rfl

/-- [debugging.utility]/1 note: "the debugger resumes execution of the
program as if the function was not invoked" — when the tracer resumes the
program in the state it was handed it, `breakpoint` returns normally in that
very state: as if it had not been invoked. -/
theorem breakpoint_toImplementation_resume_same {σ : Type} (t : Tracer σ) (s : σ)
    (h : t.present s = true) (hr : t.handoff s = .resume s) :
    breakpoint t.toImplementation s = .returns () s := by
  rw [breakpoint_toImplementation, h, hr]; rfl

/-- [debugging.utility]/1 note: in general the tracer resumes execution in
whatever state it chooses; `breakpoint` returns normally there. -/
theorem breakpoint_toImplementation_resume {σ : Type} (t : Tracer σ) (s s' : σ)
    (h : t.present s = true) (hr : t.handoff s = .resume s') :
    breakpoint t.toImplementation s = .returns () s' := by
  rw [breakpoint_toImplementation, h, hr]; rfl

/-- [debugging.utility]/1 note: a call to `breakpoint` under a tracer-derived
implementation is either a normal return (after resumption) or the end of the
program (by the tracer, or for want of one); it never exits via an exception. -/
theorem breakpoint_toCompletion {σ : Type} (t : Tracer σ) (s : σ) :
    ∃ s', breakpoint t.toImplementation s = .returns () s' ∨
      breakpoint t.toImplementation s = .ends := by
  rw [breakpoint_toImplementation]
  split
  · cases t.handoff s with
    | resume r => exact ⟨r, .inl rfl⟩
    | terminate => exact ⟨s, .inr rfl⟩
  · exact ⟨s, .inr rfl⟩

/-- [debugging.utility]/4 note with [debugging.general]/1 note: the default
`is_debugger_present` under a tracer-derived implementation is the tracer's
query: it returns whether the program is being traced, in the current state,
and changes nothing. -/
theorem isDebuggerPresent_toImplementation {σ : Type} (t : Tracer σ) (s : σ) :
    isDebuggerPresent t.toImplementation (Program.mk (σ := σ) none) s =
      .returns (t.query s) s := by
  simp [isDebuggerPresent, isDebuggerPresentDefinition, Tracer.toImplementation,
    Completion.enforceNoexcept]

/-- [debugging.utility]/4 note with [debugging.general]/1 note: the query
answers `true` exactly when the program is being traced. -/
theorem isDebuggerPresent_toImplementation_iff {σ : Type} (t : Tracer σ) (s : σ)
    (b : Bool) : isDebuggerPresent t.toImplementation (Program.mk (σ := σ) none) s =
      .returns b s ↔ b = t.present s := by
  rw [isDebuggerPresent_toImplementation]
  cases b <;> simp [Tracer.query]

/-- [debugging.general]/1: introspection does not interact with the
execution: a call to `is_debugger_present` that returns, returns in the state
it was made in, and it never ends the program, whatever the tracer. -/
theorem isDebuggerPresent_toImplementation_not_ends {σ : Type} (t : Tracer σ) (s : σ) :
    isDebuggerPresent t.toImplementation (Program.mk (σ := σ) none) s ≠ .ends := by
  rw [isDebuggerPresent_toImplementation]
  intro h
  cases h

/-- [debugging.general]/1 note with [debugging.utility]/2: under a
tracer-derived implementation, `breakpoint_if_debugging` introspects the
execution and interacts with it only if the tracer is present: without a
tracer it is a no-op, with one it is `breakpoint`. -/
theorem breakpointIfDebugging_toImplementation {σ : Type} (t : Tracer σ) (s : σ) :
    breakpointIfDebugging t.toImplementation (Program.mk (σ := σ) none) s =
      if t.present s then (t.handoff s).toCompletion else .returns () s := by
  have hq := isDebuggerPresent_toImplementation (σ := σ) t s
  simp only [Tracer.query] at hq
  cases Bool.eq_false_or_eq_true (t.present s) with
  | inl ht =>
    rw [ht] at hq
    rw [breakpointIfDebugging_of_present _ _ _ _ hq, breakpoint_toImplementation, ht]
    rfl
  | inr hf =>
    rw [hf] at hq
    rw [breakpointIfDebugging_of_absent _ _ _ _ hq, hf]
    rfl

/-- [debugging.general]/1: `breakpoint_if_debugging` interacts with the
execution (hands it to the tracer, possibly ending the program) only when
its introspection reports a tracer; otherwise it leaves the state unchanged. -/
theorem breakpointIfDebugging_toImplementation_of_absent {σ : Type} (t : Tracer σ) (s : σ)
    (h : t.present s = false) :
    breakpointIfDebugging t.toImplementation (Program.mk (σ := σ) none) s =
      .returns () s := by
  rw [breakpointIfDebugging_toImplementation, h]; rfl

theorem breakpointIfDebugging_toImplementation_of_present {σ : Type} (t : Tracer σ) (s : σ)
    (h : t.present s = true) :
    breakpointIfDebugging t.toImplementation (Program.mk (σ := σ) none) s =
      breakpoint t.toImplementation s := by
  rw [breakpointIfDebugging_toImplementation, breakpoint_toImplementation, h]
  rfl

/-- [debugging.general]/1: every tracer gives an implementation meeting the
*Required behavior* of `is_debugger_present` ([debugging.utility]/3): the
tracer's query has no preconditions. -/
theorem tracer_implementation_noPreconditions {σ : Type} (t : Tracer σ) :
    (t.toImplementation.defaultIsDebuggerPresent).NoPreconditions :=
  t.toImplementation.default_noPreconditions

/-- [debugging.general]/1: the facilities interact with the tracer only: two
tracers that agree on where the program is traced and on how they respond to
a handoff yield the same implementation. -/
theorem Tracer.toImplementation_congr {σ : Type} (t t' : Tracer σ)
    (hp : ∀ s, t.present s = t'.present s)
    (hh : ∀ s, t.handoff s = t'.handoff s) :
    t.toImplementation = t'.toImplementation := by
  rw [Tracer.ext t t' hp hh]

/-- [debugging.general]/1: with no tracer ever present, `breakpoint` always
ends the program, `is_debugger_present` always answers `false`, and
`breakpoint_if_debugging` never interacts. -/
theorem facilities_absent {σ : Type} [Inhabited σ] (s : σ) :
    breakpoint (Tracer.absent σ).toImplementation s = .ends ∧
    isDebuggerPresent (Tracer.absent σ).toImplementation (Program.mk (σ := σ) none) s =
      .returns false s ∧
    breakpointIfDebugging (Tracer.absent σ).toImplementation (Program.mk (σ := σ) none) s =
      .returns () s := by
  refine ⟨breakpoint_toImplementation_absent _ s (Tracer.absent_present σ s), ?_, ?_⟩
  · rw [isDebuggerPresent_toImplementation]; rfl
  · rw [breakpointIfDebugging_toImplementation_of_absent _ s (Tracer.absent_present σ s)]

/-- [debugging.general]/1: with a tracer always present that resumes the
program unchanged, `breakpoint` returns as if it had not been invoked,
`is_debugger_present` always answers `true`, and `breakpoint_if_debugging`
is `breakpoint`. -/
theorem facilities_transparent {σ : Type} (s : σ) :
    breakpoint (Tracer.transparent σ).toImplementation s = .returns () s ∧
    isDebuggerPresent (Tracer.transparent σ).toImplementation (Program.mk (σ := σ) none) s =
      .returns true s ∧
    breakpointIfDebugging (Tracer.transparent σ).toImplementation (Program.mk (σ := σ) none) s =
      .returns () s := by
  refine ⟨breakpoint_toImplementation_resume_same _ s (Tracer.transparent_present σ s)
    (Tracer.transparent_handoff σ s), ?_, ?_⟩
  · rw [isDebuggerPresent_toImplementation]; rfl
  · rw [breakpointIfDebugging_toImplementation_of_present _ s (Tracer.transparent_present σ s),
      breakpoint_toImplementation_resume_same _ s (Tracer.transparent_present σ s)
        (Tracer.transparent_handoff σ s)]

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

-- [debugging.general]/1 note: the sample implementation is the one derived
-- from a tracer that is present exactly when `traced` and always resumes the
-- program, counting the halt on the debugger side.
example : Sample.impl =
    (Tracer.mk (fun s => s.traced) fun s => .resume { s with halts := s.halts + 1 }).toImplementation :=
  rfl

-- [debugging.general]/1: the scope of the subclause.
#guard debuggingScope.header = "<debugging>"
#guard debuggingScope.facilities.map Function.declaration = synopsis
#guard debuggingScope.capabilities = [.introspect, .interact]
#guard Function.breakpoint.capabilities .interact = true
#guard Function.breakpoint.capabilities .introspect = false
#guard Function.isDebuggerPresent.capabilities .introspect = true
#guard Function.isDebuggerPresent.capabilities .interact = false
#guard Function.breakpointIfDebugging.capabilities .introspect = true
#guard Function.breakpointIfDebugging.capabilities .interact = true
#guard Function.breakpointIfDebugging.callees = [.isDebuggerPresent, .breakpoint]

/-- A program without a replacement ([debugging.utility]/5). -/
def plain : Program State := { replacement := none }

-- [debugging.general]/1 note: the facilities under a tracer that is never
-- present (execution can end abnormally; no interaction) and under one that is
-- always present and resumes unchanged (as if `breakpoint` was not invoked).
#guard breakpoint (Tracer.mk (fun _ : State => false) (fun _ => .terminate)).toImplementation
  ⟨true, 0⟩ = .ends
#guard breakpointIfDebugging
  (Tracer.mk (fun _ : State => false) (fun _ => .terminate)).toImplementation plain ⟨true, 0⟩ =
  .returns () ⟨true, 0⟩
#guard breakpoint (Tracer.transparent State).toImplementation ⟨true, 0⟩ = .returns () ⟨true, 0⟩
#guard breakpointIfDebugging (Tracer.transparent State).toImplementation plain ⟨true, 0⟩ =
  .returns () ⟨true, 0⟩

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

end CppStd.Diagnostics.Part02
