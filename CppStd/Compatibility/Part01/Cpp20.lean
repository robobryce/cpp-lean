import CppStd.Compatibility.Part01.Core
import CppStd.Compatibility.Part01.Headers

/-!
# [diff.cpp20] C++ and ISO C++ 2020
-/

namespace CppStd.Compatibility.Part01

/-! ## [diff.cpp20.lex] [lex]: lexical conventions -/

/-- The Unicode data [lex.name] relies on, for this annex's examples:
`é` (U+00E9) is an identifier character, U+200B (zero width space) is
neither XID_Start nor XID_Continue but is not a control character, and a
combining acute accent (U+0301) makes a sequence not Normalization Form C. -/
def exampleUnicode : CppStd.Lex.UnicodeData where
  idStart c := c == 'é'
  idContinue c := c == 'é' || c == '1'
  isNFC cs := !cs.contains '\u0301'
  named _ := none
  isControl c := c == '\u0085'

/-- Whether an identifier was well-formed under C++ 2020 [lex.name]: a
non-ASCII character had only to be designated by a universal-character-name
naming a character that is neither a control character nor in the basic
source character set; XID_Start/XID_Continue and Normalization Form C were
not required. -/
def cpp20IdentifierOK (U : CppStd.Lex.UnicodeData) (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | c :: rest => (CppStd.Lex.isNondigit c || (c.toNat ≥ 0xA0 && !U.isControl c)) &&
      rest.all fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c ||
        (c.toNat ≥ 0xA0 && !U.isControl c)

/-- [diff.cpp20.lex] [lex.name]: identifiers containing characters without
the XID_Start or XID_Continue property, or not in Normalization Form C, are
rejected now. -/
def identifierNameStatus (U : CppStd.Lex.UnicodeData) (r : Revision) (cs : List Char) : Status :=
  if r ≤ .cpp20 then (if cpp20IdentifierOK U cs then .defined else .illFormed)
  else if CppStd.Lex.isIdentifierSyntax U cs && U.isNFC cs then .defined else .illFormed

#guard identifierNameStatus exampleUnicode .cpp20 "e\u0301x".toList == .defined
#guard identifierNameStatus exampleUnicode .current "e\u0301x".toList == .illFormed
#guard identifierNameStatus exampleUnicode .cpp23 "\u200bx".toList == .illFormed
#guard identifierNameStatus exampleUnicode .current "\u200bx".toList == .illFormed
#guard identifierNameStatus exampleUnicode .cpp20 "éx1".toList == .defined
#guard identifierNameStatus exampleUnicode .current "éx1".toList == .defined
#guard identifierNameStatus exampleUnicode .cpp20 "\u0085x".toList == .illFormed

/-- Encoding-prefix of a string-literal ([lex.string]). -/
inductive EncodingPrefix where
  /-- No encoding prefix. -/
  | none
  | u8 | u | U | L
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp20.lex] [lex.string]: concatenated string literals with
conflicting encoding prefixes are ill-formed; in C++ 2020 concatenation was
conditionally supported. -/
def concatenationStatus (r : Revision) (prefixes : List EncodingPrefix) : Status :=
  let distinct := (prefixes.filter (· != EncodingPrefix.none)).eraseDups
  if distinct.length ≤ 1 then .defined
  else if r ≤ .cpp20 then .conditionallySupported else .illFormed

#guard concatenationStatus .cpp20 [.L, .U] == .conditionallySupported
#guard concatenationStatus .current [.L, .U] == .illFormed
#guard concatenationStatus .current [.none, .u8] == .defined
#guard concatenationStatus .current [.none, .none] == .defined

/-! ## [diff.cpp20.expr] [expr]: expressions -/

/-- An id-expression in the examples of [expr.prim.id.unqual]: its declared
type and whether it is move-eligible ([class.copy.elision]/3). -/
structure IdExpr where
  moveEligible : Bool

/-- Value category of an id-expression under revision `r`: a move-eligible
id-expression is an lvalue in C++ 2020 and an xvalue since this revision. -/
def idExprCategory (r : Revision) (e : IdExpr) : ValueCategory :=
  if e.moveEligible && .cpp20 < r then .xvalue else .lvalue

/-- `decltype(auto)` of a parenthesized return expression `return (x);`: the
kind of reference in the deduced type ([dcl.type.simple]): an lvalue gives
`T&`, an xvalue `T&&`, a prvalue `T`. -/
def decltypeAuto (r : Revision) (e : IdExpr) : Option RefKind :=
  match idExprCategory r e with
  | .lvalue => some .lvalue
  | .xvalue => some .rvalue
  | .prvalue => none

/-- The example's parameter `int&& x`, a move-eligible id-expression of type
`int&&`. -/
def exampleX : IdExpr := ⟨true⟩

/-- Status of `return e;` in a function whose declared return type is `ret`:
an lvalue of type `int&&` binds to `int&`; an xvalue does not. -/
def returnStatus (r : Revision) (ret : CppType) (e : IdExpr) : Status :=
  match idExprCategory r e, ret with
  | .lvalue, .reference .lvalue _ => .defined
  | .xvalue, .reference .rvalue _ => .defined
  | _, _ => .illFormed

/- [diff.cpp20.expr] [expr.prim.id.unqual]: move-eligible id-expressions are
xvalues; code relying on their being lvalues may change behavior or fail to
compile. -/
#guard decltypeAuto .cpp20 exampleX == some .lvalue
#guard decltypeAuto .current exampleX == some .rvalue
#guard returnStatus .cpp20 (CppType.reference .lvalue (.unqual (.fundamental .int))) exampleX == .defined
#guard returnStatus .current (CppType.reference .lvalue (.unqual (.fundamental .int))) exampleX == .illFormed
#guard idExprCategory .cpp20 ⟨false⟩ == .lvalue
#guard idExprCategory .current ⟨false⟩ == .lvalue

/-- Meaning of a `subscript-expression` with several comma-separated
expressions ([expr.sub]). -/
inductive SubscriptMeaning where
  /-- `arr[(e1, …, en)]`: the comma expression's last operand indexes. -/
  | commaExpression (last : Nat)
  /-- `arr.operator[](e1, …, en)`. -/
  | multiIndex (args : List Nat)
  /-- No `operator[]` accepts the arguments. -/
  | illFormedMeaning
  deriving Repr, DecidableEq

/- [diff.cpp20.expr] [expr.sub]: the meaning of comma in a
`subscript-expression` changed; C++ 2020 evaluated `arr[1, 2]` as
`arr[(1, 2)]`, this revision as `arr.operator[](1, 2)` or ill-formed. -/
def subscriptMeaning (r : Revision) (hasMultiArgOperator : Bool) (args : List Nat) :
    Status × SubscriptMeaning :=
  if args.length == 1 then (.defined, .multiIndex args)
  else if r ≤ .cpp20 then (.defined, .commaExpression (args.getLast?.getD 0))
  else if hasMultiArgOperator then (.defined, .multiIndex args)
  else (.illFormed, .illFormedMeaning)

#guard subscriptMeaning .cpp20 false [1, 2] == (.defined, .commaExpression 2)
#guard subscriptMeaning .current false [1, 2] == (.illFormed, .illFormedMeaning)
#guard subscriptMeaning .current true [1, 2] == (.defined, .multiIndex [1, 2])
#guard subscriptMeaning .current false [1] == (.defined, .multiIndex [1])

/-! ## [diff.cpp20.stmt] [stmt]: statements -/

/-- State of a mutex in the example of [stmt.ranged]: how many
`lock_guard` objects hold it. -/
structure MutexState where
  holders : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Constructing a `lock_guard` on `m`: succeeds when the mutex is free,
deadlocks otherwise (`none`). -/
def lockGuardCtor (m : MutexState) : Option MutexState :=
  if m.holders == 0 then some { m with holders := m.holders + 1 } else none

/-- Releasing a `lock_guard`. -/
def lockGuardDtor (m : MutexState) : MutexState := { m with holders := m.holders - 1 }

/-- The range-based `for` statement of the example: `for (int x :
static_cast<void>(lock_guard(m)), v) { lock_guard guard(m); … }`. Under
revision `r`, the temporary `lock_guard` in the for-range-initializer is
destroyed at the end of the initializer (C++ 2020) or at the end of the loop
(this revision). Returns the mutex state before the body, if the lock was
acquired there, and whether the body deadlocks. -/
def rangedForResult (r : Revision) (m : MutexState) : Option MutexState × Bool :=
  let temp := m.holders + 1
  let beforeBody := if r ≤ .cpp20 then m.holders else temp
  let body := lockGuardCtor { m with holders := beforeBody }
  (body, body.isNone)

/- [diff.cpp20.stmt] [stmt.ranged]: the lifetime of temporary objects in
the for-range-initializer is extended until the end of the loop; the
example's body acquired the lock in C++ 2020 and deadlocks now. -/
#guard rangedForResult .cpp20 ⟨0⟩ == (some ⟨1⟩, false)
#guard rangedForResult .current ⟨0⟩ == (none, true)

/-! ## [diff.cpp20.dcl] [dcl]: declarations -/

/-- Whether a string literal with encoding prefix `p` can initialize an
array of `elem` ([dcl.init.string]): UTF-8 literals may initialize arrays of
`char` or `unsigned char` since this revision. -/
def stringLiteralInitArray (r : Revision) (p : EncodingPrefix) (elem : Fundamental) : Bool :=
  match p with
  | .none => elem == .char || elem == .signedChar || elem == .unsignedChar
  | .u8 => elem == .char8T || (.cpp20 < r && (elem == .char || elem == .unsignedChar))
  | .u => elem == .char16T
  | .U => elem == .char32T
  | .L => elem == .wcharT

/-- Overload resolution of `f({u8""})` between `void f(A)` (`char8_t s[10]`)
and `void f(B)` (`char s[10]`). -/
def utf8InitResolve (r : Revision) : Resolution :=
  resolve
    [ { name := "f(A)", ranks := [if stringLiteralInitArray r .u8 .char8T then .exact else .none] },
      { name := "f(B)", ranks := [if stringLiteralInitArray r .u8 .char then .exact else .none] } ]

/- [diff.cpp20.dcl] [dcl.init.string]: UTF-8 string literals may initialize
arrays of `char` or `unsigned char`; the example's `f({u8""})` is ambiguous
now and called `f(A)` in C++ 2020. -/
#guard utf8InitResolve .cpp20 == .selected "f(A)"
#guard utf8InitResolve .current == .ambiguous
#guard stringLiteralInitArray .current .u8 .unsignedChar == true
#guard stringLiteralInitArray .cpp20 .u8 .unsignedChar == false

/-! ## [diff.cpp20.over] [over]: overloading -/

/-- The type deduced for `T` in the example: `const char*` or `const char`. -/
inductive DeducedT20 where
  | constCharPtr | constChar
  deriving Repr, DecidableEq, Inhabited

-- Deduction guides for a class template, each with the template argument
-- it deduces for `T` from the argument `""` (`const char*`).

structure DeductionGuide where
  name : String
  deducedT : DeducedT20
  deriving Repr, DecidableEq

/-- The template argument deduced from a set of guides: all successful
deductions must agree, otherwise deduction fails ([over.match.class.deduct]). -/
def deducedFromGuides (guides : List DeductionGuide) : Option DeducedT20 :=
  match guides with
  | [] => none
  | g :: rest => if rest.all (·.deducedT == g.deducedT) then some g.deducedT else none

/-- Guides for `D` ([over.match.class.deduct]) under revision `r`. In
C++ 2020 `T` was deduced from the guide of the inherited constructor of
`B<T*>` as `const char*`; this revision also forms guides from `D`'s own
constructor `D(T)` and deduces `T` as `const char`. -/
def guidesOfD (r : Revision) : List DeductionGuide :=
  let inherited : DeductionGuide :=
    if r ≤ .cpp20 then ⟨"B<T*>::B(T*)", .constCharPtr⟩
    else ⟨"B<T*>::B(T*)", .constChar⟩
  if r ≤ .cpp20 then [inherited]
  else [⟨"D(T)", .constChar⟩, inherited]

/-- Whether the member `T m = "a";` (#1) can be initialized given the
deduced `T`: a `const char*` can, a `const char` cannot. -/
def memberInitWF (t : DeducedT20) : Bool :=
  match t with
  | .constCharPtr => true
  | .constChar => false

/-- [diff.cpp20.over] [over.match.class.deduct]: deducing class template
arguments from inherited constructors; `D d("")` is ill-formed at #1 in this
revision (`T` deduced as `const char`) and was well-formed in C++ 2020
(`T` deduced as `const char*`). -/
def ctadInheritedStatus (r : Revision) : Status :=
  match deducedFromGuides (guidesOfD r) with
  | none => .illFormed
  | some t => if memberInitWF t then .defined else .illFormed

#guard ctadInheritedStatus .cpp20 == .defined
#guard ctadInheritedStatus .current == .illFormed

/-! ## [diff.cpp20.temp] [temp]: templates -/

/-- Deduced template arguments: (parameter, value) pairs. -/
abbrev Bindings := List (String × String)

/-- Merging two deduction results: a parameter deduced to different values
makes deduction fail ([temp.deduct.type]). -/
def mergeBindings (a b : Bindings) : Option Bindings :=
  let conflicts := a.filter fun (k, v) => b.any fun (k', v') => k == k' && v != v'
  if conflicts.isEmpty then some (a ++ b.filter fun (k, _) => !a.any (·.1 == k)) else none

theorem mergeBindings_conflict : mergeBindings [("B", "false")] [("B", "true")] = none := by decide
theorem mergeBindings_agree : mergeBindings [("B", "false")] [("B", "false")] = some [("B", "false")] := by
  decide

/-- [diff.cpp20.temp] [temp.deduct.type]: template arguments are deduced
from exception specifications. In the example `f(g)`, `B` is deduced as
`false` from `A<B>` and, since this revision, as `true` from `noexcept(B)`;
the conflict makes `f(g)` ill-formed. C++ 2020 ignored the exception
specification. -/
def deduceFromExceptionSpec (r : Revision) (fromParam : Bindings) (fromExcSpec : Bindings) : Status :=
  if r ≤ .cpp20 then (if mergeBindings fromParam [] |>.isSome then .defined else .illFormed)
  else if (mergeBindings fromParam fromExcSpec).isSome then .defined else .illFormed

#guard deduceFromExceptionSpec .cpp20 [("B", "false")] [("B", "true")] == .defined
#guard deduceFromExceptionSpec .current [("B", "false")] [("B", "true")] == .illFormed
#guard deduceFromExceptionSpec .current [("B", "true")] [("B", "true")] == .defined

/-! ## [diff.cpp20.library], [diff.cpp20.concepts] -/

/-- [diff.cpp20.library] [headers]: the new headers listed in
[diff.cpp20.library]; valid C++ 2020 code including headers with these names
may be invalid. -/
def cpp20HeadersEntry : DiffEntry := ⟨.cpp20, ["headers"], .newFeature, .mayBeIllFormed, false⟩

/-- Constraint atoms of the example ([cmp.concept], [concept.equalitycomparable]). -/
inductive ConceptAtom where
  /-- `equality_comparable_with<T, U>` (and likewise `three_way_comparable_with`,
  `totally_ordered_with`). -/
  | comparableWith
  /-- `common_reference_with<const T&, const U&>`. -/
  | commonReferenceWith
  deriving Repr, DecidableEq, Inhabited

/-- Whether constraint `a` subsumes `b` under revision `r` ([temp.constr.order]):
in C++ 2020 the comparison concepts were defined in terms of
`common_reference_with`, so they subsumed it; this revision uses an
exposition-only concept instead. -/
def subsumes (r : Revision) (a b : ConceptAtom) : Bool :=
  a == b || (r ≤ .cpp20 && a == .comparableWith && b == .commonReferenceWith)

/-- Overload resolution between the two `attempted_equals` overloads,
constrained by `comparableWith` and by `commonReferenceWith`; the more
constrained candidate wins if it subsumes the other ([over.match.best]). -/
def attemptedEqualsResolve (r : Revision) : Resolution :=
  if subsumes r .comparableWith .commonReferenceWith then .selected "equality_comparable_with overload"
  else if subsumes r .commonReferenceWith .comparableWith then .selected "common_reference_with overload"
  else .ambiguous

/-- [diff.cpp20.concepts] [cmp.concept], [concept.equalitycomparable],
[concept.totallyordered]: `common_reference_with` is replaced by an
exposition-only concept; code relying on subsumption may fail to compile. -/
def attemptedEqualsStatus (r : Revision) : Status :=
  match attemptedEqualsResolve r with
  | .selected _ => .defined
  | _ => .illFormed

#guard attemptedEqualsResolve .cpp20 == .selected "equality_comparable_with overload"
#guard attemptedEqualsResolve .current == .ambiguous
#guard subsumes .current .comparableWith .comparableWith == true

/-! ## [diff.cpp20.memory] [mem]: memory management library -/

/-- Kinds of program-defined specialization of `allocator_traits`. -/
inductive TraitsSpecialization where
  | partialSpec | explicitSpec | fullSpec
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp20.memory] [allocator.traits.general]: an explicit
program-defined specializations of `allocator_traits` are ill-formed, no
diagnostic required. -/
def allocatorTraitsSpecializationStatus (r : Revision) (k : TraitsSpecialization) : Status :=
  if k == .fullSpec then .defined
  else if r ≤ .cpp20 then .defined else .illFormedNDR

#guard allocatorTraitsSpecializationStatus .cpp20 .partialSpec == .defined
#guard allocatorTraitsSpecializationStatus .current .partialSpec == .illFormedNDR
#guard allocatorTraitsSpecializationStatus .current .explicitSpec == .illFormedNDR

/-! ## [diff.cpp20.utilities] [utilities]: general utilities library -/

/-- Types of formatting arguments in the examples ([format.string.std]). -/
inductive FormatArgType where
  | string | int | boolean | char | bitfieldInt
  deriving Repr, DecidableEq, Inhabited

/-- Conversion of a formatting argument under format-spec `d`
(`std-format-spec` for integers). -/
def specDValid (arg : FormatArgType) : Bool := arg == .int

/-- [diff.cpp20.utilities] [format] (first entry): format strings are checked
at compile time; `std::format("{:d}", "I am not a number")` was well-formed
in C++ 2020 and threw `format_error`, and is ill-formed now. -/
def formatCompileCheck (r : Revision) (specD : Bool) (arg : FormatArgType) : Status × Option String :=
  let ok := !specD || specDValid arg
  if ok then (.defined, none)
  else if r ≤ .cpp20 then (.defined, some "format_error") else (.illFormed, none)

#guard formatCompileCheck .cpp20 true .string == (.defined, some "format_error")
#guard formatCompileCheck .current true .string == (.illFormed, none)
#guard formatCompileCheck .current true .int == (.defined, none)

/-- [format] (second entry): the formatting functions take their arguments as
`const T&` to support non-copyable views; a bit-field cannot bind to one. -/
def formatBitfieldStatus (r : Revision) (arg : FormatArgType) : Status :=
  if arg != .bitfieldInt then .defined
  else if r ≤ .cpp20 then .defined else .illFormed

#guard formatBitfieldStatus .cpp20 .bitfieldInt == .defined
#guard formatBitfieldStatus .current .bitfieldInt == .illFormed

/-- Types usable as an `arg-id` for `width` or `precision` in a
`std-format-spec` ([format.string.std]): integer types only since this
revision. -/
def widthPrecisionArgOK (r : Revision) (arg : FormatArgType) : Bool :=
  arg == .int || (r ≤ .cpp20 && (arg == .boolean || arg == .char))

/-- [format.string.std]: a boolean or character type used as `width` or
`precision` is invalid now; C++ 2020 produced `"*"` for `true` and an
implementation-defined number of `'*'` for `'1'`. -/
def widthArgStatus (r : Revision) (arg : FormatArgType) : Status × Option Nat :=
  if arg == .int then (.defined, none)
  else if widthPrecisionArgOK r arg then
    (if arg == .boolean then .defined else .implementationDefined, some 1)
  else (.illFormed, none)

#guard widthArgStatus .cpp20 .boolean == (.defined, some 1)
#guard widthArgStatus .current .boolean == (.illFormed, none)
#guard widthArgStatus .cpp20 .char == (.implementationDefined, some 1)
#guard widthArgStatus .current .char == (.illFormed, none)

/-- [format.formatter.spec]: the specialization
`formatter<const charT[N], charT>` is removed. -/
def formatterConstArrayStatus (r : Revision) : Status :=
  if r ≤ .cpp20 then .defined else .absent

/-- [format] (first entry): `format_args_t` is removed. -/
def formatArgsTStatus (r : Revision) : Status :=
  if r ≤ .cpp20 then .defined else .absent

#guard formatterConstArrayStatus .cpp20 == .defined
#guard formatterConstArrayStatus .current == .absent
#guard formatArgsTStatus .current == .absent

/-! ## [diff.cpp20.containers], [diff.cpp20.strings] -/

/-- Status of `s.erase(*this)` for a `set<B, less<>>` inside a class
`D : private B` ([associative.reqmts]): C++ 2020 called
`erase(const key_type&)` with the derived-to-base conversion (accessible
inside `D`); this revision's heterogeneous `erase` overloads require
`D` to be convertible to `const B&`, which private inheritance forbids. -/
def heterogeneousEraseStatus (r : Revision) (convertibleOutside : Bool) : Status :=
  if r ≤ .cpp20 then .defined
  else if convertibleOutside then .defined else .illFormed

#guard heterogeneousEraseStatus .cpp20 false == .defined
#guard heterogeneousEraseStatus .current false == .illFormed
#guard heterogeneousEraseStatus .current true == .defined

/-- The state of a `basic_string` specialization ([string.classes]): its
characters. -/
structure StringState where
  chars : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Effect of `std::move(s).substr(10, 5)` (or the corresponding
constructor) on the source string `s`: in C++ 2020 the characters were
copied and `s` was unchanged; this revision's rvalue overload may move from
`s`, leaving it in an unspecified state. Returns the source after the call
(`none`: valid but unspecified). -/
def substrSourceAfter (r : Revision) (isRvalue : Bool) (s : StringState) : Option StringState :=
  if !isRvalue then some s
  else if r ≤ .cpp20 then some s else none

/-- [diff.cpp20.strings] [string.classes]: additional rvalue overload for
`substr` and the corresponding constructor; the example's
`assert(s1 == s2)` is unspecified now and was guaranteed in C++ 2020. -/
def substrAssertStatus (r : Revision) (s : StringState) : Status :=
  match substrSourceAfter r true s with
  | some s' => if s' == s then .defined else .illFormed
  | none => .unspecified

#guard substrAssertStatus .cpp20 ⟨[1, 2]⟩ == .defined
#guard substrAssertStatus .current ⟨[1, 2]⟩ == .unspecified
#guard substrSourceAfter .current false ⟨[1, 2]⟩ == some ⟨[1, 2]⟩

/-! ## [diff.cpp20.thread] [thread]: concurrency support library -/

/-- Implementation choices for a `barrier`'s phase completion step
([thread.barrier]): whether it runs when no thread called `wait` during the
phase, and on which arriving thread. -/
structure BarrierImplementation where
  /-- The completion step runs even if no thread called `wait`. -/
  runsWithoutWait : Bool
  deriving Repr, DecidableEq, Inhabited

/-- State of a barrier: the expected arrival count and the arrivals in the
current phase. -/
structure BarrierState where
  expected : Nat
  arrived : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A thread's arrival at a barrier. -/
inductive Arrival where
  | arrive | arriveAndDrop | wait
  deriving Repr, DecidableEq, Inhabited

/-- One arrival under revision `r` and implementation `impl`: the new state,
and whether the phase completion step ran on this thread (`some true`), did
not run (`some false`), or whether that is implementation-defined (`none`). -/
def barrierArrive (r : Revision) (impl : BarrierImplementation) (b : BarrierState)
    (a : Arrival) : BarrierState × Option Bool :=
  let arrived := b.arrived + 1
  let completes := arrived ≥ b.expected
  let expected' := if a == .arriveAndDrop then b.expected - 1 else b.expected
  if !completes then ({ b with arrived := arrived }, some false)
  else if r ≤ .cpp20 then
    ({ b with arrived := 0, expected := expected' }, some true)
  else
    ({ b with arrived := 0, expected := expected' },
      if impl.runsWithoutWait then some true else none)

/-- The example's `b0.arrive(); b0.arrive();` and `b1` with completion
function `data++`: the status of each step's being well-defined. -/
def barrierStepStatus (r : Revision) (impl : BarrierImplementation)
    (b : BarrierState) (a : Arrival) : Status :=
  match (barrierArrive r impl b a).2 with
  | some _ => .defined
  | none => .implementationDefined

/- [diff.cpp20.thread] [thread.barrier]: it is implementation-defined
whether a barrier's phase completion step runs if no thread calls `wait`;
code depending on the completion function's side effects occurring exactly
once on a specific thread has different semantics. -/
#guard barrierStepStatus .cpp20 ⟨true⟩ ⟨1, 0⟩ .arrive == .defined
#guard barrierStepStatus .cpp20 ⟨false⟩ ⟨1, 1⟩ .arrive == .defined
#guard barrierStepStatus .current ⟨true⟩ ⟨1, 0⟩ .arrive == .defined
#guard barrierStepStatus .current ⟨false⟩ ⟨1, 0⟩ .arrive == .implementationDefined
#guard (barrierArrive .cpp20 ⟨false⟩ ⟨1, 0⟩ .arrive).2 == some true
#guard (barrierArrive .current ⟨false⟩ ⟨1, 0⟩ .arrive).2 == none
#guard (barrierArrive .cpp20 ⟨false⟩ ⟨1, 0⟩ .arriveAndDrop).1 == ⟨0, 0⟩

/-- Under C++ 2020 the completion function's effect (`data++`) is visible
after the first `arrive()` on `barrier(1)`. -/
theorem cpp20_completion_runs (impl : BarrierImplementation) :
    (barrierArrive .cpp20 impl ⟨1, 0⟩ .arrive).2 = some true := by
  simp [barrierArrive, show (Revision.cpp20 ≤ Revision.cpp20) from by decide]

/-! ## Entries of [diff.cpp20] -/

/-- The entries listed under [diff.cpp20], in draft order. -/
def cpp20Entries : List DiffEntry :=
  [ ⟨.cpp20, ["lex.name"], .restriction, .illFormed, false⟩,
    ⟨.cpp20, ["lex.string"], .restriction, .illFormed, true⟩,
    ⟨.cpp20, ["expr.prim.id.unqual"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp20, ["expr.sub"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["stmt.ranged"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp20, ["dcl.init.string"], .relaxation, .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["over.match.class.deduct"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["temp.deduct.type"], .redefinition, .mayBeIllFormed, true⟩,
    cpp20HeadersEntry,
    ⟨.cpp20, ["cmp.concept", "concept.equalitycomparable", "concept.totallyordered"], .redefinition,
      .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["allocator.traits.general"], .restriction, .illFormedNDR, false⟩,
    ⟨.cpp20, ["format"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["format"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["format.string.std"], .restriction, .illFormed, true⟩,
    ⟨.cpp20, ["format.formatter.spec"], .removal, .mayBeIllFormed, false⟩,
    ⟨.cpp20, ["associative.reqmts", "unord.req"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp20, ["string.classes"], .redefinition, .nowUnspecified, true⟩,
    ⟨.cpp20, ["thread.barrier"], .redefinition, .nowImplementationDefined, true⟩ ]

theorem cpp20Entries_count : cpp20Entries.length = 18 := by decide
theorem cpp20Entries_since : ∀ e ∈ cpp20Entries, e.since = .cpp20 := by decide
theorem cpp20Entries_chapters : (cpp20Entries.flatMap (·.affected)).map chapterOf =
    [.lex, .lex, .expr, .expr, .stmt, .dcl, .over, .temp, .library, .concepts, .concepts, .concepts,
      .mem, .utilities, .utilities, .utilities, .utilities, .containers, .containers, .strings, .thread] := by
  simp (config := { decide := true })

end CppStd.Compatibility.Part01
