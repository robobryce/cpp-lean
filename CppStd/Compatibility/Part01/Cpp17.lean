import CppStd.Compatibility.Part01.Core
import CppStd.Compatibility.Part01.Headers

/-!
# [diff.cpp17] C++ and ISO C++ 2017
-/

namespace CppStd.Compatibility.Part01

/-! ## [diff.cpp17.lex] [lex]: lexical conventions -/

/-- The first tokens of a logical line beginning with `module` or `import`. -/
inductive ModuleLine where
  /-- `module;` or `module name;`: a module-declaration. -/
  | moduleDeclaration
  /-- `import …;`: a module-import-declaration. -/
  | importDeclaration
  /-- A variable declaration (e.g. `module *m2;` or `::import j2;`). -/
  | variableDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- Whether the token spellings form a module-declaration or
module-import-declaration under this revision ([module.unit], [module.import]):
`module` starts a logical line followed by an identifier or `;` ([lex.pptoken]/3:
an identifier with special meaning at the start of a logical line); `import`
starts a logical line followed by something other than `(`. -/
def interpretModuleLine (r : Revision) (toks : List String) : ModuleLine :=
  if r ≤ .cpp17 then .variableDeclaration
  else match toks with
    | "module" :: t :: _ => if t == "*" || t == "::" then .variableDeclaration else .moduleDeclaration
    | "import" :: t :: _ => if t == "(" || t == "::" then .variableDeclaration else .importDeclaration
    | _ => .variableDeclaration

/-- [diff.cpp17.lex] [lex.pptoken], [module.unit], [module.import], [cpp.pre],
[cpp.module], [cpp.import]: identifiers with special meaning `module` and
`import`; logical lines beginning with them may be interpreted differently. -/
def moduleLineStatus (r : Revision) (toks : List String) : Status :=
  if interpretModuleLine r toks == .variableDeclaration then .defined else .illFormed

#guard interpretModuleLine .cpp17 ["module", "m1", ";"] == .variableDeclaration
#guard interpretModuleLine .current ["module", "m1", ";"] == .moduleDeclaration
#guard interpretModuleLine .current ["module", "*", "m2", ";"] == .variableDeclaration
#guard interpretModuleLine .current ["import", "j1", ";"] == .importDeclaration
#guard interpretModuleLine .current ["::", "import", "j2", ";"] == .variableDeclaration
#guard moduleLineStatus .cpp17 ["import", "j1", ";"] == .defined
#guard moduleLineStatus .current ["import", "j1", ";"] == .illFormed

/-- Operators of [lex.operators] relevant to the examples of this section,
longest first; `<=>` exists since this revision and a header-name is formed
after `import` followed by `<`. -/
def opsCpp17 (r : Revision) : List String :=
  (if .cpp17 < r then ["<=>"] else []) ++ ["::", "<=", ">=", "<", ">", "(", ")", ";", "*", "&", "{", "}"]

/-- [diff.cpp17.lex] [lex.header]: `header-name` tokens are formed in more
contexts; when the identifier `import` is followed by `<`, a `header-name`
token may be formed. -/
def headerNameAfterImportStatus (r : Revision) (cs : List Char) : Status :=
  let toks := tokenise (opsCpp17 r) (fun c => c.isAlphanum || c == '_') cs
  if r ≤ .cpp17 then .defined
  else if toks.head? == some "import" && toks[1]? == some "<" then .illFormed else .defined

#guard headerNameAfterImportStatus .cpp17 "import<int> f();".toList == .defined
#guard headerNameAfterImportStatus .current "import<int> f();".toList == .illFormed
#guard headerNameAfterImportStatus .current "::import<int> g();".toList == .defined

/-- The keywords added since C++ 2017 ([diff.cpp17.lex] [lex.key]). -/
def cpp17Keywords : List String :=
  ["char8_t", "concept", "consteval", "constinit", "co_await", "co_yield", "co_return", "requires"]

theorem cpp17Keywords_are_added : keywordAddedIn "char8_t" = some .cpp20 ∧
    keywordAddedIn "requires" = some .cpp20 := by decide

/-- Each of them is a keyword now and was an identifier in C++ 2017. -/
theorem cpp17Keywords_status : ∀ k ∈ cpp17Keywords,
    identifierStatus .cpp17 k = .defined ∧ identifierStatus .current k = .illFormed := by decide

/-- [lex.key]: new keywords; code using one of them as an identifier is not
valid now. -/
def cpp17KeywordStatus (r : Revision) (name : String) : Status := identifierStatus r name

#guard cpp17KeywordStatus .cpp17 "concept" == .defined
#guard cpp17KeywordStatus .current "concept" == .illFormed
#guard cpp17KeywordStatus .cpp17 "co_await" == .defined
#guard cpp17KeywordStatus .current "co_await" == .illFormed

/-- Tokenization of `Y<operator<=> y;` under `r`. -/
def spaceshipTokens (r : Revision) : List String :=
  tokenise (opsCpp17 r) (fun c => c.isAlphanum || c == '_') "Y<operator<=> y;".toList

/-- [diff.cpp17.lex] [lex.operators]: new operator `<=>`; C++ 2017 code that
contains a `<=` token immediately followed by `>` may be ill-formed. In the
example, `Y<operator<= > y` names a template argument in C++ 2017; now
`operator<=>` is one token and the template-argument-list is unterminated. -/
def spaceshipStatus (r : Revision) : Status :=
  let toks := spaceshipTokens r
  let balanced := toks.count "<" == toks.count ">"
  if .cpp17 < r && toks.contains "<=>" then .illFormed
  else if balanced then .defined else .illFormed

#guard spaceshipTokens .cpp17 == ["Y", "<", "operator", "<=", ">", "y", ";"]
#guard spaceshipTokens .current == ["Y", "<", "operator", "<=>", "y", ";"]
#guard spaceshipStatus .cpp17 == .defined
#guard spaceshipStatus .current == .illFormed

/-- Element type of a string or character literal under revision `r`
([lex.string], [lex.c.con]): UTF-8 literals have type `char` in C++ 2017 and
`char8_t` since this revision. -/
def literalCharType (r : Revision) (utf8 : Bool) : Fundamental :=
  if utf8 && .cpp17 < r then .char8T else .char

/-- [diff.cpp17.lex] [lex.literal]: type of UTF-8 string and character
literals; the examples' initializations fail to compile now. -/
def literalInitStatus (r : Revision) (utf8 : Bool) (target : Fundamental) : Status :=
  if literalCharType r utf8 == target then .defined else .illFormed

#guard literalCharType .cpp17 true == .char
#guard literalCharType .current true == .char8T
#guard literalInitStatus .cpp17 true .char == .defined
#guard literalInitStatus .current true .char == .illFormed   -- const char *ps = u8s;
#guard literalInitStatus .current true .char8T == .defined
#guard literalInitStatus .current false .char == .defined

/-! ## [diff.cpp17.basic] [basic]: basics -/

/-- [diff.cpp17.basic] [basic.life]: a pseudo-destructor call ends the
lifetime of the object to which it is applied; reading the object afterwards
is undefined behavior now and returned the value in C++ 2017. -/
def readAfterPseudoDtor (r : Revision) : Status × Option Nat :=
  if r ≤ .cpp17 then (.defined, some 123) else (.undefined, none)

#guard readAfterPseudoDtor .cpp17 == (.defined, some 123)
#guard readAfterPseudoDtor .current == (.undefined, none)

/-- Atomic operations on one object ([intro.races]). -/
inductive AtomicOp where
  /-- A store with memory order: `true` = release. -/
  | store (release : Bool)
  /-- A read-modify-write operation. -/
  | rmw
  /-- An acquire load. -/
  | load
  deriving Repr, DecidableEq, Inhabited

/-- Whether the atomic operations of one thread form a release sequence
headed by the release store at index `i`, as seen by a load at index `j`
reading the last value ([intro.races]/9): in C++ 2017 any later write by the
same thread was in the sequence; since this revision only read-modify-write
operations are. -/
def synchronizesWith (r : Revision) (ops : List AtomicOp) (i j : Nat) : Bool :=
  if j ≤ i then false
  else match ops[i]? with
    | some (.store true) =>
      (ops.take j |>.drop (i + 1)).all fun o => r ≤ .cpp17 || o == .rmw
    | _ => false

/-- The example of [diff.cpp17.basic]: a release store followed by a relaxed
store to the same variable by the same thread, read by an acquire load. -/
def racesExample : List AtomicOp := [.store true, .store false, .load]

/- [intro.races]: except for the initial release operation, a release
sequence consists solely of atomic read-modify-write operations. -/
#guard synchronizesWith .cpp17 racesExample 0 2 == true
#guard synchronizesWith .current racesExample 0 2 == false
#guard synchronizesWith .current [.store true, .rmw, .load] 0 2 == true

/-- [diff.cpp17.expr] [expr.prim.lambda.capture]: implicit lambda capture may
capture additional entities: a local entity only odr-used outside the
lambda is not captured; one used in a context that does not result in an
odr-use is captured since this revision when there is a capture-default. -/
def lambdaCaptures (r : Revision) (hasCaptureDefault odrUse onlyNonOdrUse : Bool) : Bool :=
  hasCaptureDefault && (odrUse || (.cpp17 < r && onlyNonOdrUse))

#guard lambdaCaptures .cpp17 true false true == false
#guard lambdaCaptures .current true false true == true
#guard lambdaCaptures .current false false true == false
#guard lambdaCaptures .cpp17 true true false == true

/-! ## [diff.cpp17.dcl.dcl] [dcl]: declarations -/

/-- Kinds of member a class may contain. -/
inductive MemberKind where
  /-- A non-static data member of C-compatible type. -/
  | dataMember
  /-- A member function. -/
  | memberFunction
  /-- A static data member. -/
  | staticDataMember
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp17.dcl.dcl] [dcl.typedef]: an unnamed class with a typedef name
for linkage purposes can contain only C-compatible constructs. -/
def typedefUnnamedClassStatus (r : Revision) (members : List MemberKind) : Status :=
  if members.all (· == .dataMember) then .defined
  else if r ≤ .cpp17 then .defined else .illFormed

#guard typedefUnnamedClassStatus .cpp17 [.memberFunction] == .defined
#guard typedefUnnamedClassStatus .current [.memberFunction] == .illFormed
#guard typedefUnnamedClassStatus .current [.dataMember] == .defined

/-- Default argument of `f` in a translation unit. -/
structure TranslationUnit where
  defaultArg : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp17.dcl.dcl] [dcl.fct.default]: a function cannot have different
default arguments in different translation units (ill-formed, no diagnostic
required). The example's `g()` returned 42 in C++ 2017. -/
def defaultArgStatus (r : Revision) (tu1 tu2 : TranslationUnit) : Status × Option Nat :=
  if tu1.defaultArg == tu2.defaultArg then (.defined, some tu1.defaultArg)
  else if r ≤ .cpp17 then (.defined, some 42) else (.illFormedNDR, none)

#guard defaultArgStatus .cpp17 ⟨42⟩ ⟨76⟩ == (.defined, some 42)
#guard defaultArgStatus .current ⟨42⟩ ⟨76⟩ == (.illFormedNDR, none)
#guard defaultArgStatus .current ⟨42⟩ ⟨42⟩ == (.defined, some 42)

/-- A class as [dcl.init.aggr] sees it. -/
structure ClassDesc where
  /-- Number of user-provided constructors. -/
  userProvidedCtors : Nat
  /-- Number of user-declared constructors (including defaulted and deleted). -/
  userDeclaredCtors : Nat
  hasVirtual : Bool
  hasPrivateOrProtectedNonStaticData : Bool
  baseClasses : Nat
  /-- Has default member initializers. -/
  defaultMemberInitializers : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether a class is an aggregate under revision `r` ([dcl.init.aggr]/1):
no user-provided constructors ever; no default member initializers in
C++ 2011; no base classes before C++ 2017 (as this annex lists the change,
[diff.cpp14.dcl.dcl]); no user-declared constructors since C++ 2017; no
virtual functions or private/protected non-static data members. -/
def isAggregate (r : Revision) (c : ClassDesc) : Bool :=
  c.userProvidedCtors == 0 && !c.hasVirtual && !c.hasPrivateOrProtectedNonStaticData &&
    (r ≤ .cpp11 → !c.defaultMemberInitializers) &&
    (r ≤ .cpp14 → c.baseClasses == 0) &&
    (.cpp17 < r → c.userDeclaredCtors == 0)

/-- Whether a list-initialization of `c` from `{…}` is aggregate
initialization under `r`. -/
def aggregateInitStatus (r : Revision) (c : ClassDesc) : Status :=
  if isAggregate r c then .defined else .illFormed

/-- The example's classes. -/
def aggA17 : ClassDesc := ⟨0, 1, false, false, 0, false⟩           -- A() = delete;
def aggB17 : ClassDesc := ⟨0, 1, false, false, 0, true⟩            -- B() = default; int i = 0;
def aggC17 : ClassDesc := ⟨0, 1, false, false, 0, false⟩           -- C(C&&) = default;
def aggY17 : ClassDesc := ⟨0, 1, false, false, 0, false⟩           -- Y(const Y&) = default; X x;

/- [diff.cpp17.dcl.dcl] [dcl.init.aggr]: a class with user-declared
constructors is never an aggregate; the example's classes were aggregates in
C++ 2017 (where C++ 2014 already admitted default member initializers). -/
#guard isAggregate .cpp17 aggA17 == true
#guard isAggregate .current aggA17 == false
#guard isAggregate .cpp17 aggB17 == true
#guard isAggregate .current aggB17 == false
#guard isAggregate .current aggC17 == false
#guard aggregateInitStatus .cpp17 aggB17 == .defined
#guard aggregateInitStatus .current aggB17 == .illFormed

/-- Source operand kinds of a list-initialization ([dcl.init.list]). -/
inductive InitOperand where
  /-- A pointer or pointer-to-member (after array/function decay). -/
  | pointer
  /-- A floating-point value. -/
  | float
  /-- An integer value other than a constant expression representable in the target. -/
  | int
  deriving Repr, DecidableEq, Inhabited

/-- Whether converting `from` to `to` is a narrowing conversion under
revision `r` ([dcl.init.list]/7): pointer to `bool` is narrowing since this
revision; floating to integer always is. -/
def isNarrowing (r : Revision) (src : InitOperand) (to : Fundamental) : Bool :=
  match src, to with
  | .pointer, .bool => .cpp17 < r
  | .float, .bool | .float, .int => true
  | _, _ => false

/-- [diff.cpp17.dcl.dcl] [dcl.init.list]: boolean conversion from a pointer or
pointer-to-member type is now a narrowing conversion; `bool y[] = {"bc"};`
is ill-formed. -/
def narrowingStatus (r : Revision) (src : InitOperand) (to : Fundamental) : Status :=
  if isNarrowing r src to then .illFormed else .defined

#guard narrowingStatus .cpp17 .pointer .bool == .defined
#guard narrowingStatus .current .pointer .bool == .illFormed
#guard narrowingStatus .cpp17 .float .int == .illFormed
#guard narrowingStatus .current .int .bool == .defined

/-! ## [diff.cpp17.class] [class]: classes -/

/-- The token sequence following `explicit` in a constructor or conversion
function declaration. -/
inductive ExplicitTail where
  /-- `(true)`: an explicit-specifier. -/
  | explicitSpecifier
  /-- `(S)` or `(operator int)`: a parenthesized declarator-id or
  conversion-function-id. -/
  | parenthesizedDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- [class.ctor], [class.conv.fct], [dcl.spec.explicit]: `explicit (S)(…)` and
`explicit (operator int)()` are ill-formed since this revision; the parenthesized
form is only accepted after an explicit-specifier. -/
def explicitDeclarationStatus (r : Revision) (tail : ExplicitTail) : Status :=
  match tail with
  | .explicitSpecifier => .defined
  | .parenthesizedDeclarator => if r ≤ .cpp17 then .defined else .illFormed

#guard explicitDeclarationStatus .cpp17 .parenthesizedDeclarator == .defined
#guard explicitDeclarationStatus .current .parenthesizedDeclarator == .illFormed
#guard explicitDeclarationStatus .current .explicitSpecifier == .defined

/-- Declarator-id of a constructor or destructor ([class.ctor], [class.dtor]). -/
inductive CtorDeclaratorId where
  /-- The injected-class-name, e.g. `A`. -/
  | className
  /-- A simple-template-id, e.g. `A<T>`. -/
  | simpleTemplateId
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp17.class] [class.ctor], [class.dtor]: a `simple-template-id` is
no longer valid as the declarator-id of a constructor or destructor. -/
def ctorDeclaratorStatus (r : Revision) (id : CtorDeclaratorId) : Status :=
  if id == .className then .defined
  else if r ≤ .cpp17 then .defined else .illFormed

#guard ctorDeclaratorStatus .cpp17 .simpleTemplateId == .defined
#guard ctorDeclaratorStatus .current .simpleTemplateId == .illFormed
#guard ctorDeclaratorStatus .current .className == .defined

/-- The example of [diff.cpp17.class] [class.copy.elision]: `consume(static_cast<S&&>(s))`
followed by `*s.m`. -/
structure SState where
  /-- The member `m`, as an option: `none` is a null pointer. -/
  m : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- Copy or move construction of `S` from `s` ([class.copy.elision]): the
move constructor sets `other.m` to null. -/
def sCtor (isMove : Bool) (s : SState) : SState × SState :=
  if isMove then (⟨s.m⟩, ⟨none⟩) else (⟨s.m⟩, s)

/-- [class.copy.elision]: a function returning an implicitly movable entity
may invoke a constructor taking an rvalue reference to a different type;
function and catch-clause parameters can be thrown using move constructors. -/
def consumeStatus (r : Revision) (argIsRvalue : Bool) (s : SState) : Status :=
  let (_, after) := sCtor (argIsRvalue && .cpp17 < r) s
  if after.m.isNone then .undefined else .defined

#guard consumeStatus .cpp17 true ⟨some 1⟩ == .defined
#guard consumeStatus .current true ⟨some 1⟩ == .undefined
#guard consumeStatus .current false ⟨some 1⟩ == .defined

/-- Whether the implicit move of a function or catch-clause parameter of type
`from` to the return type `to` finds an accessible move constructor: the
example's `base(base&&)` is private. -/
def implicitMoveAccessible (moveCtorAccessible : Bool) (r : Revision) : Bool :=
  r ≤ .cpp17 || moveCtorAccessible

#guard implicitMoveAccessible false .cpp17 == true
#guard implicitMoveAccessible false .current == false

/-! ## [diff.cpp17.over] [over]: overloading -/

/-- Conversion of an argument of the example's types to a parameter type. -/
inductive OpArg where
  | a | int
  deriving Repr, DecidableEq, Inhabited

/-- Rank of the implicit conversion from an argument to a parameter
(`A` converts to `int` via the conversion function). -/
def opConv (arg param : OpArg) : ConvRank :=
  if arg == param then .exact
  else match arg, param with
  | .a, .int => .conversion
  | _, _ => .none

/-- The candidates for `x == y` under revision `r`: the declared
`bool operator==(A, int)` (#1), its reversed form (since this revision), and
the built-in `operator==(int, int)` (#2). -/
def equalityCandidates (r : Revision) (x y : OpArg) : List Candidate :=
  let rev := if .cpp17 < r then [{ name := "#1 reversed", ranks := [opConv x .int, opConv y .a] }] else []
  [ { name := "#1", ranks := [opConv x .a, opConv y .int] },
    { name := "#2 built-in", ranks := [opConv x .int, opConv y .int] } ] ++ rev

/-- [diff.cpp17.over] [over.match.oper]: equality and inequality expressions
find reversed and rewritten candidates; `(x == y)` becomes ambiguous. -/
def equalityStatus (r : Revision) (x y : OpArg) : Status :=
  match resolve (equalityCandidates r x y) with
  | .selected _ => .defined
  | _ => .illFormed

#guard equalityStatus .cpp17 .a .a == .defined
#guard equalityStatus .current .a .a == .illFormed
#guard resolve (equalityCandidates .cpp17 .int .a) == .selected "#2 built-in"
#guard resolve (equalityCandidates .current .int .a) == .selected "#1 reversed"
#guard resolve (equalityCandidates .cpp17 .a .int) == .selected "#1"

/-- The second example: member `bool operator==(const B&)` without a
ref-qualifier: the rewritten reversed candidate has the same conversions and
`b1 == b1` is ambiguous now. -/
def memberEqualityStatus (r : Revision) : Status :=
  let cand : Candidate := { name := "operator==", ranks := [.exact, .exact] }
  if .cpp17 < r then (if resolve [cand, { cand with name := "reversed" }] == .ambiguous
    then .illFormed else .defined)
  else .defined

#guard memberEqualityStatus .cpp17 == .defined
#guard memberEqualityStatus .current == .illFormed

/-! ## [diff.cpp17.temp], [diff.cpp17.except] -/

/-- What name lookup finds for an identifier followed by `<` ([temp.names]). -/
inductive LookupResult where
  | nothing | function | template
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp17.temp] [temp.names]: an unqualified-id followed by `<` for
which name lookup finds nothing or a function is treated as a template-name
to potentially cause argument-dependent lookup; `f < a` is ill-formed since
this revision, `(f) < a` is still well-formed. -/
def lessThanTemplateNameStatus (r : Revision) (lookup : LookupResult) (parenthesized : Bool) : Status :=
  if parenthesized || lookup == .template then .defined
  else if r ≤ .cpp17 then .defined else .illFormed

#guard lessThanTemplateNameStatus .cpp17 .function false == .defined
#guard lessThanTemplateNameStatus .current .function false == .illFormed
#guard lessThanTemplateNameStatus .current .function true == .defined

/-- Exception specification spellings ([except.spec]). -/
inductive ExcSpecSpelling where
  | dynamicThrow | throwEmpty | noexcept
  deriving Repr, DecidableEq, Inhabited

/-- The exception specifications of revision `r` that are non-throwing. -/
def nonThrowingSpellings (r : Revision) : List ExcSpecSpelling :=
  if r ≤ .cpp03 then [.throwEmpty]
  else if r ≤ .cpp17 then [.throwEmpty, .noexcept] else [.noexcept]

/-- [diff.cpp17.except] [except.spec]: `throw()` is removed. -/
def throwEmptyStatus (r : Revision) : Status :=
  if r ≤ .cpp17 then .defined else .illFormed

#guard throwEmptyStatus .cpp17 == .defined
#guard throwEmptyStatus .current == .illFormed

/-- The note: there is no way to write a function declaration that is
non-throwing both in C++ 2003 (whose only spelling is `throw()`) and in this
revision (whose only spelling is `noexcept`). -/
theorem nonThrowingSpellings_disjoint :
    ∀ s ∈ nonThrowingSpellings .cpp03, s ∉ nonThrowingSpellings .current := by decide

/-! ## [diff.cpp17.library] [library]: library introduction -/

/-- [diff.cpp17.library] [headers] (first entry): the new headers. -/
def cpp17HeadersEntry : DiffEntry := ⟨.cpp17, ["headers"], .newFeature, .mayBeIllFormed, false⟩

/-- [headers] (second entry): the vacuous headers removed. -/
def cpp17VacuousHeadersEntry : DiffEntry :=
  ⟨.cpp17, ["headers"], .removal, .removed, false⟩

/-! ## [diff.cpp17.containers] … [diff.cpp17.input.output] -/

/-- [diff.cpp17.containers] [forward.list], [list]: return types of
`remove`, `remove_if` and `unique` changed from `void` to
`container::size_type`. -/
def listRemoveReturnType (r : Revision) : String :=
  if r ≤ .cpp17 then "void" else "container::size_type"

#guard listRemoveReturnType .cpp17 == "void"
#guard listRemoveReturnType .current == "container::size_type"

/-- Kinds of pointer for which `iterator_traits` was specialized. -/
inductive PointerKind where
  | objectPointer | voidPointer | functionPointer
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp17.iterators] [iterator.traits]: the specialization of
`iterator_traits` for `void*` and function pointer types no longer contains
nested typedefs. -/
def iteratorTraitsTypedefs (r : Revision) (k : PointerKind) : Bool :=
  k == .objectPointer || r ≤ .cpp17

#guard iteratorTraitsTypedefs .cpp17 .voidPointer == true
#guard iteratorTraitsTypedefs .current .voidPointer == false
#guard iteratorTraitsTypedefs .current .functionPointer == false
#guard iteratorTraitsTypedefs .current .objectPointer == true

/-- [diff.cpp17.alg.reqs] [algorithms.requirements]: the number and order of
deducible template parameters for algorithm declarations is unspecified
instead of as-declared. -/
def explicitTemplateArgsToAlgorithms (r : Revision) : Status :=
  if r ≤ .cpp17 then .defined else .unspecified

#guard explicitTemplateArgsToAlgorithms .cpp17 == .defined
#guard explicitTemplateArgsToAlgorithms .current == .unspecified

/-- Argument of a character array extraction ([istream.extractors]). -/
inductive ExtractArg where
  /-- `char*` obtained from `new char[100]`. -/
  | pointer
  /-- An array type `char[100]`. -/
  | array
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp17.input.output] [istream.extractors]: character array extraction
only takes array types. -/
def extractStatus (r : Revision) (a : ExtractArg) : Status :=
  if a == .array || r ≤ .cpp17 then .defined else .illFormed

#guard extractStatus .cpp17 .pointer == .defined
#guard extractStatus .current .pointer == .illFormed
#guard extractStatus .current .array == .defined

/-- Argument of an ostream inserter in the examples ([ostream.inserters.character]). -/
inductive InserterArg where
  /-- `const char8_t*` or `char8_t`. -/
  | utf8
  /-- `const char16_t*`, `const char32_t*`, `const wchar_t*`. -/
  | wideString
  /-- `char16_t`, `char32_t`, `wchar_t`. -/
  | wideChar
  /-- `const char*` or `char`. -/
  | narrow
  deriving Repr, DecidableEq, Inhabited

/-- The inserter overloads of `basic_ostream<char, …>` for the example's
argument types under revision `r`: UTF-8 literals were inserted as narrow
strings/characters in C++ 2017 and have no overload now. -/
def inserterStatus (r : Revision) (a : InserterArg) : Status :=
  match a with
  | .narrow => .defined
  | .utf8 | .wideString | .wideChar => if r ≤ .cpp17 then .defined else .illFormed

#guard inserterStatus .cpp17 .utf8 == .defined
#guard inserterStatus .current .utf8 == .illFormed
#guard inserterStatus .cpp17 .wideString == .defined
#guard inserterStatus .current .wideString == .illFormed

/-- Whether an inserter for `a` formatted the value as a pointer or integer
(the surprising behavior removed in this revision). -/
def inserterFormattedAs (r : Revision) (a : InserterArg) : Option String :=
  if r ≤ .cpp17 then
    match a with
    | .wideString => some "pointer"
    | .wideChar => some "integer"
    | _ => none
  else none

#guard inserterFormattedAs .cpp17 .wideString == some "pointer"
#guard inserterFormattedAs .current .wideString == none

/-- [diff.cpp17.input.output] [fs.class.path]: return type of the filesystem
path format observer member functions `u8string()` and `generic_u8string()`. -/
def u8stringReturnType (r : Revision) : String :=
  if r ≤ .cpp17 then "std::string" else "std::u8string"

#guard u8stringReturnType .cpp17 == "std::string"
#guard u8stringReturnType .current == "std::u8string"

/-! ## [diff.cpp17.depr] [depr]: compatibility features -/

/-- Library names removed in this revision's `\nodiffref` entries of
[diff.cpp17.depr], grouped by the entry that removes them. -/
def removedCpp17Names : List (String × List String) :=
  [ ("uncaught_exception", ["uncaught_exception"]),
    ("adaptable function API", ["result_type", "argument_type", "first_argument_type",
      "second_argument_type", "not1", "not2", "unary_negate", "binary_negate"]),
    ("std::allocator redundant members", ["pointer", "const_pointer", "reference", "const_reference",
      "rebind", "address", "construct", "destroy", "max_size", "allocate(n, hint)"]),
    ("raw_storage_iterator", ["raw_storage_iterator"]),
    ("temporary buffers API", ["get_temporary_buffer", "return_temporary_buffer"]),
    ("shared_ptr::unique", ["unique"]) ]

/-- The deprecated type traits removed ([depr.meta.types]). -/
def removedTypeTraits : List String := ["is_literal_type", "result_of", "is_literal_type_v", "result_of_t"]

/-- [diff.cpp17.depr]: the removed names were present in C++ 2017 and are
absent now. -/
def cpp17LibraryNameStatus (r : Revision) (name : String) : Status :=
  if ((removedCpp17Names.flatMap (·.2)) ++ removedTypeTraits).contains name then
    if r ≤ .cpp17 then .defined else .absent
  else .defined

#guard cpp17LibraryNameStatus .cpp17 "uncaught_exception" == .defined
#guard cpp17LibraryNameStatus .current "uncaught_exception" == .absent
#guard cpp17LibraryNameStatus .current "uncaught_exceptions" == .defined
#guard cpp17LibraryNameStatus .current "result_of" == .absent
#guard cpp17LibraryNameStatus .current "invoke_result" == .defined
#guard cpp17LibraryNameStatus .current "is_always_equal" == .defined

/-- The old iostreams members ([depr.ios.members]) removed by the second
`\nodiffref` entry of [diff.cpp17.depr]; their names are a parameter of the
model since [depr.ios.members] is outside this unit. -/
def oldIostreamMembers : List String := []

/-- [diff.cpp17.depr] (old iostreams members): a program using these
identifiers may be ill-formed. -/
def oldIostreamMemberStatus (r : Revision) (old : List String) (name : String) : Status :=
  if old.contains name then (if r ≤ .cpp17 then .defined else .absent) else .defined

#guard oldIostreamMemberStatus .current ["attach"] "attach" == .absent
#guard oldIostreamMemberStatus .cpp17 ["attach"] "attach" == .defined

/-! ## Entries of [diff.cpp17] -/

/-- The entries listed under [diff.cpp17], in draft order. -/
def cpp17Entries : List DiffEntry :=
  [ ⟨.cpp17, ["lex.pptoken", "module.unit", "module.import", "cpp.pre", "cpp.module", "cpp.import"],
      .newFeature, .mayChangeMeaning, true⟩,
    ⟨.cpp17, ["lex.header"], .newFeature, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["lex.key"], .newFeature, .illFormed, false⟩,
    ⟨.cpp17, ["lex.operators"], .newFeature, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["lex.literal"], .redefinition, .illFormed, true⟩,
    ⟨.cpp17, ["basic.life"], .redefinition, .nowUndefined, true⟩,
    ⟨.cpp17, ["intro.races"], .restriction, .mayChangeMeaning, false⟩,
    ⟨.cpp17, ["expr.prim.lambda.capture"], .redefinition, .mayChangeMeaning, false⟩,
    ⟨.cpp17, ["dcl.typedef"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["dcl.fct.default"], .restriction, .illFormedNDR, true⟩,
    ⟨.cpp17, ["dcl.init.aggr"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["dcl.init.list"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["class.ctor", "class.conv.fct"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["class.ctor", "class.dtor"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["class.copy.elision"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp17, ["over.match.oper"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp17, ["over.match.oper"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp17, ["temp.names"], .redefinition, .illFormed, true⟩,
    ⟨.cpp17, ["except.spec"], .removal, .illFormed, false⟩,
    cpp17HeadersEntry,
    cpp17VacuousHeadersEntry,
    ⟨.cpp17, ["forward.list", "list"], .redefinition, .mayChangeMeaning, false⟩,
    ⟨.cpp17, ["iterator.traits"], .removal, .mayBeIllFormed, false⟩,
    ⟨.cpp17, ["algorithms.requirements"], .redefinition, .mayBeIllFormed, false⟩,
    ⟨.cpp17, ["istream.extractors"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp17, ["ostream.inserters.character"], .restriction, .illFormed, true⟩,
    ⟨.cpp17, ["ostream.inserters.character"], .restriction, .illFormed, true⟩,
    ⟨.cpp17, ["fs.class.path"], .redefinition, .illFormed, true⟩,
    ⟨.cpp17, [], .removal, .removed, false⟩,
    ⟨.cpp17, [], .removal, .removed, false⟩,
    ⟨.cpp17, [], .removal, .removed, false⟩,
    ⟨.cpp17, [], .removal, .removed, false⟩,
    ⟨.cpp17, [], .removal, .removed, false⟩,
    ⟨.cpp17, [], .removal, .removed, false⟩,
    ⟨.cpp17, ["depr.meta.types"], .removal, .removed, false⟩ ]

theorem cpp17Entries_count : cpp17Entries.length = 35 := by decide
theorem cpp17Entries_since : ∀ e ∈ cpp17Entries, e.since = .cpp17 := by decide

/-- Six `\nodiffref` entries of [diff.cpp17.depr] remove the names of
`removedCpp17Names`, one entry per group. -/
theorem cpp17Entries_nodiffref_depr :
    (cpp17Entries.filter fun e => e.affected = []).length = removedCpp17Names.length := by
  simp [cpp17Entries, removedCpp17Names]
  decide

end CppStd.Compatibility.Part01
