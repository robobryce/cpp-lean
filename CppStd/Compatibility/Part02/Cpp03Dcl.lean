import CppStd.Compatibility.Part02.Diff
import CppStd.Lex.Token

/-!
# [diff.cpp03.dcl.dcl], [diff.cpp03.class], [diff.cpp03.temp]: differences from
ISO C++03 in declarations, classes and templates
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.cpp03.dcl.dcl]/1 ([dcl.spec]): `auto` is no longer a storage
class specifier -/

/-- The storage class specifiers of [dcl.stc] under the two standards. -/
def storageClassSpecifiers (lang : Lang) : List String :=
  match lang with
  | .cpp03 => ["auto", "register", "static", "extern", "mutable"]
  | _ => ["thread_local", "static", "extern", "mutable"]

/-- [dcl.stc]: `auto` is not a storage class specifier in this revision. -/
theorem auto_not_storage_class_cpp : "auto" ∉ storageClassSpecifiers .cpp := by decide
/-- ISO C++03 [dcl.stc] listed `auto` as a storage class specifier. -/
theorem auto_storage_class_cpp03 : "auto" ∈ storageClassSpecifiers .cpp03 := by decide

/-- ISO C++03: `auto` is a storage class specifier, so `auto int x;` declares
an `int` and `auto x;` is ill-formed. This revision: `auto` is a
type-placeholder; the declared type is the type deduced from the
initializer ([dcl.type.auto.deduct]) and a trailing type-specifier makes
the declaration ill-formed. -/
def declaredTypeOfAuto (lang : Lang) (explicit : Option CppType) (initializer : Option CppType) :
    Option CppType :=
  match lang with
  | .cpp03 => explicit
  | _ => match explicit, initializer with
    | none, some t => some t
    | _, _ => none

/-- Whether a deduced declared type is `int`. -/
def isIntType : Option CppType → Bool
  | some (.fundamental .int) => true
  | _ => false

/- `auto int x;`: `int` in ISO C++03, ill-formed here. -/
#guard isIntType (declaredTypeOfAuto .cpp03 (some (.fundamental .int)) none) == true
#guard (declaredTypeOfAuto .cpp (some (.fundamental .int)) none).isNone == true
/- `auto x = 0;`: ill-formed in ISO C++03, `int` here. -/
#guard (declaredTypeOfAuto .cpp03 none (some (.fundamental .int))).isNone == true
#guard isIntType (declaredTypeOfAuto .cpp none (some (.fundamental .int))) == true

/-- Entry [diff.cpp03.dcl.dcl]/1. Rationale: new feature. -/
def cpp03DclAuto : DiffEntry :=
  { label := "diff.cpp03.dcl.dcl", affected := ["dcl.spec"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.dcl.dcl]/2 ([dcl.init.list]): narrowing in list-initialization -/

/-- [dcl.init.list]/7: a floating-point to integer conversion is always
narrowing; an integer to floating-point conversion is narrowing unless the
value is a constant expression exactly representable (`exactIn`); an integer
to integer conversion is narrowing unless the constant fits or the
destination is at least as wide. -/
def isNarrowing (I : Implementation) (src to : Fundamental) (constant : Option Int)
    (exactIn : Int → Bool) : Bool :=
  if src.isFloatingPoint && to.isIntegral then true
  else if src.isIntegral && to.isFloatingPoint then
    match constant with
    | some v => !exactIn v
    | none => false
  else if src.isIntegral && to.isIntegral then
    match constant with
    | some v => !I.representable to v
    | none => I.width src > I.width to
  else false

/-- The implementation of the examples: 32-bit `int`, 64-bit `double`. -/
def exampleImpl : Implementation where
  charBit := 8
  charBit_ge := by decide
  width := fun t => if t == .longLong || t == .unsignedLongLong then 64 else 32
  charIsSigned := true
  wcharIsSigned := false
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := ⟨by decide, by decide, by decide, by decide⟩
  width_unsigned := fun t => by cases t <;> rfl

/- `int x[] = { 2.0 }`: the `double` to `int` conversion is narrowing here;
ISO C++03 allowed it in aggregate initialization. -/
#guard isNarrowing exampleImpl .double .int none (fun _ => true) == true
#guard isNarrowing exampleImpl .int .double (some 2) (fun _ => true) == false
#guard isNarrowing exampleImpl .int .double (some 3) (fun _ => false) == true

/-- The conformance of a list-initialization whose element conversions have
these properties: ill-formed here if any is narrowing; well-formed in
ISO C++03 (aggregate initialization had no narrowing restriction). -/
def listInitConformance (lang : Lang) (narrowings : List Bool) : Conformance :=
  match lang with
  | .cpp03 => .wellFormed
  | _ => if narrowings.any id then .illFormed else .wellFormed

#guard listInitConformance .cpp03 [true] == .wellFormed
#guard listInitConformance .cpp [true] == .illFormed
#guard listInitConformance .cpp [false] == .wellFormed

/-- Entry [diff.cpp03.dcl.dcl]/2. Rationale: catches bugs. -/
def cpp03DclInitList : DiffEntry :=
  { label := "diff.cpp03.dcl.dcl", affected := ["dcl.init.list"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.dcl.dcl]/3 ([dcl.link]): unnamed namespaces -/

/-- Language linkage ([dcl.link]). -/
inductive LanguageLinkage where
  | cLang
  | cppLang
  deriving Repr, DecidableEq, Inhabited

/-- The facts about a declaration of a name that the linkage rules use. -/
structure Decl where
  /-- Declared inside an unnamed namespace. -/
  inUnnamedNamespace : Bool
  /-- Declared `extern "C"`. -/
  externC : Bool
  /-- Is a definition. -/
  isDefinition : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [basic.link]: a name declared in an unnamed namespace has internal
linkage; ISO C++03 gave it external linkage. -/
def linkageOf (lang : Lang) (d : Decl) : Linkage :=
  match lang with
  | .cpp03 => .external
  | _ => if d.inUnnamedNamespace then .internal else .external

/-- [dcl.link]: language linkage applies only to names with external
linkage; such a name has C language linkage iff declared `extern "C"`. -/
def languageLinkageOf (lang : Lang) (d : Decl) : LanguageLinkage :=
  if linkageOf lang d == .external && d.externC then .cLang else .cppLang

/-- Two declarations denote the same entity iff they have external linkage
and the same language linkage. -/
def sameEntity (lang : Lang) (d₁ d₂ : Decl) : Bool :=
  linkageOf lang d₁ == .external && linkageOf lang d₂ == .external &&
    languageLinkageOf lang d₁ == languageLinkageOf lang d₂

/-- The example: `#1` declares `x` in an unnamed namespace with `extern "C"`;
`#2` defines `x` with `extern "C"` in namespace `A`; `main` uses `x`. -/
def decl1 : Decl := ⟨true, true, false⟩
/-- The other declaration of the example: `#2` declares `x` with `extern "C"`
in namespace `A` and defines it. -/
def decl2 : Decl := ⟨false, true, true⟩

/- ISO C++03: `#2` defines the entity declared by `#1`. -/
#guard sameEntity .cpp03 decl1 decl2 == true
/- This revision: `#1` denotes a different (internal-linkage) entity, so it
is undefined; a definition is required in every translation unit that uses
it ([basic.def.odr]), and the program is ill-formed, no diagnostic
required. -/
#guard sameEntity .cpp decl1 decl2 == false
#guard linkageOf .cpp decl1 == .internal && languageLinkageOf .cpp decl1 == .cppLang

/-- The rule of [basic.def.odr]: a used name with internal linkage shall be
defined in the translation unit. -/
def usedNameConformance (lang : Lang) (decls : List Decl) (useIndex : Nat) : Conformance :=
  let d := decls[useIndex]!
  if linkageOf lang d == .internal && !(decls.any fun d' => d'.isDefinition && sameEntity lang d d')
  then .illFormedNDR else .wellFormed

#guard usedNameConformance .cpp03 [decl1, decl2] 0 == .wellFormed
#guard usedNameConformance .cpp [decl1, decl2] 0 == .illFormedNDR

/-- Entry [diff.cpp03.dcl.dcl]/3. Rationale: alignment with user
expectations. -/
def cpp03DclLink : DiffEntry :=
  { label := "diff.cpp03.dcl.dcl", affected := ["dcl.link"], effect := .mayFailToCompileOrDiffer }

/-- All entries of [diff.cpp03.dcl.dcl]. -/
def cpp03DclEntries : List DiffEntry := [cpp03DclAuto, cpp03DclInitList, cpp03DclLink]

/-! ## [diff.cpp03.class]/1: deleted special member functions -/

/-- The special member functions whose implicit declaration is affected. -/
inductive SpecialMember where
  | defaultCtor
  | destructor
  | copyCtor
  | copyAssign
  deriving Repr, DecidableEq, Inhabited

/-- [class.default.ctor], [class.dtor], [class.copy.ctor], [class.copy.assign]:
here an implicitly-declared special member function is defined as deleted
when its implicit definition would be ill-formed, so any use is ill-formed.
In ISO C++03 the program was ill-formed only when the definition was
required. -/
def specialMemberUse (lang : Lang) (_m : SpecialMember) (implicitDefWellFormed : Bool)
    (definitionRequired : Bool) : Conformance :=
  if implicitDefWellFormed then .wellFormed
  else match lang with
    | .cpp03 => if definitionRequired then .illFormed else .wellFormed
    | _ => .illFormed

/- A use in an expression that is not potentially evaluated never requires
the definition. -/
#guard specialMemberUse .cpp03 .copyCtor false false == .wellFormed
#guard specialMemberUse .cpp .copyCtor false false == .illFormed
#guard specialMemberUse .cpp03 .copyCtor false true == .illFormed
#guard specialMemberUse .cpp .defaultCtor true true == .wellFormed

/-- In this revision the definition being required is irrelevant. -/
theorem specialMemberUse_cpp (m : SpecialMember) (ok r : Bool) :
    specialMemberUse .cpp m ok r = specialMemberUse .cpp m ok false := by
  simp [specialMemberUse]

/-- Entry [diff.cpp03.class]/1. Rationale: improves template argument
deduction failure. -/
def cpp03ClassDeleted : DiffEntry :=
  { label := "diff.cpp03.class", affected := ["class.default.ctor", "class.dtor", "class.copy.ctor",
      "class.copy.assign"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.class]/2 ([class.dtor]): implicit exception specification of
destructors -/

/-- Exception specifications ([except.spec]). -/
inductive ExceptionSpec where
  /-- No specification: any exception may escape. -/
  | none
  /-- Dynamic exception specification `throw(T...)` (removed from this
  revision). -/
  | dynamic (mayThrow : List String)
  /-- `noexcept(true)` (cannot throw) or `noexcept(false)` (may throw). -/
  | noexcept (isNoexcept : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- What happens when a function with this specification exits with an
exception `e`: it propagates, `std::terminate` is called ([except.terminate]),
or (ISO C++03, dynamic specification) `std::unexpected` is called. -/
inductive ThrowOutcome where
  | propagates
  | callsTerminate
  | callsUnexpected
  deriving Repr, DecidableEq, Inhabited

/-- [except.throw]/[except.spec]: an exception not covered by the
specification triggers `std::terminate` for `noexcept(true)` and
`std::unexpected` for a dynamic specification; with no specification or
`noexcept(false)` it propagates. -/
def throwOutcome (spec : ExceptionSpec) (e : String) : ThrowOutcome :=
  match spec with
  | .none => .propagates
  | .dynamic l => if e ∈ l then .propagates else .callsUnexpected
  | .noexcept true => .callsTerminate
  | .noexcept false => .propagates

/-- [class.dtor]/3: a user-declared destructor with no exception
specification has the implicit specification `noexcept(true)` unless its
body or members can throw; ISO C++03 gave it no specification at all. -/
def implicitDestructorSpec (lang : Lang) (bodyMayThrow : List String) : ExceptionSpec :=
  match lang with
  | .cpp03 => .none
  | _ => .noexcept bodyMayThrow.isEmpty

/- A destructor whose body (by inspection) cannot throw but does throw `E`
at run time: the exception propagates in ISO C++03 and calls
`std::terminate` (without `std::unexpected`) here. -/
#guard throwOutcome (implicitDestructorSpec .cpp03 []) "E" == .propagates
#guard throwOutcome (implicitDestructorSpec .cpp []) "E" == .callsTerminate
/- A body that may throw gets `noexcept(false)` here and the exception
propagates under both standards. -/
#guard throwOutcome (implicitDestructorSpec .cpp ["E"]) "E" == .propagates

/-- If a destructor's body can throw `e`, the exception propagates under
both standards: ISO C++03 gave the destructor no specification, and here
the implicit specification is `noexcept(false)`. -/
theorem throwOutcome_propagates_of_mem (lang : Lang) (body : List String) (e : String)
    (h₁ : body ≠ []) :
    throwOutcome (implicitDestructorSpec lang body) e = .propagates := by
  have hb : body.isEmpty = false := by simp [h₁]
  cases lang
  · simp [implicitDestructorSpec, throwOutcome]
  · show throwOutcome (.noexcept body.isEmpty) e = .propagates
    rw [hb]; rfl
  · show throwOutcome (.noexcept body.isEmpty) e = .propagates
    rw [hb]; rfl

/-- A destructor whose body cannot throw has a non-throwing implicit
specification here, so any exception it throws calls `std::terminate`; in
ISO C++03 it propagated. -/
theorem throwOutcome_terminate_of_empty (e : String) :
    throwOutcome (implicitDestructorSpec .cpp []) e = .callsTerminate := rfl

/-- Entry [diff.cpp03.class]/2. Rationale: clarification of destructor
requirements. -/
def cpp03ClassDtor : DiffEntry :=
  { label := "diff.cpp03.class", affected := ["class.dtor"], effect := .semanticsChanged }

/-- All entries of [diff.cpp03.class]. -/
def cpp03ClassEntries : List DiffEntry := [cpp03ClassDeleted, cpp03ClassDtor]

/-! ## [diff.cpp03.temp]/1 ([temp.param]): `export` repurposed for modules -/

/-- The syntactic contexts in which the keyword `export` can appear. -/
inductive ExportContext where
  /-- `export template ...`: exported template declaration (ISO C++03). -/
  | templateDeclaration
  /-- `export module m;` ([module]). -/
  | moduleDeclaration
  /-- `export import ...;` / `export namespace ...` etc. -/
  | otherDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- [temp.param]/[module.interface]: `export` before a template declaration
was well-formed in ISO C++03 and is ill-formed here (it is reserved for
module declarations); module declarations did not exist in ISO C++03. -/
def exportConformance (lang : Lang) (ctx : ExportContext) : Conformance :=
  match lang, ctx with
  | .cpp03, .templateDeclaration => .wellFormed
  | .cpp03, .moduleDeclaration => .illFormed
  | .cpp03, .otherDeclaration => .illFormed
  | .cpp, .templateDeclaration => .illFormed
  | .cpp, _ => .wellFormed
  | _, _ => .wellFormed

#guard exportConformance .cpp03 .templateDeclaration == .wellFormed
#guard exportConformance .cpp .templateDeclaration == .illFormed
#guard exportConformance .cpp .moduleDeclaration == .wellFormed

/-- Entry [diff.cpp03.temp]/1. Rationale: no implementation consensus for
the ISO C++03 meaning of `export`. -/
def cpp03TempExport : DiffEntry :=
  { label := "diff.cpp03.temp", affected := ["temp.param"], effect := .becomesIllFormed }

/-! ## [diff.cpp03.temp]/2 ([temp.arg]): `>>` closes two templates -/

/-- The tokens of the example: `X< Y< 1 >> 2 > > x;`. -/
def templateExampleTokens : List String :=
  ["X", "<", "Y", "<", "1", ">>", "2", ">", ">", "x", ";"]

/-- [temp.names]: when parsing a template-argument-list, a `>>` not nested
in parentheses closes two template-argument lists; in ISO C++03 `>>` was
always the right-shift operator. -/
def retokenizeAngles (lang : Lang) (templateDepth parenDepth : Nat) : List String → List String
  | [] => []
  | t :: ts =>
    if lang == .cpp && templateDepth > 0 && parenDepth == 0 && t == ">>" then
      ">" :: ">" :: retokenizeAngles lang (templateDepth - 2) parenDepth ts
    else if t == "<" then t :: retokenizeAngles lang (templateDepth + 1) parenDepth ts
    else if t == ">" then t :: retokenizeAngles lang (templateDepth - 1) parenDepth ts
    else if t == "(" then t :: retokenizeAngles lang templateDepth (parenDepth + 1) ts
    else if t == ")" then t :: retokenizeAngles lang templateDepth (parenDepth - 1) ts
    else t :: retokenizeAngles lang templateDepth parenDepth ts

#guard retokenizeAngles .cpp03 0 0 templateExampleTokens == templateExampleTokens
#guard retokenizeAngles .cpp 0 0 templateExampleTokens ==
        ["X", "<", "Y", "<", "1", ">", ">", "2", ">", ">", "x", ";"]

/-- Number of tokens of a template-argument-list up to and including its
closing `>`, where `<` opens a nested list. `none` if the list is not closed. -/
def scanTemplateArgs (depth : Nat) : List String → Option Nat
  | [] => none
  | ">" :: ts => if depth == 0 then some 1 else (scanTemplateArgs (depth - 1) ts).map (· + 1)
  | "<" :: ts => (scanTemplateArgs (depth + 1) ts).map (· + 1)
  | _ :: ts => (scanTemplateArgs depth ts).map (· + 1)

/-- Parses `id < args >` at the start of a token list and returns the rest. -/
def parseTemplateId : List String → Option (List String)
  | id :: "<" :: ts => (scanTemplateArgs 0 ts).map fun n => (id :: "<" :: ts).drop (n + 2)
  | _ => none

/-- An identifier token that is not a keyword: what a declarator-id can
start with ([dcl.name]). -/
def isIdentifierToken (t : String) : Bool :=
  match t.toList with
  | c :: cs => CppStd.Lex.isNondigit c && cs.all (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c)
      && t ∉ CppStd.Lex.keywords
  | [] => false

/-- The tokens after a template-id in a simple-declaration are well-formed
if they can start a declarator-id. -/
def afterTemplateIdWellFormed (toks : List String) : Bool :=
  match toks with
  | t :: _ => isIdentifierToken t
  | [] => false

/- ISO C++03: `>>` is a shift inside `Y< 1 >> 2 >`; both lists close at the
two `>` tokens and `x` is the declared name. -/
#guard (parseTemplateId (retokenizeAngles .cpp03 0 0 templateExampleTokens)) == some ["x", ";"]
/- This revision: `>>` closes both lists; `2 > > x ;` cannot follow. -/
#guard (parseTemplateId (retokenizeAngles .cpp 0 0 templateExampleTokens)) == some ["2", ">", ">", "x", ";"]
#guard afterTemplateIdWellFormed ["x", ";"] == true
#guard afterTemplateIdWellFormed ["2", ">", ">", "x", ";"] == false

/-- Entry [diff.cpp03.temp]/2. Rationale: considered a persistent but minor
annoyance. -/
def cpp03TempAngles : DiffEntry :=
  { label := "diff.cpp03.temp", affected := ["temp.arg"], effect := .expressionSemanticsChanged }

/-! ## [diff.cpp03.temp]/3 ([temp.dep.candidate]): dependent calls of
functions with internal linkage -/

/-- An overload candidate of a function call. -/
structure Candidate where
  /-- Parameter type (single parameter). -/
  param : Fundamental
  /-- Linkage of the function. -/
  linkage : Linkage
  deriving Repr, DecidableEq, Inhabited

/-- [temp.dep.candidate]: a function with internal linkage declared in the
template's translation unit is a candidate of a dependent call here; in
ISO C++03 it was not. -/
def candidateViable (lang : Lang) (dependent : Bool) (c : Candidate) : Bool :=
  !(dependent && lang == .cpp03 && c.linkage == .internal)

/-- Overload resolution among single-argument candidates with an `int`
argument: the first viable candidate whose parameter is `int` (exact match),
otherwise the first viable one (floating-integral conversion). -/
def isIntParam (c : Candidate) : Bool := c.param == .int

/-- Overload resolution of a call with argument `1` from a dependent context
([over.match.copy]): the first viable candidate with an `int` parameter is
selected, otherwise the first viable one; the order is unspecified here. -/
def selectCandidate (lang : Lang) (dependent : Bool) (cands : List Candidate) : Option Candidate :=
  let viable := cands.filter (candidateViable lang dependent)
  (viable.find? isIntParam).orElse (fun _ => viable.head?)

/-- The example: `f(int)` has internal linkage, `f(double)` external; a
dependent call `f(1)` selects `f(double)` in ISO C++03 and `f(int)` here. -/
def candInt : Candidate := ⟨.int, .internal⟩
/-- `f(double)` has external linkage in the example. -/
def candDouble : Candidate := ⟨.double, .external⟩

#guard selectCandidate .cpp03 true [candInt, candDouble] == some candDouble
#guard selectCandidate .cpp true [candInt, candDouble] == some candInt
/- A non-dependent call considers both in both standards. -/
#guard selectCandidate .cpp03 false [candInt, candDouble] == some candInt

/-- A candidate with external linkage is viable in every case. -/
theorem candidateViable_external (lang : Lang) (dep : Bool) (c : Candidate) (h : c.linkage = .external) :
    candidateViable lang dep c = true := by simp [candidateViable, h]

/-- Entry [diff.cpp03.temp]/3. Rationale: overly constrained, simplify
overload resolution rules. -/
def cpp03TempDependent : DiffEntry :=
  { label := "diff.cpp03.temp", affected := ["temp.dep.candidate"], effect := .mayFailToCompileOrDiffer }

/-- All entries of [diff.cpp03.temp]. -/
def cpp03TempEntries : List DiffEntry :=
  [cpp03TempExport, cpp03TempAngles, cpp03TempDependent]

end CppStd.Compatibility.Part02
