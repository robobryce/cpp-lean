import CppStd.Compatibility.Part01.Core
import CppStd.Compatibility.Part01.Headers
import CppStd.Compatibility.Part01.PpNumber
import CppStd.Compatibility.Part01.Cpp17

/-!
# [diff.cpp14] C++ and ISO C++ 2014
-/

namespace CppStd.Compatibility.Part01

/-! ## [diff.cpp14.lex] [lex]: lexical conventions -/

/-- Table of trigraph sequences ([lex.trigraph] of C++ 2014). -/
def trigraphs : List (String × Char) :=
  [ ("??=", '#'), ("??/", '\\'), ("??'", '^'), ("??(", '['), ("??)", ']'), ("??!", '|'),
    ("??<", '{'), ("??>", '}'), ("??-", '~') ]

/-- Apply the C++ 2014 trigraph mapping to a character sequence (outside raw
string literals). -/
def applyTrigraphs : List Char → List Char
  | '?' :: '?' :: c :: rest =>
    match trigraphs.find? fun t => t.1.toList == ['?', '?', c] with
    | some (_, r) => r :: applyTrigraphs rest
    | none => '?' :: applyTrigraphs ('?' :: c :: rest)
  | c :: rest => c :: applyTrigraphs rest
  | [] => []

/-- The implementation-defined mapping of input characters to the translation
character set ([lex.phases] phase 1) as far as trigraphs are concerned:
whether trigraphs are translated. -/
structure TrigraphSupport where
  /-- Whether the implementation translates trigraphs (as C++ 2014 required). -/
  translate : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Phase 1 result under revision `r` and implementation `impl`: C++ 2014
requires trigraph translation; this revision leaves it to the
implementation. -/
def phase1Trigraphs (r : Revision) (impl : TrigraphSupport) (cs : List Char) : List Char :=
  if r ≤ .cpp14 || impl.translate then applyTrigraphs cs else cs

/-- [diff.cpp14.lex] [lex.phases]: removal of trigraph support as a required
feature; valid C++ 2014 code that uses trigraphs may not be valid or may
have different semantics. -/
def trigraphStatus (r : Revision) (impl : TrigraphSupport) : Status :=
  if r ≤ .cpp14 || impl.translate then .defined else .implementationDefined

#guard phase1Trigraphs .cpp14 ⟨false⟩ "??=define".toList == "#define".toList
#guard phase1Trigraphs .current ⟨false⟩ "??=define".toList == "??=define".toList
#guard phase1Trigraphs .current ⟨true⟩ "??=define".toList == "#define".toList
#guard trigraphStatus .cpp14 ⟨false⟩ == .defined
#guard trigraphStatus .current ⟨false⟩ == .implementationDefined

/-- Each trigraph sequence maps to its single character. -/
theorem applyTrigraphs_table : ∀ t ∈ trigraphs, applyTrigraphs t.1.toList = [t.2] := by decide

/-- Characters that form no trigraph are unchanged. -/
theorem applyTrigraphs_no_trigraph : applyTrigraphs "a?b??c".toList = "a?b??c".toList := by decide

/-- The example of [diff.cpp14.lex] [lex.ppnumber]: `#define F(a) b ## a` and
`int b0p = F(0p+0);`. -/
def macroExampleTokens (r : Revision) : List (List String) :=
  splitMacroArgs (lexPp r "0p+0".toList)

/-- Expansion of `F(…)` with `b ## a`. -/
def expandF (r : Revision) (args : List (List String)) : Status × Option (List String) :=
  match args with
  | [arg] => (match paste r "b" arg with
    | some toks => (.defined, some toks)
    | none => (.illFormed, none))
  | _ => (.illFormed, none)

/-- [diff.cpp14.lex] [lex.ppnumber]: `pp-number` can contain `p`/`P` followed by
a sign; `0p+0` is three tokens in C++ 2014 and one token now, so the example
expands to `int b0p = b0p + 0;` in C++ 2014 and is ill-formed now. -/
def ppNumberMacroStatus (r : Revision) : Status :=
  (expandF r (macroExampleTokens r)).1

#guard macroExampleTokens .cpp14 == [["0p", "+", "0"]]
#guard macroExampleTokens .current == [["0p+0"]]
#guard expandF .cpp14 [["0p", "+", "0"]] == (.defined, some ["b0p", "+", "0"])
#guard ppNumberMacroStatus .cpp14 == .defined
#guard ppNumberMacroStatus .current == .illFormed
#guard (lexPp .cpp14 "0e1_p+0".toList) == ["0e1_p", "+", "0"]
#guard (lexPp .current "0e1_p+0".toList) == ["0e1_p+0"]

/-! ## [diff.cpp14.expr] [expr]: expressions -/

/-- [diff.cpp14.expr] [expr.post.incr], [expr.pre.incr]: increment of a `bool`
lvalue is ill-formed; in C++ 2014 `true++` was well-formed and yielded `true`. -/
def boolIncrement (r : Revision) (_b : Bool) : Status × Option Bool :=
  if r ≤ .cpp14 then (.defined, some true) else (.illFormed, none)

#guard boolIncrement .cpp14 false == (.defined, some true)
#guard boolIncrement .current false == (.illFormed, none)

/-- Over-alignment of a class in the example ([expr.new], [basic.align]). -/
inductive Alignment where
  /-- Alignment not exceeding the default (`__STDCPP_DEFAULT_NEW_ALIGNMENT__`). -/
  | default
  /-- Over-aligned. -/
  | overAligned
  deriving Repr, DecidableEq, Inhabited

/-- The global allocation function used by a `new-expression` for a class of
alignment `a` with no allocation functions of its own ([expr.new], [expr.delete]). -/
def allocationFunction (r : Revision) (hasOwnAlloc : Bool) (a : Alignment) : String :=
  if hasOwnAlloc then "class allocation function"
  else if r ≤ .cpp14 || a == .default then "::operator new(std::size_t)"
  else "::operator new(std::size_t, std::align_val_t)"

/- [diff.cpp14.expr] [expr.new], [expr.delete]: dynamic allocation mechanism
for over-aligned types. -/
#guard allocationFunction .cpp14 false .overAligned == "::operator new(std::size_t)"
#guard allocationFunction .current false .overAligned == "::operator new(std::size_t, std::align_val_t)"
#guard allocationFunction .current false .default == "::operator new(std::size_t)"
#guard allocationFunction .current true .overAligned == "class allocation function"

/-! ## [diff.cpp14.dcl.dcl] [dcl]: declarations -/

/-- [diff.cpp14.dcl.dcl] [dcl.stc]: removal of the `register`
storage-class-specifier. -/
def registerStatus (r : Revision) : Status :=
  if r ≤ .cpp14 then .defined else .illFormed

#guard registerStatus .cpp14 == .defined
#guard registerStatus .current == .illFormed

/-- Elements of a braced-init-list, by type. -/
inductive AutoElem where
  | int
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp14.dcl.dcl] [dcl.spec.auto]: `auto` deduction from a
braced-init-list deduces `std::initializer_list<int>` in C++ 2014 and `int`
(or is ill-formed for several elements) now. -/
def autoBraced (r : Revision) (elems : List AutoElem) : Status × String :=
  if elems.isEmpty then (.defined, "std::initializer_list<int>")
  else if r ≤ .cpp14 then (.defined, "std::initializer_list<int>")
  else match elems with
    | [_] => (.defined, "int")
    | _ => (.illFormed, "int")

#guard autoBraced .cpp14 [.int] == (.defined, "std::initializer_list<int>")
#guard autoBraced .current [.int] == (.defined, "int")
#guard autoBraced .current [.int, .int] == (.illFormed, "int")

/-- [diff.cpp14.dcl.dcl] [dcl.fct]: exception specifications are part of the
type system; `f(g1, g2)` deduces `T` as two different function types and is
ill-formed now. -/
def deduceExceptionSpecType (r : Revision) (fromFirst fromSecond : String) : Status :=
  if fromFirst == fromSecond then .defined
  else if r ≤ .cpp14 then .defined else .illFormed

#guard deduceExceptionSpecType .cpp14 "void() noexcept" "void()" == .defined
#guard deduceExceptionSpecType .current "void() noexcept" "void()" == .illFormed
#guard deduceExceptionSpecType .current "void()" "void()" == .defined

/-- The example of [diff.cpp14.dcl.dcl] [dcl.init.aggr]: `struct derived : base
{};` with a private default constructor in `base` and `friend struct derived;`. -/
def derivedAgg : ClassDesc := ⟨0, 0, false, false, 1, false⟩

/-- Whether the base's default constructor is accessible in a given context:
from `derived`'s implicit default constructor (a friend) it is, from aggregate
initialization (not a friend) it is not. -/
def baseDefaultCtorAccessible (fromDerivedMember : Bool) : Bool := fromDerivedMember

/-- [diff.cpp14.dcl.dcl] [dcl.init.aggr]: the definition of an aggregate is
extended to user-defined types with base classes; `derived d1{}` performs
aggregate initialization now and fails to access the base's private default
constructor, whereas `derived d2;` still default-initializes through
`derived`'s constructor. -/
def derivedInitStatus (r : Revision) (braced : Bool) : Status :=
  if braced then
    if isAggregate r derivedAgg then (if baseDefaultCtorAccessible false then .defined else .illFormed)
    else .defined
  else .defined

#guard isAggregate .cpp14 derivedAgg == false
#guard isAggregate .cpp17 derivedAgg == true
#guard derivedInitStatus .cpp14 true == .defined
#guard derivedInitStatus .current true == .illFormed
#guard derivedInitStatus .current false == .defined

/-! ## [diff.cpp14.class], [diff.cpp14.temp] -/

/-- Candidates for `B b(42L)` in the example of [class.inhctor.init]. -/
inductive BCandidate where
  /-- The inherited constructor `A(int)`, in C++ 2014 as the synthesized `B<long>(long)`. -/
  | inheritedAsTemplate
  /-- `B(int)`. -/
  | ownInt
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp14.class] [class.inhctor.init]: inheriting a constructor no longer
injects a constructor into the derived class; `B b(42L)` now calls
`B(int)` and called the inherited `B<long>(long)` (which called `A(int)`) in
C++ 2014. -/
def inheritingCtorCall (r : Revision) : BCandidate :=
  if r ≤ .cpp14 then .inheritedAsTemplate else .ownInt

#guard inheritingCtorCall .cpp14 == .inheritedAsTemplate
#guard inheritingCtorCall .current == .ownInt

/-- Candidates for `foo(p)` in the example of [temp.deduct.type]. -/
inductive FooCandidate where
  /-- The function template `template <typename T, T N> int foo(A<N>*)`, deleted. -/
  | templateDeleted
  /-- `void foo(void*)`. -/
  | voidPointer
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp14.temp] [temp.deduct.type]: deduction from the type of a constant
template argument is allowed; `foo(p)` with `A<0>*` selects the deleted
template now (ill-formed) and called `foo(void*)` in C++ 2014. -/
def constantTemplateArgDeduction (r : Revision) : Status × FooCandidate :=
  if r ≤ .cpp14 then (.defined, .voidPointer) else (.illFormed, .templateDeleted)

#guard constantTemplateArgDeduction .cpp14 == (.defined, .voidPointer)
#guard constantTemplateArgDeduction .current == (.illFormed, .templateDeleted)

/-! ## [diff.cpp14.except] [except]: exception handling -/

/-- A dynamic exception specification `throw(X…)`: whether it is
potentially-throwing. -/
structure DynamicExcSpec where
  nonThrowing : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp14.except] [except.spec]: dynamic exception specifications are
removed: a declaration with one is ill-formed; violating a non-throwing one
called `unexpected` in C++ 2014 and calls `terminate` now, with stack
unwinding unspecified. -/
def dynamicExcSpec (r : Revision) (s : DynamicExcSpec) : Status × String :=
  if r ≤ .cpp14 then
    (.defined, if s.nonThrowing then "std::unexpected" else "propagates")
  else
    (.illFormed, if s.nonThrowing then "std::terminate; unwinding unspecified" else "propagates")

#guard dynamicExcSpec .cpp14 ⟨true⟩ == (.defined, "std::unexpected")
#guard dynamicExcSpec .current ⟨true⟩ == (.illFormed, "std::terminate; unwinding unspecified")
#guard (dynamicExcSpec .current ⟨false⟩).1 == .illFormed

/-! ## [diff.cpp14.library], [diff.cpp14.utilities] -/

/-- [diff.cpp14.library] [headers]: the new headers. -/
def cpp14HeadersEntry : DiffEntry := ⟨.cpp14, ["headers"], .newFeature, .mayBeIllFormed, false⟩

/-- [diff.cpp14.library] [namespace.future]: the namespaces `std` followed by
an arbitrary sequence of digits are reserved for future standardization. -/
def reservedNamespace (r : Revision) (name : String) : Status :=
  if r ≤ .cpp14 then .defined
  else if hasPrefix "std" name && (name.drop 3).all (·.isDigit) && name.length > 3 then .illFormed
  else .defined

#guard reservedNamespace .cpp14 "std2" == .defined
#guard reservedNamespace .current "std2" == .illFormed
#guard reservedNamespace .current "std" == .defined
#guard reservedNamespace .current "stdx" == .defined

/-- [diff.cpp14.utilities] [func.wrap]: constructors taking allocators are
removed and uses-allocator construction does not pass an allocator to
`std::function` constructors. -/
def functionAllocatorCtor (r : Revision) : Status :=
  if r ≤ .cpp14 then .defined else .absent

/-- [diff.cpp14.utilities] [util.smartptr.shared]: conversions from
`unique_ptr<int[]>` to `shared_ptr<int>`: the pointer type `int(*)[]` is not
compatible with `int*` since this revision. -/
def sharedPtrFromUniquePtrArray (r : Revision) : Status :=
  if r ≤ .cpp14 then .defined else .illFormed

#guard functionAllocatorCtor .cpp14 == .defined
#guard functionAllocatorCtor .current == .absent
#guard sharedPtrFromUniquePtrArray .cpp14 == .defined
#guard sharedPtrFromUniquePtrArray .current == .illFormed

/-! ## [diff.cpp14.containers], [diff.cpp14.string] -/

/-- [diff.cpp14.containers] [associative.reqmts]: associative containers
require their comparison object's call operator to be const; a `const` container
whose comparison object has a non-const call operator fails to compile now. -/
def findWithNonConstCompare (r : Revision) (callOperatorConst : Bool) (containerConst : Bool) : Status :=
  if callOperatorConst || !containerConst then .defined
  else if r ≤ .cpp14 then .defined else .illFormed

#guard findWithNonConstCompare .cpp14 false true == .defined
#guard findWithNonConstCompare .current false true == .illFormed
#guard findWithNonConstCompare .current true true == .defined

/-- Overloads for the example of [diff.cpp14.string]. -/
inductive FOverload where
  | charPtr | constCharPtr
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp14.string] [basic.string]: the non-const `.data()` member is
added; `f(s.data())` with `f(char*)` deleted and `f(const char*)` selects the
deleted overload now and called `f(const char*)` in C++ 2014. -/
def dataCallStatus (r : Revision) : Resolution × Status :=
  let dataIsConst := r ≤ .cpp14
  let cands : List Candidate :=
    [ { name := "f(char*)", ranks := [if dataIsConst then .none else .exact] },
      { name := "f(const char*)", ranks := [if dataIsConst then .exact else .none] } ]
  match resolve cands with
  | .selected "f(char*)" => (.selected "f(char*)", .illFormed)
  | .selected n => (.selected n, .defined)
  | res => (res, .illFormed)

#guard dataCallStatus .cpp14 == (.selected "f(const char*)", .defined)
#guard dataCallStatus .current == (.selected "f(char*)", .illFormed)

/-! ## [diff.cpp14.depr] [depr]: compatibility features -/

/-- Library names removed in this revision's `\nodiffref` entries of
[diff.cpp14.depr]. -/
def removedCpp14Names : List String :=
  ["auto_ptr", "unary_function", "binary_function", "random_shuffle", "ptr_fun", "mem_fun",
    "mem_fun_ref", "bind1st", "bind2nd"]

/-- The old iostreams members ([depr.ios.members]) removed by the second
`\nodiffref` entry; their names are a parameter since [depr.ios.members] is
outside this unit. -/
def cpp14LibraryNameStatus (r : Revision) (old : List String) (name : String) : Status :=
  if removedCpp14Names.contains name || old.contains name then
    if r ≤ .cpp14 then .defined else .absent
  else .defined

#guard cpp14LibraryNameStatus .cpp14 [] "auto_ptr" == .defined
#guard cpp14LibraryNameStatus .current [] "auto_ptr" == .absent
#guard cpp14LibraryNameStatus .current ["attach"] "attach" == .absent
#guard cpp14LibraryNameStatus .current [] "unique_ptr" == .defined

/-! ## Entries of [diff.cpp14] -/

/-- The entries listed under [diff.cpp14], in draft order. -/
def cpp14Entries : List DiffEntry :=
  [ ⟨.cpp14, ["lex.phases"], .removal, .mayBeIllFormed, false⟩,
    ⟨.cpp14, ["lex.ppnumber"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp14, ["expr.post.incr", "expr.pre.incr"], .restriction, .illFormed, false⟩,
    ⟨.cpp14, ["expr.new", "expr.delete"], .redefinition, .mayChangeMeaning, false⟩,
    ⟨.cpp14, ["dcl.stc"], .removal, .illFormed, false⟩,
    ⟨.cpp14, ["dcl.spec.auto"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp14, ["dcl.fct"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp14, ["dcl.init.aggr"], .relaxation, .mayBeIllFormed, true⟩,
    ⟨.cpp14, ["class.inhctor.init"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp14, ["temp.deduct.type"], .relaxation, .mayBeIllFormed, true⟩,
    ⟨.cpp14, ["except.spec"], .removal, .illFormed, false⟩,
    cpp14HeadersEntry,
    ⟨.cpp14, ["namespace.future"], .restriction, .mayBeIllFormed, false⟩,
    ⟨.cpp14, ["func.wrap"], .removal, .removed, false⟩,
    ⟨.cpp14, ["util.smartptr.shared"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp14, ["associative.reqmts"], .restriction, .mayBeIllFormed, true⟩,
    ⟨.cpp14, ["basic.string"], .relaxation, .mayBeIllFormed, true⟩,
    ⟨.cpp14, [], .removal, .removed, false⟩,
    ⟨.cpp14, [], .removal, .removed, false⟩ ]

theorem cpp14Entries_count : cpp14Entries.length = 19 := by decide
theorem cpp14Entries_since : ∀ e ∈ cpp14Entries, e.since = .cpp14 := by decide

end CppStd.Compatibility.Part01
