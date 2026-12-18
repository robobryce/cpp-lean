import CppStd.Compatibility.Part01.Core
import CppStd.Compatibility.Part01.Headers

/-!
# [diff.cpp23] C++ and ISO C++ 2023
-/

namespace CppStd.Compatibility.Part01

/-! ## [diff.cpp23.lex] [lex]: lexical conventions -/

/-- Punctuation and operators relevant to the lexical examples, longest
first ([lex.operators]); whether `^^` is an operator depends on the edition. -/
def opsLex (hasCaretCaret : Bool) : List String :=
  (if hasCaretCaret then ["^^"] else []) ++ ["::", "^", "&", "{", "}", "(", ")", "*", ";"]

/-- Tokenization of a spelling under an edition: C++ 2023 has no `^^`
operator, this revision does. -/
def lexTokens (r : Revision) (cs : List Char) : List String :=
  tokenise (opsLex (.cpp23 < r)) (fun c => c.isAlphanum || c == '_') cs

/- The example `int i = &C::operator^^C{};`: C++ 2023 reads `operator^`
followed by `^ C{}` (a valid XOR of a pointer to member function and a
temporary), this revision reads the member name `operator^^`, which `C` does
not declare. -/
#guard lexTokens .cpp23 "&C::operator^^C{}".toList == ["&", "C", "::", "operator", "^", "^", "C", "{", "}"]
#guard lexTokens .current "&C::operator^^C{}".toList == ["&", "C", "::", "operator", "^^", "C", "{", "}"]

/-- Members named `operator^` of class `C` in the example. -/
def exampleCOperators : List String := ["operator^"]

/-- The declarator-id following `operator` in a token stream: the next
token, or `operator` followed by that token. -/
def memberNameAfterOperator (toks : List String) : Option String :=
  match toks.dropWhile (· != "operator") with
  | "operator" :: op :: _ => some ("operator" ++ op)
  | _ => none

/-- [diff.cpp23.lex] [lex.operators]: the new operator `^^`; valid C++ 2023
code that contains two consecutive `^` tokens can be ill-formed now. -/
def caretCaretStatus (r : Revision) (cs : List Char) : Status :=
  match memberNameAfterOperator (lexTokens r cs) with
  | some name => if name ∈ exampleCOperators then .defined else .illFormed
  | none => .defined

#guard caretCaretStatus .cpp23 "&C::operator^^C{}".toList == .defined
#guard caretCaretStatus .current "&C::operator^^C{}".toList == .illFormed

/-- [diff.cpp23.lex] [lex.key]: `contract_assert` is a keyword; valid C++ 2023
code using it as an identifier is not valid now. -/
def contractAssertAsIdentifier (r : Revision) : Status :=
  identifierStatus r "contract_assert"

#guard contractAssertAsIdentifier .cpp23 == .defined
#guard contractAssertAsIdentifier .current == .illFormed

/-! ## [diff.cpp23.expr] [expr]: expressions -/

/-- Operand of an arithmetic, relational or conditional expression in the
examples of [expr.arith.conv]: a value of an enumeration type, of a
floating-point type, or of `int`. -/
inductive ArithOperand where
  /-- An enumeration type, identified by its id. -/
  | enum (id : Nat)
  /-- A floating-point type. -/
  | float
  /-- `int`. -/
  | int
  deriving Repr, DecidableEq, Inhabited

/-- The usual arithmetic conversions ([expr.arith.conv]) applied to two
operands: the common type, or ill-formed. C++ 2023 converted an enumeration
operand to `int` when paired with an enumeration of a different type or with
a floating-point type; this revision makes those combinations ill-formed. -/
def arithConvResult (r : Revision) (a b : ArithOperand) : Option ArithOperand :=
  if a == b then some a
  else match a, b with
    | .enum _, .int | .int, .enum _ => some .int
    | .int, .float | .float, .int | .enum _, .float | .float, .enum _ =>
      if r ≤ .cpp23 then some .float else none
    | .enum _, .enum _ => if r ≤ .cpp23 then some .int else none
    | _, _ => none

/-- [diff.cpp23.expr] [expr.arith.conv]: operations mixing a value of an
enumeration type and a value of a different enumeration type or of a
floating-point type are no longer valid. Applies to binary arithmetic,
relational operators and the conditional operator alike. -/
def mixedEnumStatus (r : Revision) (a b : ArithOperand) : Status :=
  if (arithConvResult r a b).isSome then .defined else .illFormed

#guard mixedEnumStatus .cpp23 (.enum 1) .float == .defined
#guard mixedEnumStatus .current (.enum 1) .float == .illFormed   -- e <= 3.7
#guard mixedEnumStatus .current (.enum 2) (.enum 1) == .illFormed -- f - e
#guard mixedEnumStatus .current (.enum 1) (.enum 2) == .illFormed -- true ? e : f
#guard mixedEnumStatus .current (.enum 1) (.enum 1) == .defined
#guard mixedEnumStatus .current (.enum 1) .int == .defined

theorem arithConvResult_refl (r : Revision) (a : ArithOperand) :
    arithConvResult r a a = some a := by simp [arithConvResult]

/-- Two distinct enumeration types no longer have a common type. -/
theorem arithConvResult_current_diffEnums (i j : Nat) (h : i ≠ j) :
    arithConvResult .current (.enum i) (.enum j) = none := by
  simp [arithConvResult, h, show ¬(Revision.current ≤ Revision.cpp23) from by decide]

/-- Operand kind of a comparison ([expr.rel], [expr.eq]). -/
inductive CompareOperand where
  /-- An array object (of array type). -/
  | array
  /-- A pointer, e.g. `+arr`. -/
  | pointer
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp23.expr] [expr.rel], [expr.eq]: comparing two objects of array
type is no longer valid; in C++ 2023 the arrays decayed to pointers and the
addresses were compared (equality of pointers to different arrays is `false`;
their ordering is unspecified). -/
def arrayCompare (r : Revision) (a b : CompareOperand) : Status × Option Bool :=
  match a, b with
  | .array, .array =>
    if r ≤ .cpp23 then (.defined, none) else (.illFormed, none)
  | _, _ => (.defined, none)

/-- Whether the comparison is defined for two distinct arrays under
revision `r` ([expr.eq] yields `false`; [expr.rel] is unspecified). -/
def arrayEqResult (a b : CompareOperand) : Status :=
  (arrayCompare .current a b).1

/- Equality of two array objects: C++ 2023 compares addresses (`false` for
distinct arrays); now ill-formed. -/
#guard arrayCompare .cpp23 .array .array == (.defined, none)
#guard arrayCompare .current .array .array == (.illFormed, none)
#guard arrayCompare .current .array .pointer == (.defined, none)
#guard arrayCompare .current .pointer .array == (.defined, none)

/-- Status of `arr1 == arr2`, `arr1 == +arr2` and `arr1 < +arr2`: the
first is ill-formed now; the others compare addresses, with an unspecified
result for `<` between unrelated arrays. -/
def arrayCompareStatus (r : Revision) (op : String) (a b : CompareOperand) : Status :=
  if (arrayCompare r a b).1 == .illFormed then .illFormed
  else if op == "<" then .unspecified else .defined

/-- Completeness of a class type at a `delete` ([expr.delete]). -/
inductive ClassCompleteness where
  | complete | incomplete
  deriving Repr, DecidableEq, Inhabited

/-- [diff.cpp23.expr] [expr.delete]: calling `delete` on a pointer to an
incomplete class type is ill-formed; in C++ 2023 it was well-formed with
undefined behavior. -/
def deleteStatus (r : Revision) (c : ClassCompleteness) : Status :=
  if c == .complete then .defined
  else if r ≤ .cpp23 then .undefined else .illFormed

#guard deleteStatus .cpp23 .incomplete == .undefined
#guard deleteStatus .current .incomplete == .illFormed
#guard deleteStatus .current .complete == .defined

/-! ## [diff.cpp23.dcl.dcl] [dcl]: declarations -/

/-- How an implementation may store the backing arrays of two
`initializer_list` objects ([dcl.init.list]): in unrelated storage, or
overlapping (the example's `{2,3}` sharing the tail of `{1,2,3}`). -/
inductive BackingLayout where
  | disjoint | overlapping
  deriving Repr, DecidableEq, Inhabited

/-- Whether `a.begin() != b.begin() + 1` holds for the example's
`ne({2,3}, {1,2,3})` given the layout. -/
def backingPointersDiffer : BackingLayout → Bool
  | .disjoint => true | .overlapping => false

/-- [diff.cpp23.dcl.dcl] [dcl.init.list]: pointer comparisons between the
backing arrays of `initializer_list` objects are unspecified; in C++ 2023
the result followed from the implementation's storage. -/
def backingArrayCompare (r : Revision) (layout : BackingLayout) : Status × Option Bool :=
  if r ≤ .cpp23 then (.implementationDefined, some (backingPointersDiffer layout))
  else (.unspecified, none)

#guard backingArrayCompare .cpp23 .overlapping == (.implementationDefined, some false)
#guard backingArrayCompare .current .overlapping == (.unspecified, none)
#guard backingArrayCompare .current .disjoint == (.unspecified, none)

/-- An abbreviated function parameter with a pack ([dcl.fct]): `T... [n]`
with no declarator-id, or `T... ptr[n]` with one. -/
inductive AbbreviatedPackParam where
  /-- `T... [1]`: no declarator-id. -/
  | noDeclarator
  /-- `T... ptr[1]`. -/
  | withDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- Meaning of an abbreviated pack parameter under a revision: a pack of
parameters (one per pack element), or — for `T...[n]` since this revision —
a `pack-index-specifier` naming a single type, hence one parameter. -/
def abbreviatedPackArity (r : Revision) (p : AbbreviatedPackParam) (packSize : Nat) : Nat :=
  if p == .noDeclarator && .cpp23 < r then 1 else packSize

/-- [diff.cpp23.dcl.dcl] [dcl.array]: `T...[n]` is now a
`pack-index-specifier`; valid C++ 2023 code that declares a pack of
parameters without specifying a declarator-id becomes ill-formed. -/
def abbreviatedPackCall (r : Revision) (p : AbbreviatedPackParam) (packSize nargs : Nat) : Status :=
  if abbreviatedPackArity r p packSize == nargs then .defined else .illFormed

#guard abbreviatedPackCall .cpp23 .noDeclarator 2 2 == .defined   -- f<int, double>(nullptr, nullptr)
#guard abbreviatedPackCall .current .noDeclarator 2 2 == .illFormed
#guard abbreviatedPackCall .current .withDeclarator 2 2 == .defined -- g<int, double>(nullptr, nullptr)

/-- Attribute punctuation, longest first ([dcl.attr.grammar]): `:]` is an
operator only since this revision. -/
def opsAttr (r : Revision) : List String :=
  (if .cpp23 < r then [":]"] else []) ++ ["[", "]", ":", ";"]

/-- Tokens of an attribute-specifier under revision `r`. -/
def attrTokens (r : Revision) (cs : List Char) : List String :=
  tokenise (opsAttr r) (fun c => c.isAlphanum || c == '_') cs

/-- An attribute-specifier `[[using ns: …]]` is well-formed if the
`attribute-using-prefix` ends with a `:` token (not swallowed into a `:]`
token) and the two brackets are closed by `]` tokens ([dcl.attr.grammar]). -/
def attributeListWF (toks : List String) : Bool :=
  match toks.dropWhile (· != "[") with
  | "[" :: "[" :: "using" :: _ :: ":" :: rest => !toks.contains ":]" && rest.take 2 == ["]", "]"]
  | _ => false

/-- [diff.cpp23.dcl.dcl] [dcl.attr.grammar]: new token `:]`; an
attribute-specifier with an `attribute-using-prefix` but no attributes and
no whitespace is ill-formed. -/
def attributeStatus (r : Revision) (cs : List Char) : Status :=
  if attributeListWF (attrTokens r cs) then .defined else .illFormed

#guard attrTokens .cpp23 "[[using CC:]]".toList == ["[", "[", "using", "CC", ":", "]", "]"]
#guard attrTokens .current "[[using CC:]]".toList == ["[", "[", "using", "CC", ":]", "]"]
#guard attributeStatus .cpp23 "struct [[using CC:]] C;".toList == .defined
#guard attributeStatus .current "struct [[using CC:]] C;".toList == .illFormed
#guard attributeStatus .current "struct [[using DD: ]] D;".toList == .defined

/-! ## [diff.cpp23.temp] [temp]: templates -/

/-- Type of a constraint expression ([temp.constr.constraint]): an atomic
constraint's expression shall be of type `bool`. -/
inductive ConstraintType where
  | bool | int
  deriving Repr, DecidableEq, Inhabited

/-- A constraint as the example of [temp.constr] writes it: an atomic
constraint, or a fold expression whose elements are atomic constraints of
the given type. -/
inductive Constraint where
  /-- A single atomic constraint whose expression has the given type. -/
  | atomic (ty : ConstraintType)
  /-- `(X && ...)`: a fold over elements of type `ty`. C++ 2023 treated the
  whole fold as one atomic constraint of type `bool`. -/
  | fold (ty : ConstraintType)
  deriving Repr, DecidableEq, Inhabited

/-- The constraint expression `(T::compare(U{}) && …)` parsed under `r`:
one atomic constraint of type `bool` in C++ 2023, a fold of atomic
constraints of the element type in this revision. -/
def parseFoldConstraint (r : Revision) (elemType : ConstraintType) : Constraint :=
  if r ≤ .cpp23 then .atomic .bool else .fold elemType

/-- [diff.cpp23.temp] [temp.constr]: some atomic constraints become fold
expanded constraints; a fold of atomic constraints of non-`bool` type is
ill-formed. -/
def constraintStatus (c : Constraint) : Status :=
  match c with
  | .atomic .bool => .defined
  | .atomic .int => .illFormed
  | .fold .bool => .defined
  | .fold .int => .illFormed

#guard constraintStatus (parseFoldConstraint .cpp23 .int) == .defined
#guard constraintStatus (parseFoldConstraint .current .int) == .illFormed
#guard constraintStatus (parseFoldConstraint .current .bool) == .defined

/-- Deduced type of `T` in the example of [temp.deduct.call]. -/
inductive DeducedT where
  /-- `int&`. -/
  | intLvalueRef
  /-- `short`. -/
  | short
  deriving Repr, DecidableEq, Inhabited

/-- The result of trial deduction against the overload set `g` for the
parameter `void(*)(T&&)`, as the draft's example states it: deduction from
#1 does not succeed, deductions from #2 and #3 both succeed with `T = short`. -/
def exampleTrialOutcomes : List (String × Option DeducedT) :=
  [ ("#1", none), ("#2", some .short), ("#3", some .short) ]

/-- [temp.deduct.type]: if all successful trial deductions yield the same
deduced `A`, that is the result; otherwise the parameter is a non-deduced
context. -/
def trialDeduction (outcomes : List (String × Option DeducedT)) : Option DeducedT :=
  let successes := outcomes.filterMap (·.2)
  match successes with
  | [] => none
  | t :: rest => if rest.all (· == t) then some t else none

/-- [diff.cpp23.temp] [temp.deduct.call]: template argument deduction from
overload sets succeeds in more cases; with constraints considered, `f(x, g)`
is ill-formed since `T` is deduced as `int&` from `x` and as `short` from
the overload set. C++ 2023 deduced `T = int&` and called `f`. -/
def overloadedSetDeductionStatus (r : Revision) : Status :=
  if r ≤ .cpp23 then .defined
  else match trialDeduction exampleTrialOutcomes with
    | none => .defined
    | some .intLvalueRef => .defined
    | some .short => .illFormed

#guard overloadedSetDeductionStatus .cpp23 == .defined
#guard overloadedSetDeductionStatus .current == .illFormed

/-! ## [diff.cpp23.cpp] [cpp]: preprocessing directives -/

/-- Attribute-tokens specified in [dcl.attr] that may not be used as macro
names since this revision (unless otherwise specified). -/
def attributeNameTokens : List String :=
  ["nodiscard", "maybe_unused", "noreturn", "deprecated", "fallthrough", "likely", "unlikely",
    "carry_dependency", "no_unique_address", "assume"]

/-- [diff.cpp23.cpp] [cpp.replace.general]: keywords, identifiers with
special meaning and attribute-tokens may not be used as macro names. -/
def macroNameStatus (r : Revision) (name : String) : Status :=
  if (keywordsOf r).contains name then .illFormed
  else if .cpp23 < r && (CppStd.Lex.specialIdentifiers.contains name || attributeNameTokens.contains name)
    then .illFormed
  else .defined

#guard macroNameStatus .cpp23 "post" == .defined
#guard macroNameStatus .cpp23 "pre" == .defined
#guard macroNameStatus .current "post" == .illFormed
#guard macroNameStatus .current "pre" == .illFormed
#guard macroNameStatus .cpp23 "nodiscard" == .defined
#guard macroNameStatus .current "nodiscard" == .illFormed
#guard macroNameStatus .current "FOO" == .defined

/-! ## [diff.cpp23.library], [diff.cpp23.mem], [diff.cpp23.strings] -/

/-- [diff.cpp23.library] [headers]: new headers; valid C++ 2023 code that
includes headers with these names may be invalid. -/
def cpp23HeadersEntry : DiffEntry :=
  ⟨.cpp23, ["headers"], .newFeature, .mayBeIllFormed, false⟩

/-- [diff.cpp23.mem] [c.malloc]: `realloc` with a non-null pointer and zero
size has erroneous behavior (the C standard library does not define it). -/
def reallocStatus (r : Revision) (ptr : Option Nat) (size : Nat) : Status :=
  if ptr.isNone || size ≠ 0 then .defined
  else if r ≤ .cpp23 then .undefined else .erroneous

#guard reallocStatus .cpp23 (some 1) 0 == .undefined
#guard reallocStatus .current (some 1) 0 == .erroneous
#guard reallocStatus .current none 0 == .defined
#guard reallocStatus .current (some 1) 8 == .defined

/-- A decimal floating-point value as a significand: `digits` and an
exponent such that the value is `0.d₁d₂… × 10^exp` (the form [to.chars]
produces). -/
structure Decimal where
  /-- Significant digits, first nonzero. -/
  digits : List Nat
  /-- Power of ten of the leading digit. -/
  exp : Int
  deriving Repr, DecidableEq

/-- The significand as a natural number. -/
def Decimal.digitInt (d : Decimal) : Nat := d.digits.foldl (fun a x => a * 10 + x) 0

/-- The value scaled by `10^p`, rounded half up: `round(value × 10^p)`. -/
def Decimal.scaled (d : Decimal) (p : Nat) : Int :=
  let k := d.exp - d.digits.length + (p : Int)
  if 0 ≤ k then (d.digitInt * 10 ^ k.natAbs : Int)
  else
    let q := 10 ^ k.natAbs
    ((d.digitInt + q / 2) / q : Int)

/-- Fixed notation with `p` fractional digits (as `printf("%.*f")`). -/
def fmtFixed (scaled : Int) (p : Nat) : String :=
  let s := (if scaled < 0 then -scaled else scaled).natAbs
  let str := toString s
  let str := if str.length ≤ p then String.ofList (List.replicate (p + 1 - str.length) '0') ++ str else str
  let intPart := str.take (str.length - p)
  let frac := str.drop (str.length - p)
  (if scaled < 0 then "-" else "") ++ intPart ++ (if p == 0 then "" else "." ++ frac)

/-- Scientific notation `d.ddde±XX` ([to.chars], `printf("%.*e")` style with
at least two exponent digits). -/
def fmtScientific (digits : List Nat) (e : Int) : String :=
  let first := toString (digits.head?.getD 0)
  let rest := String.ofList ((digits.drop 1).map fun d => (toString d).toList.head!)
  let ex := e - 1
  first ++ (if rest.length > 0 then "." ++ rest else "") ++ "e" ++ (if ex < 0 then "-" else "+") ++
    (if ex.natAbs < 10 then "0" else "") ++ toString ex.natAbs

/-- Whether a character is alphanumeric. -/
def Char.isAlphanum (c : Char) : Bool := c.isAlpha || c.isDigit

/-- General notation ([to.chars.general]): fixed if `-4 ≤ X < P`, where `X`
is the exponent in `d.ddd` form and `P` the number of significant digits;
scientific otherwise. -/
def fmtGeneral (d : Decimal) : String :=
  let x := d.exp - 1
  let p := (d.digits.length : Int)
  let fracDigits := if x + 1 < p then (p - x - 1).natAbs else 0
  if -4 ≤ x && x < p then fmtFixed (d.scaled fracDigits) fracDigits
  else fmtScientific d.digits d.exp

/-- The example's `1e-7` as a significand: `0.1 × 10⁻⁶`. -/
def oneEminus7 : Decimal := ⟨[1], -6⟩

/-- [diff.cpp23.strings] [string.conversions]: output of the floating-point
overloads of `to_string`; C++ 2023 formatted `1e-7` as `"0.000000"` (as
`sprintf("%f")`, with `'.'` possibly changed by the global C locale), this
revision as `"1e-07"`. -/
def to_string_double (r : Revision) (d : Decimal) : String :=
  if r ≤ .cpp23 then fmtFixed (d.scaled 6) 6 else fmtGeneral d

#guard to_string_double .cpp23 oneEminus7 == "0.000000"
#guard to_string_double .current oneEminus7 == "1e-07"

/-! ## [diff.cpp23.io] [input.output]: input/output library -/

/-- The type of the second argument of `istream::ignore` in the example. -/
inductive IgnoreArg where
  /-- `'\xA1'`: a `char`. -/
  | char
  /-- `int`. -/
  | int
  /-- `-1L`: a `long`. -/
  | long
  deriving Repr, DecidableEq, Inhabited

/-- The `ignore` overloads of an edition: `(streamsize, int)` and, since this
revision, `(streamsize, char)`. -/
def ignoreCandidates (r : Revision) : List (String × IgnoreArg) :=
  [("ignore(streamsize, int)", .int)] ++ (if .cpp23 < r then [("ignore(streamsize, char)", .char)] else [])

/-- Rank of the conversion of an argument to the overload's second parameter. -/
def ignoreConv (arg : IgnoreArg) (param : IgnoreArg) : ConvRank :=
  if arg == param then .exact
  else match arg, param with
    | .char, .int => .promotion
    | .long, .int | .long, .char => .conversion
    | _, _ => .none

/-- Overload resolution for `in.ignore(100, arg)`. -/
def ignoreResolve (r : Revision) (arg : IgnoreArg) : Resolution :=
  resolve ((ignoreCandidates r).map fun (n, p) => ⟨n, [.exact, ignoreConv arg p]⟩)

/-- [diff.cpp23.io] [istream.unformatted]: overloaded
`basic_istream<char, traits>::ignore`; calls with a `char` delimiter change
behavior and calls with an argument of a type other than `int` or `char` can
become ill-formed. -/
def ignoreStatus (r : Revision) (arg : IgnoreArg) : Status :=
  match ignoreResolve r arg with
  | .selected _ => .defined
  | .noViable | .ambiguous => .illFormed

#guard ignoreResolve .cpp23 .char == .selected "ignore(streamsize, int)"
#guard ignoreResolve .current .char == .selected "ignore(streamsize, char)"
#guard ignoreResolve .cpp23 .long == .selected "ignore(streamsize, int)"
#guard ignoreResolve .current .long == .ambiguous
#guard ignoreStatus .current .long == .illFormed

/-- Integer value of a `char` delimiter as seen by the two overloads: the
`char` overload compares `char` values (in the example's UTF-8 bytes,
`'\xA1'` is the byte 0xA1), the `int` overload receives the result of the
conversion to `int`, which for a signed `char` is negative and never equal
to a character. -/
def delimiterValue (r : Revision) (c : Char) : Int :=
  if .cpp23 < r then c.toNat
  else if c.toNat < 128 then c.toNat else c.toNat - 256

/-- Number of characters `ignore(100, delim)` extracts from `cs` before
stopping at the delimiter (`eof` ends it too). -/
def ignoreCount (r : Revision) (delim : Char) (cs : List Char) : Nat :=
  let dv := delimiterValue r delim
  let rec go : List Char → Nat → Nat
    | [], _ => 0
    | c :: rest, n =>
      if n == 100 then 0
      else if (c.toNat : Int) == dv then 0
      else 1 + go rest (n + 1)
  go cs 0

/-- The example's stream content. -/
def clownFace : List Char := ['\xF0', '\x9F', '\xA4', '\xA1', ' ', 'C', 'l', 'o', 'w', 'n', ' ', 'F', 'a', 'c', 'e']

#guard ignoreCount .cpp23 '\xA1' clownFace == 15
#guard ignoreCount .current '\xA1' clownFace == 3

/-! ## [diff.cpp23.depr] [depr]: compatibility features -/

/-- The `is_always_equal` member of an allocator `a` as `allocator_traits<a>`
sees it under revision `r`: inherited from `std::allocator<T>` in C++ 2023,
and only present for allocators that are empty since this revision
(`allocator_traits::is_always_equal` defaults to `is_empty`). -/
def allocatorTraitsIsAlwaysEqual (r : Revision) (derivedIsEmpty : Bool) : Bool :=
  if r ≤ .cpp23 then true else derivedIsEmpty

/-- [diff.cpp23.depr] (first `\nodiffref`): the type alias
`allocator<T>::is_always_equal` is removed; the example's
`static_assert(!allocator_traits<MyAlloc<int>>::is_always_equal)` fails in
C++ 2023 and holds now. -/
def staticAssertStatus (holds : Bool) : Status := if holds then .defined else .illFormed

#guard staticAssertStatus (!allocatorTraitsIsAlwaysEqual .cpp23 false) == .illFormed
#guard staticAssertStatus (!allocatorTraitsIsAlwaysEqual .current false) == .defined
#guard allocatorTraitsIsAlwaysEqual .current true == true

/-- Names removed from the library by [diff.cpp23.depr], with their
revisions. -/
def removedCpp23Names : List (String × List String) :=
  [ ("shared_ptr atomic access API", ["atomic_load", "atomic_store", "atomic_exchange",
      "atomic_compare_exchange_weak", "atomic_compare_exchange_strong"]),
    ("basic_string", ["reserve()"]),
    ("codecvt", ["codecvt_mode", "codecvt_utf16", "codecvt_utf8", "codecvt_utf8_utf16",
      "consume_header", "generate_header", "little_endian"]),
    ("strstream", ["istrstream", "ostrstream", "strstream", "strstreambuf"]),
    ("locale", ["wstring_convert", "wbuffer_convert"]) ]

/-- Whether a library name is provided by revision `r`: every name removed by
this revision's [diff.cpp23.depr] entries was present in C++ 2023 and is
absent now. -/
def libraryNameStatus (r : Revision) (name : String) : Status :=
  if (removedCpp23Names.flatMap (·.2)).contains name then
    if r ≤ .cpp23 then .defined else .absent
  else .defined

#guard libraryNameStatus .cpp23 "reserve()" == .defined
#guard libraryNameStatus .current "reserve()" == .absent
#guard libraryNameStatus .current "shrink_to_fit" == .defined
#guard libraryNameStatus .current "wstring_convert" == .absent
#guard libraryNameStatus .cpp23 "atomic_load" == .defined

theorem removedCpp23Names_count : (removedCpp23Names.flatMap (·.2)).length = 19 := by decide

/-! ## Entries of [diff.cpp23] -/

/-- The entries listed under [diff.cpp23], in draft order. -/
def cpp23Entries : List DiffEntry :=
  [ ⟨.cpp23, ["lex.operators"], .newFeature, .mayBeIllFormed, true⟩,
    ⟨.cpp23, ["lex.key"], .newFeature, .illFormed, false⟩,
    ⟨.cpp23, ["expr.arith.conv"], .restriction, .illFormed, true⟩,
    ⟨.cpp23, ["expr.rel", "expr.eq"], .restriction, .illFormed, true⟩,
    ⟨.cpp23, ["expr.delete"], .restriction, .illFormed, true⟩,
    ⟨.cpp23, ["dcl.init.list"], .redefinition, .nowUnspecified, true⟩,
    ⟨.cpp23, ["dcl.array"], .redefinition, .illFormed, true⟩,
    ⟨.cpp23, ["dcl.attr.grammar"], .newFeature, .illFormed, true⟩,
    ⟨.cpp23, ["temp.constr"], .redefinition, .mayBeIllFormed, true⟩,
    ⟨.cpp23, ["temp.deduct.call"], .relaxation, .mayBeIllFormed, true⟩,
    ⟨.cpp23, ["cpp.replace.general"], .restriction, .illFormed, false⟩,
    cpp23HeadersEntry,
    ⟨.cpp23, ["c.malloc"], .redefinition, .nowErroneous, false⟩,
    ⟨.cpp23, ["string.conversions"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp23, ["istream.unformatted"], .redefinition, .mayChangeMeaning, true⟩,
    ⟨.cpp23, [], .removal, .removed, true⟩,
    ⟨.cpp23, [], .removal, .removed, false⟩,
    ⟨.cpp23, [], .removal, .removed, false⟩,
    ⟨.cpp23, [], .removal, .removed, false⟩,
    ⟨.cpp23, [], .removal, .removed, false⟩,
    ⟨.cpp23, [], .removal, .removed, false⟩ ]

theorem cpp23Entries_count : cpp23Entries.length = 21 := by decide

theorem cpp23Entries_since : ∀ e ∈ cpp23Entries, e.since = .cpp23 := by decide

theorem cpp23Entries_nodiffref : ∀ e ∈ cpp23Entries, e.affected = [] ↔ e ∈ cpp23Entries.drop 15 := by
  decide

end CppStd.Compatibility.Part01
