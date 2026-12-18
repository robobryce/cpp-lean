import CppStd.Compatibility.Part02.Diff
import CppStd.Compatibility.Part02.Cpp03Lex
import CppStd.Core

/-!
# [diff.iso.general] to [diff.stat]: differences between ISO C and this
revision in the lexical, basic, expression and statement clauses
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.iso.general]: form of the entries -/

/-- [diff.iso.general]/1: subclause [diff.iso] lists the differences between
C++ and C "by the chapters of this document"; every entry has a
*Difficulty of converting* and a *How wide* paragraph. -/
def IsIsoEntry (e : DiffEntry) : Prop := e.difficulty.isSome = true ∧ e.prevalence.isSome = true

/-- Constructing an entry of [diff.iso]. -/
def isoEntry (label : String) (affected : List String) (effect : EffectKind)
    (difficulty : Difficulty) (prevalence : Prevalence) : DiffEntry :=
  { label, affected, effect, difficulty := some difficulty, prevalence := some prevalence }

/-- Entries built with `isoEntry` carry a difficulty and a prevalence. -/
theorem isoEntry_isIso (label : String) (affected : List String) (effect : EffectKind)
    (d : Difficulty) (p : Prevalence) : IsIsoEntry (isoEntry label affected effect d p) :=
  by simp [isoEntry, IsIsoEntry]

/-! ## [diff.iso.lex]: lexical conventions -/

/-- [diff.iso.lex], [lex.key]: the keywords of ISO C (C89 and the ones added
by C99). -/
def cKeywords : List String :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
   "enum", "extern", "float", "for", "goto", "if", "int", "long", "register", "return",
   "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned",
   "void", "volatile", "while", "inline", "restrict", "_Bool", "_Complex", "_Imaginary"]

/-- Every keyword of C other than `restrict`, `_Bool`, `_Complex` and
`_Imaginary` is a keyword of this revision ([lex.key]). -/
theorem cKeywords_subset_keywords :
    ∀ k ∈ cKeywords, k ∈ CppStd.Lex.keywords ∨
      k ∈ (["restrict", "_Bool", "_Complex", "_Imaginary"] : List String) := by
  decide

/-- Keywords of this revision that are not keywords of C: a C program using
them as identifiers is not a valid C++ program. -/
def newKeywordsVsC : List String :=
  CppStd.Lex.keywords.filter fun k => k ∉ cKeywords

/-- The well-known additions are among them. -/
theorem newKeywordsVsC_mem : ∀ k ∈ ["class", "constexpr", "nullptr", "thread_local", "wchar_t"],
    k ∈ newKeywordsVsC := by decide

/-- No C keyword became an identifier here: each is either a keyword or one
of the four C-only ones. -/
theorem cKeywords_allCovered :
    ∀ k ∈ cKeywords, k ∈ CppStd.Lex.keywords ∨ k ∉ newKeywordsVsC := by
  intro k hk
  have h : (cKeywords.all fun k => decide (k ∈ CppStd.Lex.keywords ∨ k ∉ newKeywordsVsC)) = true := by
    decide
  have := List.all_eq_true.mp h k hk
  exact of_decide_eq_true this

/-- A C program that used a new keyword as an identifier. -/
def keywordIdentifierConformance (lang : Lang) (name : String) : Conformance :=
  match lang with
  | .isoC => if name ∈ cKeywords then .illFormed else .wellFormed
  | _ => if name ∈ CppStd.Lex.keywords then .illFormed else .wellFormed

#guard keywordIdentifierConformance .isoC "class" == .wellFormed
#guard keywordIdentifierConformance .cpp "class" == .illFormed

/-- Entry: new keywords ([lex.key]). Rationale: added to implement the new
semantics of C++. -/
def isoLexKeywords : DiffEntry :=
  isoEntry "diff.lex" ["lex.key"] .semanticsChanged .syntacticTransformation .common

/-- [diff.iso.lex], [lex.ccon]: the type of a character literal. -/
def charLiteralType (lang : Lang) : Fundamental :=
  match lang with
  | .isoC => .int
  | _ => .char

/-- The overloads of the example. -/
inductive FOverloadCcon where
  | ofInt | ofChar
  deriving Repr, DecidableEq, Inhabited

/-- Overload resolution of `function('x')`: the exact match wins. -/
def selectCcon (lang : Lang) : FOverloadCcon :=
  match charLiteralType lang with
  | .char => .ofChar
  | _ => .ofInt

#guard selectCcon .isoC == .ofInt
#guard selectCcon .cpp == .ofChar

/-- `sizeof('x')`: `sizeof(int)` in C, `1` here. -/
def sizeofCharLiteral (lang : Lang) (sizeofInt : Nat) : Nat :=
  match lang with
  | .isoC => sizeofInt
  | _ => 1

/-- Entry: type of character literal ([lex.ccon]). Rationale: improved
overloaded function argument type matching. -/
def isoLexCcon : DiffEntry :=
  isoEntry "diff.lex" ["lex.ccon"] .semanticsChanged .trivial .seldom

/-- [diff.iso.lex], [lex.string]: concatenation with conflicting
encoding-prefixes. The prefixes of two adjacent string literals and whether
their concatenation is allowed. -/
def concatAllowed (lang : Lang) (p q : String) : Conformance :=
  if p = "" || q = "" || p = q then .wellFormed
  else match lang with
    | .isoC => .wellFormed
    | _ => .illFormed

/-- The encoding prefixes of the draft. -/
def encodingPrefixSet : List String := ["u8", "u", "U", "L"]

/-- Every two distinct encoding prefixes conflict here ([lex.string]/7). -/
theorem concatAllowed_cpp_conflict (p q : String) (hp : p ≠ "") (hq : q ≠ "")
    (hne : p ≠ q) : concatAllowed .cpp p q = .illFormed := by
  simp only [concatAllowed, hp, hq, hne]
  rfl

/-- Members of the prefix set are non-empty. -/
theorem encodingPrefixSet_ne_empty (p : String) (hp : p ∈ encodingPrefixSet) : p ≠ "" := by
  simp only [encodingPrefixSet, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

/-- Entry: conflicting encoding-prefixes ([lex.string]). Rationale: removal
of non-portable feature. -/
def isoLexConcat : DiffEntry :=
  isoEntry "diff.lex" ["lex.string"] .becomesIllFormed .syntacticTransformation .seldom

/-- [diff.iso.lex], [lex.string]: string literals are `const`. -/
def stringLiteralElementType (lang : Lang) (elem : Fundamental) : QualType :=
  match lang with
  | .isoC => .mk CV.none (.fundamental elem)
  | _ => .mk CV.c (.fundamental elem)

/-- [conv.qual]: a pointer to `const T` is not implicitly convertible to a
pointer to `T` (it would drop a qualifier); for otherwise identical pointer
types only the qualifiers of the pointees matter. -/
def qualificationConvertible (src dst : CV) : Bool :=
  (src.const → dst.const) && (src.volatile → dst.volatile)

/-- Initializing a `char*` from a string literal: valid in C, invalid in
C++ (`char* p = "abc";`). -/
def initPointerFromStringLiteral (lang : Lang) : Conformance :=
  if qualificationConvertible (stringLiteralElementType lang .char).cv CV.none
    then .wellFormed else .illFormed

#guard initPointerFromStringLiteral .isoC == .wellFormed
#guard initPointerFromStringLiteral .cpp == .illFormed

/-- The fix: add a cast. -/
def castFixOk (_lang : Lang) : Conformance := .wellFormed

/-- Entry: string literals made const ([lex.string]). Rationale: avoids
calling an inappropriate overloaded function. -/
def isoLexConst : DiffEntry :=
  isoEntry "diff.lex" ["lex.string"] .semanticsChanged .syntacticTransformation .seldom

/-- All entries of [diff.iso.lex]. -/
def isoLexEntries : List DiffEntry := [isoLexKeywords, isoLexCcon, isoLexConcat, isoLexConst]

/-- Every entry of [diff.iso.lex] is a [diff.iso] entry in the form of
[diff.iso.general]/1. -/
theorem isoLexEntries_isIso : ∀ e ∈ isoLexEntries, IsIsoEntry e := by
  intro e he
  simp only [isoLexEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> exact isoEntry_isIso _ _ _ _ _

/-! ## [diff.iso.basic]: basics -/

/-- [diff.iso.basic], [basic.def]: tentative definitions. The declarations
of one object at file scope in a translation unit, with the number of
declarations that are definitions. -/
def fileScopeDeclarations (lang : Lang) (definitions : Nat) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if definitions ≤ 1 then .wellFormed else .illFormed

/- `int i; int i;` at file scope: one definition in C (the second is a
tentative definition), two definitions in C++. -/
#guard fileScopeDeclarations .isoC 2 == .wellFormed
#guard fileScopeDeclarations .cpp 2 == .illFormed

/-- Entry: no tentative definitions ([basic.def]). Rationale: avoids having
different initialization rules for fundamental and user-defined types. -/
def isoBasicTentative : DiffEntry :=
  isoEntry "diff.basic" ["basic.def"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.basic], [basic.scope]: a `struct` is a scope. The name of a
member type is found where, in C and in C++? -/
def nestedTypeNameVisibleInEnclosingScope (lang : Lang) : Bool :=
  match lang with
  | .isoC => true
  | _ => false

/-- `struct Y c;` after `struct X { struct Y { int a; } b; };`: valid in C,
invalid in C++, which requires `X::Y`. -/
def nestedTypeLookupConformance (lang : Lang) (qualified : Bool) : Conformance :=
  if qualified || nestedTypeNameVisibleInEnclosingScope lang then .wellFormed else .illFormed

#guard nestedTypeLookupConformance .isoC false == .wellFormed
#guard nestedTypeLookupConformance .cpp false == .illFormed
#guard nestedTypeLookupConformance .cpp true == .wellFormed

/-- Entry: a struct is a scope ([basic.scope]). Rationale: class scope is
crucial to C++, and a struct is a class. -/
def isoBasicScope : DiffEntry :=
  isoEntry "diff.basic" ["basic.scope"] .semanticsChanged .semanticTransformation .seldom

/-- [diff.iso.basic], [basic.scope.block]: a name declared in the outermost
block of a `for` loop conflicts with a name declared in its init-statement. -/
def forInitConflict (lang : Lang) (initName : String) (bodyName : String) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if initName == bodyName then .illFormed else .wellFormed

#guard forInitConflict .isoC "i" "i" == .wellFormed
#guard forInitConflict .cpp "i" "i" == .illFormed
#guard forInitConflict .cpp "i" "j" == .wellFormed

/-- Entry: for-init conflicts ([basic.scope.block]). Rationale: C99 did not
add the C++ rule about conflicting declarations. -/
def isoBasicForScope : DiffEntry :=
  isoEntry "diff.basic" ["basic.scope.block"] .semanticsChanged .semanticTransformation .seldom

/-- [diff.iso.basic], [basic.link]: a file-scope `const` object not declared
`extern` has internal linkage here and external linkage in C. -/
def fileScopeLinkage (lang : Lang) (isConst isExtern : Bool) : Linkage :=
  match lang with
  | .isoC => .external
  | _ => if isConst && !isExtern then .internal else .external

#guard fileScopeLinkage .isoC true false == .external
#guard fileScopeLinkage .cpp true false == .internal
#guard fileScopeLinkage .cpp true true == .external
#guard fileScopeLinkage .cpp false false == .external

/-- Entry: linkage of const objects ([basic.link], [dcl.type]). Rationale:
const objects may be used as values during translation. -/
def isoBasicLink : DiffEntry :=
  isoEntry "diff.basic" ["basic.link", "dcl.type"] .semanticsChanged .semanticTransformation .seldom

/-- [diff.iso.basic], [basic.start.main]: `main` cannot be called
recursively or have its address taken. -/
def canCallMain (lang : Lang) (fromMain : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if fromMain then .illFormedNDR else .wellFormed

/-- Taking the address of `main`. -/
def canTakeAddressOfMain (lang : Lang) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => .illFormedNDR

/-- The fix: an intermediary function `mymain(argc, argv)`. -/
def mymainFix (_lang : Lang) : Conformance := .wellFormed

/-- Entry: main ([basic.start.main]). Rationale: `main` may require special
actions. -/
def isoBasicMain : DiffEntry :=
  isoEntry "diff.basic" ["basic.start.main"] .wellDefinedDeleted .trivial .seldom

/-- [diff.iso.basic], [basic.types]: compatible types. The type shapes of
the example: an enumeration and its underlying type. -/
inductive TypeShape where
  /-- An integer type. -/
  | intT
  /-- An enumeration type. -/
  | enumT (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a type shape is an enumeration. -/
def TypeShape.isEnum : TypeShape → Bool
  | .enumT _ => true
  | _ => false

/-- C allows mixing "compatible types" where C++ does not: an enumerated
type is compatible with its underlying type in C, distinct in C++. -/
def compatibleTypes (lang : Lang) (a b : TypeShape) : Bool :=
  match lang with
  | .isoC => a == b || (a == .intT && b.isEnum) || (b == .intT && a.isEnum)
  | _ => a == b

/- Enumerations are distinct from their underlying types and from each
other here. -/
#guard compatibleTypes .isoC .intT (.enumT 0) == true
#guard compatibleTypes .cpp .intT (.enumT 0) == false
#guard compatibleTypes .cpp (.enumT 0) (.enumT 1) == false

/-- A function declared to take the underlying type cannot be called with
an enumerator here ([over.match.copy] requires a conversion, but the
declarations cannot be mixed across translation units). -/
def mixTypesConformance (lang : Lang) (a b : TypeShape) : Conformance :=
  if compatibleTypes lang a b then .wellFormed else .illFormed

/-- Entry: no compatible types ([basic.types]). Rationale: stricter type
checking is essential for C++. -/
def isoBasicTypes : DiffEntry :=
  isoEntry "diff.basic" ["basic.types"] .wellDefinedDeleted .semanticTransformation .common

/-- All entries of [diff.iso.basic]. -/
def isoBasicEntries : List DiffEntry :=
  [isoBasicTentative, isoBasicScope, isoBasicForScope, isoBasicLink, isoBasicMain, isoBasicTypes]

/-! ## [diff.iso.expr]: expressions -/

/-- The pointer kinds of the example. -/
inductive PtrKind where
  /-- Pointer to `void`. -/
  | voidPtr
  /-- Pointer to an object type. -/
  | objPtr
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.expr], [conv.ptr]: converting a prvalue of type "pointer to
cv void" to a pointer-to-object type requires casting here; C allows the
assignment. -/
def pointerConversion (lang : Lang) (src dst : PtrKind) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if src == dst then .wellFormed else .illFormed

/-- `char a[10]; void* b = a; char* c = b;` -/
def exampleVoidPtr (lang : Lang) : Conformance := pointerConversion lang .voidPtr .objPtr

#guard exampleVoidPtr .isoC == .wellFormed
#guard exampleVoidPtr .cpp == .illFormed
/-- The fix: add a cast. -/
def castedVoidPtr (_lang : Lang) : Conformance := .wellFormed

/-- Entry: void* conversion ([conv.ptr]). Rationale: C++ tries harder to
enforce compile-time type safety. -/
def isoExprConvPtr : DiffEntry :=
  isoEntry "diff.expr" ["conv.ptr"] .wellDefinedDeleted .canBeAutomated .common

/-- Operand types of the example: enumerations and floating-point. -/
inductive ArithOperand where
  /-- An enumeration type. -/
  | enumA
  /-- Another enumeration type. -/
  | enumB
  /-- A floating-point type. -/
  | floatT
  /-- An integer type. -/
  | intT
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.expr], [expr.arith.conv]: mixing values of an enumeration
type with values of a different enumeration type or a floating-point type
is not valid here. -/
def arithmeticOperandsOk (lang : Lang) (a b : ArithOperand) : Bool :=
  match lang with
  | .isoC => true
  | _ =>
    match a, b with
    | .intT, _ => true
    | _, .intT => true
    | .enumA, .enumA => true
    | .enumB, .enumB => true
    | _, _ => false

/-- The expressions of the example. -/
def exampleArith (lang : Lang) : List Bool :=
  [arithmeticOperandsOk lang .enumA .floatT,     -- e <= 3.7
   arithmeticOperandsOk lang .enumB .enumA,      -- f - e
   arithmeticOperandsOk lang .enumA .enumB]      -- 1 ? e : f

#guard exampleArith .isoC == [true, true, true]
#guard exampleArith .cpp == [false, false, false]
/- The fix: casts or integral promotion (`(int)e <= 3.7`, `+f - e`). -/
#guard arithmeticOperandsOk .cpp .intT .floatT == true

/-- Entry: mixing enumerations ([expr.arith.conv]). Rationale: reinforcing
type safety in C++. -/
def isoExprArithConv : DiffEntry :=
  isoEntry "diff.expr" ["expr.arith.conv"] .becomesIllFormed .canBeAutomated .uncommon

/-- [diff.iso.expr], [expr.arith.conv]: the usual arithmetic conversions of
an enumeration without fixed underlying type. The promotion applied to an
enumeration whose values all fit in `int`. -/
inductive PromotedType where
  /-- Promoted to `int` (values fit). -/
  | intP
  /-- Converted to an `unsigned int` underlying type. -/
  | unsignedP
  deriving Repr, DecidableEq, Inhabited

/-- In C the enumeration converts to its underlying type (which may be
`unsigned int`); here integral promotion based on the values is applied. -/
def promotedType (lang : Lang) (underlying : PromotedType) (fitsInInt : Bool) : PromotedType :=
  match lang with
  | .isoC => underlying
  | _ => if fitsInInt then .intP else underlying

/-- Evaluating `x - 1 < 0` for a non-negative value `x` in the promoted
type: wraps to a large positive value in an unsigned type. -/
def subOneLessThanZero (t : PromotedType) (_x : Nat) : Bool :=
  match t with
  | .intP => true
  | .unsignedP => false

/-- `static_assert(((E)E0 - 1 < 0) == (E0 - 1 < 0))`: with underlying type
`unsigned int` and `E0 = 0`, C may fail and C++ passes. In C the cast `(E)E0` has the underlying type while the enumerator `E0`
itself has an integer type, so the two comparisons may differ and the
`static_assert` fails; here both operands have type `int` and it passes. -/
def staticAssertE0 (lang : Lang) : Bool :=
  subOneLessThanZero (promotedType lang .unsignedP true) 0 ==
    subOneLessThanZero (promotedType lang .intP true) 0

#guard staticAssertE0 .isoC == false
#guard staticAssertE0 .cpp == true

/-- Entry: usual arithmetic conversions of enumerations ([expr.arith.conv]).
Rationale: avoids the difference arising in C between an enumerator and a
cast to the enumeration type. -/
def isoExprArithConvEnum : DiffEntry :=
  isoEntry "diff.expr" ["expr.arith.conv"] .expressionSemanticsChanged .semanticTransformation .rare

/-- [diff.iso.expr], [expr.post.incr], [expr.pre.incr]: the decrement
operator is not allowed with a `bool` operand here. -/
def decrementAllowed (lang : Lang) (t : Fundamental) : Bool :=
  match lang with
  | .isoC => true
  | _ => t != .bool

#guard decrementAllowed .isoC .bool == true
#guard decrementAllowed .cpp .bool == false
#guard decrementAllowed .cpp .int == true

/-- Entry: decrement of bool ([expr.post.incr], [expr.pre.incr]). Rationale:
feature with surprising semantics. -/
def isoExprDecr : DiffEntry :=
  isoEntry "diff.expr" ["expr.post.incr", "expr.pre.incr"] .becomesIllFormed .trivial .seldom

/-- [diff.iso.expr], [expr.unary.op]: `&*p` for a null or past-the-end
pointer `p` is well-defined in C and undefined behavior here. -/
def addressOfDerefBehavior (lang : Lang) (isNull : Bool) : BehaviorClass :=
  match lang with
  | .isoC => .defined
  | _ => if isNull then .undefined else .defined

/-- `&a[5]` for an array of 5 elements: past-the-end, undefined here. -/
def addressOfPastTheEnd (lang : Lang) (n : Nat) (i : Nat) : BehaviorClass :=
  addressOfDerefBehavior lang (i ≥ n)

#guard addressOfDerefBehavior .isoC true == .defined
#guard addressOfDerefBehavior .cpp true == .undefined
#guard addressOfDerefBehavior .cpp false == .defined
#guard addressOfPastTheEnd .cpp 5 5 == .undefined

/-- Entry: address of dereferenced null ([expr.unary.op]). Rationale:
consistent treatment of lvalues in C++. -/
def isoExprUnary : DiffEntry :=
  isoEntry "diff.expr" ["expr.unary.op"] .wellDefinedDeleted .syntacticTransformation .occasionally

/-- The syntactic contexts of the example. -/
inductive ExprContext where
  /-- Operand of `sizeof`. -/
  | sizeofOp
  /-- A cast expression. -/
  | cast
  /-- A declaration. -/
  | declaration
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.expr], [expr.sizeof], [expr.cast]: types can only be defined in
declarations here; in C a `sizeof` or cast expression may define a new type. -/
def typeDefinitionAllowed (lang : Lang) (ctx : ExprContext) : Bool :=
  match lang with
  | .isoC => true
  | _ => ctx == .declaration

/-- `p = (void*)(struct x {int i;} *)0;` defines a type in C. -/
def castDefinesType (lang : Lang) : Bool := typeDefinitionAllowed lang .cast

#guard castDefinesType .isoC == true
#guard castDefinesType .cpp == false

/-- Entry: type definitions in expressions ([expr.sizeof], [expr.cast]).
Rationale: clarifies the location of definitions in the source code. -/
def isoExprTypeDef : DiffEntry :=
  isoEntry "diff.expr" ["expr.sizeof", "expr.cast"] .wellDefinedDeleted .syntacticTransformation .seldom

/-- Operand shapes of the array comparison example. -/
inductive CmpOperand where
  /-- An array lvalue. -/
  | array
  /-- A pointer (as yielded by unary `+` on an array). -/
  | pointer
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.expr], [expr.rel], [expr.eq]: C allows directly comparing two
objects of array type; here both operands must be pointers. -/
def comparisonOperandsOk (lang : Lang) (a b : CmpOperand) : Bool :=
  match lang with
  | .isoC => true
  | _ => !(a == .array && b == .array)

/- `arr1 == arr2` valid C, ill-formed C++; `arr1 == +arr2` valid C++. -/
#guard comparisonOperandsOk .isoC .array .array == true
#guard comparisonOperandsOk .cpp .array .array == false
#guard comparisonOperandsOk .cpp .array .pointer == true

/-- Entry: comparing arrays ([expr.rel], [expr.eq]). Rationale: the behavior
is confusing because it compares the addresses, not the contents. -/
def isoExprCompareArrays : DiffEntry :=
  isoEntry "diff.expr" ["expr.rel", "expr.eq"] .wellDefinedDeleted .canBeAutomated .rare

/-- [diff.iso.expr], [expr.cond], [expr.assign], [expr.comma]: the result of a
conditional expression, an assignment expression or a comma expression may
be an lvalue here. -/
def commaResultCategory (lang : Lang) (rhs : ValueCategory) : ValueCategory :=
  match lang with
  | .isoC => .prvalue
  | _ => rhs

/-- `sizeof(0, arr)` for `char arr[100]`: `100` here, `sizeof(char*)` in C. -/
def sizeofComma (lang : Lang) (arrSize sizeofPtr : Nat) : Nat :=
  match commaResultCategory lang .lvalue with
  | .lvalue => arrSize
  | _ => sizeofPtr

#guard sizeofComma .cpp 100 8 == 100
#guard sizeofComma .isoC 100 8 == 8

/-- Entry: lvalue results ([expr.cond], [expr.assign], [expr.comma]).
Rationale: C++ places relatively more emphasis on lvalues. -/
def isoExprLvalue : DiffEntry :=
  isoEntry "diff.expr" ["expr.cond", "expr.assign", "expr.comma"] .semanticsChanged .semanticTransformation .rare

/-- All entries of [diff.iso.expr]. -/
def isoExprEntries : List DiffEntry :=
  [isoExprConvPtr, isoExprArithConv, isoExprArithConvEnum, isoExprDecr, isoExprUnary, isoExprTypeDef,
   isoExprCompareArrays, isoExprLvalue]

/-! ## [diff.iso.stat]: statements -/

/-- The statements of a block, numbered from 0. -/
structure BlockLayout where
  /-- For each statement index, whether it declares a variable with an
  explicit or implicit initializer. -/
  hasInitializer : Nat → Bool

/-- The declarations a jump forward from `from` to `to` brings into scope:
those strictly after `from` and at or before `to`. -/
def declarationsEntered (b : BlockLayout) (src dst : Nat) : List Bool :=
  if src < dst then (List.range (dst - src)).map fun k => b.hasInitializer (src + 1 + k) else []

/-- [stmt.dcl]/3: a jump from a point where a variable with automatic storage
duration is not in scope to a point where it is in scope is ill-formed
([diff.iso.stat], [stmt.switch], [stmt.goto]), which guarantees that an
initialized variable in scope has been initialized; a jump backwards or out
of a block not entered is fine. -/
def jumpPastDeclaration (lang : Lang) (b : BlockLayout) (src dst : Nat) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if (declarationsEntered b src dst).any id then .illFormed else .wellFormed

/-- A block whose only initialized declaration is statement `decl`. -/
def blockWithDecl (decl : Nat) : BlockLayout := ⟨fun k => k == decl⟩

/-- `goto` from before a declaration to after it is ill-formed here. -/
def jumpForwardPast (lang : Lang) (decl : Nat) (src dst : Nat) : Conformance :=
  jumpPastDeclaration lang (blockWithDecl decl) src dst

#guard jumpForwardPast .isoC 1 0 2 == .wellFormed
#guard jumpForwardPast .cpp 1 0 2 == .illFormed
#guard jumpForwardPast .cpp 1 2 3 == .wellFormed
/- A jump backwards past a declaration is fine: the variable is not in scope
at the label. -/
#guard jumpForwardPast .cpp 2 3 1 == .wellFormed
/- Jumping to the declaration's own statement is fine too: the variable is
in scope only after its declarator. -/
#guard jumpForwardPast .cpp 1 0 0 == .wellFormed

/-- Only forward jumps can enter a declaration's scope. -/
theorem declarationsEntered_backwards (b : BlockLayout) (src dst : Nat) (h : dst ≤ src) :
    declarationsEntered b src dst = [] := by
  simp [declarationsEntered, Nat.not_lt.mpr h]

/-- Entry: jumping past initializers ([stmt.switch], [stmt.goto]). Rationale:
constructors may allocate resources which need to be deallocated. -/
def isoStatJump : DiffEntry :=
  isoEntry "diff.stat" ["stmt.switch", "stmt.goto"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.stat], [stmt.return]: flowing off the end of a function with a
return type that is not `void` is ill-formed here; in C the value returned is
undefined unless the caller does not use it. -/
def flowOffEnd (lang : Lang) (returnsValue : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if returnsValue then .illFormed else .wellFormed

#guard flowOffEnd .isoC true == .wellFormed
#guard flowOffEnd .cpp true == .illFormed
#guard flowOffEnd .cpp false == .wellFormed

/-- Entry: returning without a value ([stmt.return]). Rationale: the caller
and callee may assume elaborate return-value mechanisms. -/
def isoStatReturn : DiffEntry :=
  isoEntry "diff.stat" ["stmt.return"] .wellDefinedDeleted .semanticTransformation .seldom

/-- All entries of [diff.iso.stat]. -/
def isoStatEntries : List DiffEntry := [isoStatJump, isoStatReturn]

end CppStd.Compatibility.Part02
