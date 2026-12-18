import CppStd.Compatibility.Part02.Diff
import CppStd.Compatibility.Part02.Iso
import CppStd.Compatibility.Part02.Cpp03Dcl
import CppStd.Core

/-!
# [diff.iso.dcl], [diff.iso.class] and [diff.iso.cpp]: differences between
ISO C and this revision in the declaration, class and preprocessing clauses
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.iso.dcl]: declarations -/

/-- [diff.iso.dcl], [dcl.pre]: no declaration of a variable can have cv
`void` type here; in C this is allowed unless the declaration is a
definition. -/
def voidVariableDeclaration (lang : Lang) (isDefinition : Bool) : Conformance :=
  match lang with
  | .isoC => if isDefinition then .illFormed else .wellFormed
  | _ => .illFormed

/- `extern void x;` -/
#guard voidVariableDeclaration .isoC false == .wellFormed
#guard voidVariableDeclaration .cpp false == .illFormed
#guard voidVariableDeclaration .isoC true == .illFormed

/-- Entry: void declarations ([dcl.pre]). Rationale: stricter type checking
in C++. -/
def isoDclVoid : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.pre"] .wellDefinedDeleted .syntacticTransformation .seldom

/-- [diff.iso.dcl], [dcl.stc]: `static` or `extern` can only be applied to
names of objects or functions here; C ignores them on type declarations. -/
def storageSpecOnTypeDeclaration (lang : Lang) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => .illFormed

/- `static struct S { int i; };` -/
#guard storageSpecOnTypeDeclaration .isoC == .wellFormed
#guard storageSpecOnTypeDeclaration .cpp == .illFormed

/-- Entry: storage class specifiers on type declarations ([dcl.stc]).
Rationale: storage class specifiers have no meaning when associated with a
type. -/
def isoDclStorageType : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.stc"] .wellDefinedDeleted .syntacticTransformation .seldom

/-- The storage class specifiers of C ([dcl.stc] of C89/C99). -/
def cStorageClassSpecifiers : List String := ["typedef", "extern", "static", "auto", "register"]

/-- The storage class specifiers of each language. -/
def storageClassSpecifiersOf (lang : Lang) : List String :=
  match lang with
  | .isoC => cStorageClassSpecifiers
  | _ => storageClassSpecifiers lang

/-- [diff.iso.dcl], [dcl.stc]: `register` is not a storage class specifier
here (it is deprecated and otherwise has no effect). -/
def registerIsStorageClass (lang : Lang) : Bool :=
  "register" ∈ storageClassSpecifiersOf lang

#guard registerIsStorageClass .isoC == true
#guard registerIsStorageClass .cpp03 == true
#guard registerIsStorageClass .cpp == false

/-- Entry: `register` ([dcl.stc]). Rationale: the storage class specifier had
no effect in C++. -/
def isoDclRegister : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.stc"] .wellDefinedDeleted .syntacticTransformation .common

/-- [diff.iso.dcl], [dcl.typedef]: a typedef-name must be different from any
class type name declared in the same scope, unless it is a synonym of the
class with the same name. -/
def typedefAndTagSameScope (lang : Lang) (isSynonymOfTheClass : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if isSynonymOfTheClass then .wellFormed else .illFormed

/- `typedef struct name1 { ... } name1;` is valid in both; `struct name
{ ... }; typedef int name;` is valid in C only. -/
#guard typedefAndTagSameScope .cpp true == .wellFormed
#guard typedefAndTagSameScope .cpp false == .illFormed
#guard typedefAndTagSameScope .isoC false == .wellFormed

/-- Entry: typedef-name and class name ([dcl.typedef]). Rationale: a type
name need not be prefixed with `class`, `struct` or `union`. -/
def isoDclTypedef : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.typedef"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.dcl], [dcl.type]: const objects must be initialized here, can
be left uninitialized in C. -/
def constObjectDeclaration (lang : Lang) (initialized : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if initialized then .wellFormed else .illFormed

#guard constObjectDeclaration .isoC false == .wellFormed
#guard constObjectDeclaration .cpp false == .illFormed

/-- Entry: const objects must be initialized ([dcl.type]). Rationale: a const
object cannot be assigned to, so it must be initialized to hold a useful
value. -/
def isoDclConstInit : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.type"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.dcl], [dcl.spec.auto]: the keyword `auto` cannot be used as a
storage class specifier here. -/
def autoStorageClassAllowed (lang : Lang) : Bool := "auto" ∈ storageClassSpecifiersOf lang

/-- `auto int x;` -/
def autoIntDeclaration (lang : Lang) : Conformance :=
  if autoStorageClassAllowed lang then .wellFormed else .illFormed

#guard autoIntDeclaration .isoC == .wellFormed
#guard autoIntDeclaration .cpp == .illFormed

/-- Entry: `auto` as storage class specifier ([dcl.spec.auto]). Rationale:
`auto` deduces the type of a variable from its initializer. -/
def isoDclAuto : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.spec.auto"] .wellDefinedDeleted .syntacticTransformation .rare

/-- The parameter list of a function declaration as written. -/
inductive ParamList where
  /-- `()`: an empty parameter list. -/
  | empty
  /-- `(void)`. -/
  | void
  /-- A prototype with `n` parameters. -/
  | proto (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.dcl], [dcl.fct]: a function declared with an empty parameter
list takes no arguments here; in C the number and types of the arguments are
unknown. -/
def callViable (lang : Lang) (declared : ParamList) (argc : Nat) : Conformance :=
  match declared with
  | .empty => match lang with
    | .isoC => .wellFormed
    | _ => if argc == 0 then .wellFormed else .illFormed
  | .void => if argc == 0 then .wellFormed else .illFormed
  | .proto n => if n == argc then .wellFormed else .illFormed

#guard callViable .isoC .empty 2 == .wellFormed
#guard callViable .cpp .empty 2 == .illFormed
#guard callViable .cpp .empty 0 == .wellFormed

/-- Here `int f();` means `int f(void)`. -/
theorem empty_means_void (argc : Nat) :
    callViable .cpp .empty argc = callViable .cpp .void argc := by
  cases argc <;> simp [callViable]

/-- Entry: empty parameter list ([dcl.fct]). Rationale: avoid function calls
with the wrong number or type of arguments. -/
def isoDclEmptyParams : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.fct"] .semanticsChanged .syntacticTransformation .common

/-- The syntactic contexts in which C may define a type. -/
inductive TypeDefContext where
  /-- Operand of `sizeof` or a cast. -/
  | expression
  /-- A parameter type. -/
  | parameter
  /-- A return type. -/
  | returnType
  /-- A declaration. -/
  | declaration
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.dcl], [dcl.fct] (see also [expr.sizeof]): types may not be
defined in return or parameter types here. -/
def typeDefinitionAllowedIn (lang : Lang) (ctx : TypeDefContext) : Bool :=
  match lang with
  | .isoC => true
  | _ => ctx == .declaration

/- `void f(struct S { int a; } arg) {}` and `enum E { A, B, C } f() {}`. -/
#guard typeDefinitionAllowedIn .isoC .parameter == true
#guard typeDefinitionAllowedIn .cpp .parameter == false
#guard typeDefinitionAllowedIn .cpp .returnType == false

/-- Entry: type definitions in parameter and return types ([dcl.fct]).
Rationale: C++ relies on name equivalence when comparing types in different
translation units. -/
def isoDclTypeDefInParams : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.fct"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.dcl], [dcl.fct.def]: the syntax for a function definition
excludes the old-style (non-prototype) C function here. -/
def functionDefinitionAllowed (lang : Lang) (oldStyle : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if oldStyle then .illFormed else .wellFormed

/-- Entry: old-style function definitions ([dcl.fct.def]). Rationale:
prototypes are essential to type safety. -/
def isoDclOldStyle : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.fct.def"] .wellDefinedDeleted .syntacticTransformation .common

/-- An initializer-clause of a braced list. -/
inductive InitItem where
  /-- A non-designated initializer. -/
  | plain (value : Nat)
  /-- A designator for the member with index `i`, with its initializer. -/
  | designator (i : Nat) (value : Nat)
  /-- An array designator `[i]`. -/
  | arrayDesignator (i : Nat) (value : Nat)
  /-- A nested designator `.a.x = v`. -/
  | nestedDesignator (value : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.dcl], [dcl.init.aggr]: designated initialization is restricted
here: designators must be in declaration order, no array or nested
designators, no mixing with non-designated initializers. -/
def designatedInitOk (lang : Lang) (items : List InitItem) : Conformance :=
  let indices := items.filterMap fun
    | .designator i _ => some i
    | _ => none
  let hasDesignator := indices.length > 0
  let hasPlain := items.any (fun | .plain _ => true | _ => false)
  let bad := items.any (fun | .arrayDesignator _ _ | .nestedDesignator _ => true | _ => false)
  let ordered := indices.zip indices.tail |>.all fun (a, b) => a < b
  match lang with
  | .isoC => .wellFormed
  | _ => if bad || (hasDesignator && hasPlain) || !ordered then .illFormed else .wellFormed

/- `struct A a = {.y = 1, .x = 2};` is out of order; `.a.x = 0` nested;
`{.x = 1, 2}` mixed. -/
#guard designatedInitOk .isoC [.designator 1 1, .designator 0 2] == .wellFormed
#guard designatedInitOk .cpp [.designator 1 1, .designator 0 2] == .illFormed
#guard designatedInitOk .cpp [.nestedDesignator 0] == .illFormed
#guard designatedInitOk .cpp [.designator 0 1, .plain 2] == .illFormed
#guard designatedInitOk .cpp [.designator 0 1, .designator 1 2] == .wellFormed
#guard designatedInitOk .cpp [.plain 1, .plain 2] == .wellFormed
/- `int arr[3] = {[1] = 5};` is valid C, invalid C++. -/
#guard designatedInitOk .isoC [.arrayDesignator 1 5] == .wellFormed
#guard designatedInitOk .cpp [.arrayDesignator 1 5] == .illFormed

/-- Entry: designated initializers ([dcl.init.aggr]). Rationale: members are
destroyed in reverse construction order and the elements of an initializer
list are evaluated in lexical order; array designators conflict with lambda
syntax. -/
def isoDclDesignated : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.init.aggr"] .incompatibleDeleted .syntacticTransformation .common

/-- [diff.iso.dcl], [dcl.init.string]: when initializing an array of
characters with a string, the number of characters including the terminating
null character must not exceed the number of elements. -/
def stringInitOk (lang : Lang) (arraySize : Nat) (chars : Nat) : Conformance :=
  match lang with
  | .isoC => if chars ≤ arraySize then .wellFormed else .illFormed
  | _ => if chars + 1 ≤ arraySize then .wellFormed else .illFormed

/- `char array[4] = "abcd";` valid C, invalid C++. -/
#guard stringInitOk .isoC 4 4 == .wellFormed
#guard stringInitOk .cpp 4 4 == .illFormed
#guard stringInitOk .cpp 5 4 == .wellFormed

/-- Every array accepted here is accepted by C. -/
theorem stringInitOk_cpp_implies_isoC (n c : Nat) (h : stringInitOk .cpp n c = .wellFormed) :
    stringInitOk .isoC n c = .wellFormed := by
  simp only [stringInitOk] at h ⊢
  split at h <;> simp_all
  omega

/-- Entry: string initialization of char arrays ([dcl.init.string]). Rationale:
non-terminated arrays manipulated by standard string functions are a
potential for major catastrophe. -/
def isoDclStringInit : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.init.string"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.dcl], [dcl.enum]: objects of enumeration type can only be
assigned values of the same enumeration type here; in C any integral type. -/
def enumAssignmentOk (lang : Lang) (target : TypeShape) (value : TypeShape) : Bool :=
  match lang with
  | .isoC => target.isEnum
  | _ => target == value && target.isEnum

/- `enum color c = 1;` valid C, invalid C++. -/
#guard enumAssignmentOk .isoC (.enumT 0) .intT == true
#guard enumAssignmentOk .cpp (.enumT 0) .intT == false
#guard enumAssignmentOk .cpp (.enumT 0) (.enumT 0) == true

/-- Entry: enumeration assignment ([dcl.enum]). Rationale: the type-safe
nature of C++. -/
def isoDclEnumAssign : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.enum"] .wellDefinedDeleted .syntacticTransformation .common

/-- [diff.iso.dcl], [dcl.enum]: the type of an enumerator is its enumeration
here; an integer type in C. -/
def enumeratorType (lang : Lang) (enum : TypeShape) : TypeShape :=
  match lang with
  | .isoC => .intT
  | _ => enum

/-- `auto x = A; int* p = &x;` is valid C (x has type int), invalid C++. -/
def addressOfEnumeratorVar (lang : Lang) : Conformance :=
  if enumeratorType lang (.enumT 0) == .intT then .wellFormed else .illFormed

#guard addressOfEnumeratorVar .isoC == .wellFormed
#guard addressOfEnumeratorVar .cpp == .illFormed

/-- Entry: type of an enumerator ([dcl.enum]). Rationale: an enumeration is a
distinct type. -/
def isoDclEnumType : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.enum"] .semanticsChanged .semanticTransformation .seldom

/-- The placement of an alignment-specifier in a declaration. -/
inductive AlignasPlacement where
  /-- Among the declaration-specifiers, before the type: `unsigned alignas(8) int x;`. -/
  | amongDeclSpecs
  /-- After the declarator: `unsigned int y alignas(8);`. -/
  | afterDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- [diff.iso.dcl], [dcl.align]: an alignment-specifier is an
attribute-specifier here and a declaration-specifier in C, so the placement
that is valid differs. -/
def alignasPlacementOk (lang : Lang) (p : AlignasPlacement) : Conformance :=
  match lang with
  | .isoC => if p == .amongDeclSpecs then .wellFormed else .illFormed
  | _ => if p == .afterDeclarator then .wellFormed else .illFormed

#guard alignasPlacementOk .isoC .amongDeclSpecs == .wellFormed
#guard alignasPlacementOk .cpp .amongDeclSpecs == .illFormed
#guard alignasPlacementOk .cpp .afterDeclarator == .wellFormed
#guard alignasPlacementOk .isoC .afterDeclarator == .illFormed

/-- Entry: alignment-specifier placement ([dcl.align]). Rationale: C++
requires unambiguous placement of the alignment-specifier. -/
def isoDclAlign : DiffEntry :=
  isoEntry "diff.dcl" ["dcl.align"] .wellDefinedDeleted .syntacticTransformation .seldom

/-- All entries of [diff.iso.dcl]. -/
def isoDclEntries : List DiffEntry :=
  [isoDclVoid, isoDclStorageType, isoDclRegister, isoDclTypedef, isoDclConstInit, isoDclAuto,
   isoDclEmptyParams, isoDclTypeDefInParams, isoDclOldStyle, isoDclDesignated, isoDclStringInit,
   isoDclEnumAssign, isoDclEnumType, isoDclAlign]

/-! ## [diff.iso.class]: classes -/

/-- [diff.iso.class], [class.name]: a class declaration introduces the class
name into the scope where it is declared and hides any object, function or
other declaration of that name in an enclosing scope; in C a struct tag never
hides an object or function in an outer scope. -/
def sizeofOperand (lang : Lang) (outerIsObject : Bool) : String :=
  match lang with
  | .isoC => if outerIsObject then "outer object" else "struct"
  | _ => "struct"

/- `int x[99]; void f() { struct x { int a; }; sizeof(x); }` -/
#guard sizeofOperand .isoC true == "outer object"
#guard sizeofOperand .cpp true == "struct"

/-- Entry: class name hiding ([class.name]). Rationale: the new name space
definition provides important notational conveniences. -/
def isoClassName : DiffEntry :=
  isoEntry "diff.class" ["class.name"] .semanticsChanged .semanticTransformation .seldom

/-- [diff.iso.class], [class.copy.ctor]: the implicitly-declared copy
constructor and copy assignment operator cannot make a copy of a volatile
lvalue here. -/
def copyFromVolatile (lang : Lang) (userDeclared : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if userDeclared then .wellFormed else .illFormed

/- `volatile struct X x1 = {0}; struct X x2 = x1;` is valid C, invalid C++
unless a user-declared constructor or assignment is provided. -/
#guard copyFromVolatile .isoC false == .wellFormed
#guard copyFromVolatile .cpp false == .illFormed
#guard copyFromVolatile .cpp true == .wellFormed

/-- Entry: copying volatile objects ([class.copy.ctor]). Rationale: changing
the parameter to `volatile const X&` would greatly complicate the generation
of efficient code. -/
def isoClassCopyVolatile : DiffEntry :=
  isoEntry "diff.class" ["class.copy.ctor"] .wellDefinedDeleted .semanticTransformation .seldom

/-- [diff.iso.class], [class.bit]: bit-fields of type plain `int` are signed
here; the choice is implementation-defined in C. -/
def plainIntBitfieldSigned (lang : Lang) : Option Bool :=
  match lang with
  | .isoC => none
  | _ => some true

#guard plainIntBitfieldSigned .isoC == none
#guard plainIntBitfieldSigned .cpp == some true

/-- Entry: signedness of plain int bit-fields ([class.bit]). Rationale: the
signedness needs to be consistent among template specializations. -/
def isoClassBitfield : DiffEntry :=
  isoEntry "diff.class" ["class.bit"] .semanticsChanged .syntacticTransformation .seldom

/-- [diff.iso.class], [class.nest]: the name of a nested class is local to
its enclosing class here; in C it belongs to the scope of the outermost
enclosing class. -/
def nestedClassVisibleOutside (lang : Lang) : Bool :=
  nestedTypeNameVisibleInEnclosingScope lang

/- `struct Y yy;` after `struct X { struct Y { ... } y; };` is valid C,
invalid C++. -/
#guard nestedClassVisibleOutside .isoC == true
#guard nestedClassVisibleOutside .cpp == false

/-- The fix: declare the struct tag in the scope of the enclosing struct
before the enclosing struct is defined. -/
def nestedClassFix (_lang : Lang) : Conformance := .wellFormed

/-- Entry: nested class names ([class.nest]). Rationale: C++ classes have
member functions which require that classes establish scopes. -/
def isoClassNested : DiffEntry :=
  isoEntry "diff.class" ["class.nest"] .semanticsChanged .semanticTransformation .seldom

/-- [diff.iso.class], [class.member.lookup]: a typedef-name may not be
redeclared in a class definition after being used in that definition. -/
def redeclareTypedefInClass (lang : Lang) (usedBefore : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if usedBefore then .illFormed else .wellFormed

/- `typedef int I; struct S { I i; int I; };` valid C, invalid C++. -/
#guard redeclareTypedefInClass .isoC true == .wellFormed
#guard redeclareTypedefInClass .cpp true == .illFormed
#guard redeclareTypedefInClass .cpp false == .wellFormed

/-- Entry: redeclaring a typedef-name in a class ([class.member.lookup]).
Rationale: allowing such a redefinition after the type has been used can
create confusion. -/
def isoClassRedeclare : DiffEntry :=
  isoEntry "diff.class" ["class.member.lookup"] .wellDefinedDeleted .semanticTransformation .seldom

/-- All entries of [diff.iso.class]. -/
def isoClassEntries : List DiffEntry :=
  [isoClassName, isoClassCopyVolatile, isoClassBitfield, isoClassNested, isoClassRedeclare]

/-! ## [diff.iso.cpp]: preprocessing directives -/

/-- [diff.iso.cpp], [cpp.predefined]: whether `__STDC__` is defined and
what its value is are implementation-defined here; in C it is defined and
has value `1`. -/
def stdcMacro (lang : Lang) : Option Nat :=
  match lang with
  | .isoC => some 1
  | _ => none

/-- The behavior class of the macro in each language. -/
def stdcBehavior (lang : Lang) : BehaviorClass :=
  match lang with
  | .isoC => .defined
  | _ => .implementationDefined

#guard stdcMacro .isoC == some 1
#guard stdcBehavior .cpp == .implementationDefined

/-- Entry: `__STDC__` ([cpp.predefined]). Rationale: mandating that
`__STDC__` be defined would require translators to make an incorrect claim. -/
def isoCppPredefined : DiffEntry :=
  isoEntry "diff.cpp" ["cpp.predefined"] .semanticsChanged .semanticTransformation .common

/-- Every entry of [diff.iso.dcl], [diff.iso.class] and [diff.iso.cpp] has a
difficulty and a prevalence. -/
theorem isoDclEntries_isIso : ∀ e ∈ isoDclEntries ++ isoClassEntries ++ [isoCppPredefined],
    IsIsoEntry e := by
  intro e he
  have h := List.all_eq_true.mp
    (show ((isoDclEntries ++ isoClassEntries ++ [isoCppPredefined]).all
      fun e => e.difficulty.isSome && e.prevalence.isSome) = true from by decide) e he
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, h.2⟩

end CppStd.Compatibility.Part02
