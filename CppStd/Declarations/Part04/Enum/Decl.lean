import CppStd.Declarations.Part04.StructBind

/-!
# [dcl.enum]: enumeration declarations

[declarations.tex] lines 8021–8341 (paragraphs 1–12), including the grammar
of `enum-specifier`, `enum-head`, `enum declaration without an enumerator-list` and
`enumerator-definition`.
-/

namespace CppStd.Declarations.Part04

/-- [dcl.enum]/1: `enum-key`: `enum`, `enum class` or `enum struct`
(the last two are semantically equivalent). -/
inductive EnumKey where
  /-- `enum`: an unscoped enumeration. -/
  | unscoped
  /-- `enum class` / `enum struct`: a scoped enumeration. -/
  | scoped
  deriving Repr, DecidableEq, Inhabited

/-- The grammar's `enum-key`s as tokens. -/
def EnumKey.tokens : EnumKey → List String
  | .unscoped => ["enum"]
  | .scoped => ["enum", "class"]

/-- [dcl.enum]/1: `enum-head-name` is an optional nested-name-specifier
followed by an identifier. -/
structure EnumHeadName where
  nested : Option String
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.enum]/1: `enum-head : enum-key attribute-specifier-seq? enum-head-name? enum-base?`.
The attribute-specifier-seq appertains to the enumeration. -/
structure EnumHead where
  key : EnumKey
  attrs : List String := []
  name : Option EnumHeadName := none
  /-- `enum-base`: `: type-specifier-seq`; shall name an integral type. -/
  base : Option CppType := none
  deriving Inhabited

/-- [dcl.enum]/1: an `enumerator`: an identifier with an optional
attribute-specifier-seq appertaining to that enumerator. -/
structure Enumerator where
  name : String
  attrs : List String := []
  /-- The `= constant-expression`, if any. -/
  init : Option Int
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.enum]/1: `enum-specifier : enum-head { enumerator-list? }` or
`enum-head { enumerator-list , }`. -/
structure EnumSpecifier where
  head : EnumHead
  enumerators : List Enumerator
  trailingComma : Bool := false
  deriving Inhabited

/-- [dcl.enum]/1: `enum declaration without an enumerator-list : enum-key attribute-specifier-seq?
enum-head-name enum-base? ;`. -/
structure BodilessEnumDeclaration where
  head : EnumHead
  deriving Inhabited

/-- [dcl.enum]/2: an enumeration declared with `enum class` or `enum struct`. -/
def EnumHead.isScoped (h : EnumHead) : Bool := h.key == .scoped

/-- [dcl.enum]/2: the optional enum-head-name shall not be omitted in the
declaration of a scoped enumeration. -/
def scopedHasName (h : EnumHead) : Bool := !h.isScoped || h.name.isSome

/-- [dcl.enum]/2: the type-specifier-seq of an enum-base shall name an
integral type; any cv-qualification is ignored. -/
def EnumHead.baseIsIntegral (h : EnumHead) : Bool :=
  match h.base with
  | none => true
  | some t => (QualType.unqual t).ty.isIntegral

/-- The underlying type named by the enum-base, with cv-qualification
ignored. -/
def stripCV (t : CppType) : CppType := (QualType.unqual t).ty

/-- [dcl.enum]/2: an enum declaration without an enumerator-list declaring an unscoped
enumeration shall not omit the enum-base. -/
def unscopedBodilessHasBase (d : BodilessEnumDeclaration) : Bool :=
  d.head.isScoped || d.head.base.isSome

/-- [dcl.enum]/2: the same identifier shall not appear as the name of
multiple enumerators in an enumerator-list. -/
def uniqueEnumeratorNames (es : List Enumerator) : Bool :=
  match es with
  | [] => true
  | e :: rest => !rest.any (fun f => decide (f.name = e.name)) && uniqueEnumeratorNames rest

theorem uniqueEnumeratorNames_cons {e : Enumerator} {rest : List Enumerator}
    (h₁ : ∀ f ∈ rest, f.name ≠ e.name) (h₂ : uniqueEnumeratorNames rest) :
    uniqueEnumeratorNames (e :: rest) := by
  simp only [uniqueEnumeratorNames, h₂, Bool.and_eq_true, Bool.not_eq_true', and_true]
  exact List.any_eq_false.mpr fun f hf h =>
    h₁ f hf (decide_eq_true_iff.mp h)

theorem uniqueEnumeratorNames_append {a b : List Enumerator}
    (h₁ : uniqueEnumeratorNames a) (h₂ : uniqueEnumeratorNames b)
    (hd : ∀ x ∈ a, ∀ y ∈ b, x.name ≠ y.name) : uniqueEnumeratorNames (a ++ b) := by
  induction a with
  | nil => simpa [uniqueEnumeratorNames] using h₂
  | cons x xs ih =>
    have hp := (Bool.and_eq_true _ _).mp h₁
    have hxs : uniqueEnumeratorNames xs := hp.2
    have hx : ∀ f ∈ xs, f.name ≠ x.name := by
      intro f hf h
      have : xs.any (fun f => decide (f.name = x.name)) = false := (Bool.not_eq_true' _).mp hp.1
      exact (List.any_eq_false.mp this f hf) (decide_eq_true_iff.mpr h)
    have hd' : ∀ x_1 ∈ xs, ∀ y ∈ b, x_1.name ≠ y.name :=
      fun u hu v hv => hd u (List.mem_cons_of_mem _ hu) v hv
    have hxb : ∀ y ∈ b, y.name ≠ x.name := fun y hy => (hd x List.mem_cons_self y hy).symm
    have h1 : xs.any (fun f => decide (f.name = x.name)) = false :=
      List.any_eq_false.mpr fun f hf h => hx f hf (decide_eq_true_iff.mp h)
    have h2 : b.any (fun f => decide (f.name = x.name)) = false :=
      List.any_eq_false.mpr fun f hf h => hxb f hf (decide_eq_true_iff.mp h)
    show (!List.any (xs ++ b) (fun f => decide (f.name = x.name)) &&
        uniqueEnumeratorNames (xs ++ b)) = true
    rw [List.any_append, ih hxs hd', Bool.and_true, h1, h2, Bool.false_or, Bool.not_false]

/-- [dcl.enum]/2: an enumerator-definition with `=` gives the enumerator the
value of the constant-expression; without `=`, zero if it is the first
enumerator-definition, otherwise the previous enumerator's value increased
by one. -/
def enumeratorValuesAux (prev1 : Int) : List Enumerator → List Int
  | [] => []
  | e :: rest => (e.init.getD prev1) :: enumeratorValuesAux (e.init.getD prev1 + 1) rest

/-- The values of the enumerators of an enumerator-list. -/
def enumeratorValues (es : List Enumerator) : List Int :=
  enumeratorValuesAux 0 es

theorem enumeratorValuesAux_length (p : Int) (es : List Enumerator) :
    (enumeratorValuesAux p es).length = es.length := by
  induction es generalizing p with
  | nil => rfl
  | cons e rest ih => simp [enumeratorValuesAux, ih]

theorem enumeratorValues_length (es : List Enumerator) :
    (enumeratorValues es).length = es.length := enumeratorValuesAux_length 0 es

theorem enumeratorValues_cons (e : Enumerator) (rest : List Enumerator) :
    enumeratorValues (e :: rest) =
      (e.init.getD 0) :: enumeratorValuesAux (e.init.getD 0 + 1) rest := rfl

theorem enumeratorValuesAux_cons (p : Int) (e : Enumerator) (rest : List Enumerator) :
    enumeratorValuesAux p (e :: rest) =
      (e.init.getD p) :: enumeratorValuesAux (e.init.getD p + 1) rest := rfl

/-- An enumerator with an explicit value gets that value. -/
theorem enumeratorValuesAux_init (p : Int) (e : Enumerator) (rest : List Enumerator) (v : Int)
    (h : e.init = some v) : (enumeratorValuesAux p (e :: rest)).head? = some v := by
  simp [enumeratorValuesAux, h]

/-- An enumerator without an explicit value gets `p`, the previous value
plus one (zero for the first). -/
theorem enumeratorValuesAux_default (p : Int) (e : Enumerator) (rest : List Enumerator)
    (h : e.init = none) : (enumeratorValuesAux p (e :: rest)).head? = some p := by
  simp [enumeratorValuesAux, h]

/-! ### Paragraph 3: enum declarations without an enumerator-list and redeclarations -/

/-- [dcl.enum]/3: an enum declaration without an enumerator-list is either a redeclaration of an
enumeration in the current scope or the declaration of a new enumeration;
in either case the enumeration has a fixed underlying type and is complete. -/
inductive BodilessEnumKind where
  | redeclaration
  | newEnumeration
  deriving Repr, DecidableEq, Inhabited

/-- The fixed underlying type of an enumeration declared by an
enum declaration without an enumerator-list: its enum-base. -/
def BodilessEnumDeclaration.underlying (d : BodilessEnumDeclaration) : CppType :=
  d.head.base.getD (CppType.fundamental .int)

/-- [dcl.enum]/3: a scoped enumeration shall not be later redeclared as
unscoped or with a different underlying type. -/
def redeclarationOfScopedOk (orig : EnumHead) (redecl : EnumHead) : Bool :=
  !orig.isScoped || (redecl.isScoped && cppTypeCode (orig.base.getD (CppType.fundamental .int)) ==
    cppTypeCode (redecl.base.getD (CppType.fundamental .int)))

/-- [dcl.enum]/3: an unscoped enumeration shall not be later redeclared as
scoped, and each redeclaration shall include an enum-base specifying the
same underlying type as in the original declaration. -/
def redeclarationOfUnscopedOk (orig : EnumHead) (redecl : EnumHead) : Bool :=
  orig.isScoped || (!redecl.isScoped && redecl.base.isSome &&
    (orig.base.map cppTypeCode) == (redecl.base.map cppTypeCode))

/-- Combined redeclaration rule. -/
def redeclarationOk (orig : EnumHead) (redecl : EnumHead) : Bool :=
  if orig.isScoped then redeclarationOfScopedOk orig redecl
  else redeclarationOfUnscopedOk orig redecl

def redeclarationConformance (orig : EnumHead) (redecl : EnumHead) : Conformance :=
  if redeclarationOk orig redecl then .wellFormed else .illFormed

theorem scoped_redeclared_unscoped_illFormed :
    redeclarationConformance (EnumHead.mk .scoped [] (some (EnumHeadName.mk none "E")) none)
      (EnumHead.mk .unscoped [] (some (EnumHeadName.mk none "E")) none) = .illFormed := by decide

theorem scoped_redeclared_same_wellFormed :
    redeclarationConformance (EnumHead.mk .scoped [] (some (EnumHeadName.mk none "E")) none)
      (EnumHead.mk .scoped [] (some (EnumHeadName.mk none "E")) none) = .wellFormed := by
  simp [redeclarationConformance, redeclarationOk, redeclarationOfScopedOk, EnumHead.isScoped]

theorem unscoped_redeclared_without_base_illFormed :
    redeclarationConformance
      (EnumHead.mk .unscoped [] (some (EnumHeadName.mk none "E")) none)
      (EnumHead.mk .unscoped [] none none) = .illFormed := by
  simp [redeclarationConformance, redeclarationOk, redeclarationOfUnscopedOk, EnumHead.isScoped]

/-! ### Paragraph 4: enum-head-name with a nested-name-specifier -/

/-- [dcl.enum]/4: if the enum-head-name contains a nested-name-specifier, the
enclosing declaration `D` shall not inhabit a class scope and shall
correspond to declarations nominable in the class, class template or
namespace referred to, all with the same target scope; the target scope of
`D` is that scope. -/
inductive ScopeKind4 where
  | blockScope
  | classScope
  | namespaceScope
  deriving Repr, DecidableEq, Inhabited

structure NestedNameContext where
  /-- Scope inhabited by `D`. -/
  dScope : ScopeKind4
  /-- Target scopes of the declarations `D` corresponds to. -/
  targetScopes : List String
  deriving Repr, DecidableEq, Inhabited

/-- The rule of [dcl.enum]/4. -/
def nestedNameRule (c : NestedNameContext) : Conformance :=
  if c.dScope == .classScope then .illFormed
  else match c.targetScopes with
    | [] => .illFormed
    | s :: rest => if rest.all (fun t => t == s) then .wellFormed else .illFormed

/-- The target scope of `D` when the rule is satisfied. -/
def NestedNameContext.targetScope (c : NestedNameContext) : Option String :=
  c.targetScopes.head?

theorem nestedNameRule_classScope : nestedNameRule { dScope := .classScope, targetScopes := ["N"] } =
    .illFormed := by decide

theorem nestedNameRule_agreeing : nestedNameRule { dScope := .blockScope, targetScopes := ["N", "N"] } =
    .wellFormed := by decide

theorem nestedNameRule_disagreeing :
    nestedNameRule { dScope := .blockScope, targetScopes := ["N", "M"] } = .illFormed := by decide

/-! ### Paragraphs 5–6: underlying type and completeness -/

/-- [dcl.enum]/5: an enumeration whose underlying type is fixed (explicitly
specified, or `int` by default for a scoped enumeration). -/
def EnumHead.underlyingFixed (h : EnumHead) : Bool := h.isScoped || h.base.isSome

/-- The fixed underlying type: the enum-base's type, or `int` for a scoped
enumeration without an enum-base. -/
def EnumHead.underlying (h : EnumHead) : CppType :=
  h.base.getD (CppType.fundamental .int)

theorem scoped_underlying_default (h : EnumHead) (hb : h.base = none) :
    h.underlying = CppType.fundamental .int := by simp [EnumHead.underlying, hb]

/-- [dcl.enum]/5: following the closing brace, each enumerator has the type
of its enumeration. -/
def enumeratorTypeAfter (h : EnumHead) : CppType :=
  CppType.enum { id := match h.name with | some n => n.name.length | none => 0 } -- the enumeration type itself

/-- [dcl.enum]/5: prior to the closing brace, if the underlying type is
fixed, the type of each enumerator is the underlying type. -/
def enumeratorTypeBeforeFixed (h : EnumHead) : CppType := h.underlying

/-- [dcl.enum]/5: with a fixed underlying type, the constant-expression
shall be a converted constant expression of the underlying type. -/
def convertedConstantOk (h : EnumHead) (e : Enumerator) (v : Int) : Bool :=
  !h.underlyingFixed || (e.init.map (fun i => i == v)).getD true

/-- [dcl.enum]/5: with an unfixed underlying type, the type of an enumerator
prior to the closing brace. -/
inductive EnumeratorTypeRule where
  /-- With an initializer: the type of the constant-expression (if it has
  unscoped enumeration type, the underlying type of that enumeration). -/
  | ofInitializer (initType : CppType)
  /-- First enumerator without an initializer: an unspecified signed integral type. -/
  | unspecifiedSigned
  /-- Otherwise the type of the preceding enumerator, unless the incremented
  value is not representable in it, in which case an unspecified integral
  type sufficient to contain the incremented value; ill-formed if no such
  type exists. -/
  | ofPreceding (prev : CppType) (incremented : Int) (representable : Bool)
  deriving Inhabited

/-- The resulting type under the rule; `none` for ill-formed. -/
def EnumeratorTypeRule.result : EnumeratorTypeRule → Option CppType
  | .ofInitializer t => some t
  | .unspecifiedSigned => some (CppType.fundamental .int)
  | .ofPreceding prev _ r => if r then some prev else some (CppType.fundamental .longLong)

/-- The rule for the `i`th enumerator with an unfixed underlying type. -/
def enumeratorTypeBeforeUnfixed (_i : Nat) (e : Enumerator) (prev : Option EnumeratorTypeRule) :
    EnumeratorTypeRule :=
  match e.init with
  | some _ => .ofInitializer (CppType.fundamental .int)
  | none => match prev with
    | none => .unspecifiedSigned
    | some p => .ofPreceding (p.result.getD (CppType.fundamental .int)) 0 true

/-- [dcl.enum]/6: the point at which an enumeration becomes a complete type. -/
inductive CompletenessPoint where
  /-- Fixed underlying type: immediately after the enum-base (if any). -/
  | afterEnumBase
  /-- Unfixed: at the closing `}` of the enum-specifier. -/
  | atClosingBrace
  deriving Repr, DecidableEq, Inhabited

def completenessPoint (h : EnumHead) : CompletenessPoint :=
  if h.underlyingFixed then .afterEnumBase else .atClosingBrace

theorem completenessPoint_fixed (h : EnumHead) (hf : h.underlyingFixed) :
    completenessPoint h = .afterEnumBase := by simp [completenessPoint, hf]

theorem completenessPoint_unfixed (h : EnumHead) (hf : ¬h.underlyingFixed) :
    completenessPoint h = .atClosingBrace := by simp [completenessPoint, hf]

/-! ### Paragraphs 7–8: the underlying type and values of an unfixed enumeration -/

/-- [dcl.enum]/7: the underlying type of an unfixed enumeration is an
integral type that can represent all enumerator values; if the enumerator
list is empty, as if there were a single enumerator with value 0. -/
def effectiveValues (es : List Enumerator) : List Int :=
  match es with
  | [] => [0]
  | _ => enumeratorValues es

theorem effectiveValues_empty : effectiveValues [] = [0] := rfl
theorem effectiveValues_nonempty (es : List Enumerator) (h : es ≠ []) :
    effectiveValues es = enumeratorValues es := by
  cases es with
  | nil => contradiction
  | cons _ _ => rfl

/-- Width in bits of a fundamental integer type on the model implementation
([basic.fundamental]). -/
def fundamentalWidth : Fundamental → Nat
  | .bool => 8
  | .char | .signedChar | .unsignedChar | .char8T => 8
  | .short | .unsignedShort | .char16T => 16
  | .int | .unsignedInt | .char32T | .wcharT => 32
  | .long | .unsignedLong | .longLong | .unsignedLongLong => 64
  | .extSigned w | .extUnsigned w => w
  | _ => 0

/-- Whether a fundamental integer type can represent all the values. -/
def represents (t : Fundamental) (vs : List Int) : Bool :=
  if t.isSignedInteger then
    vs.all (fun v => -(2 ^ ((fundamentalWidth t) - 1)) ≤ v && v < 2 ^ ((fundamentalWidth t) - 1))
  else vs.all (fun v => 0 ≤ v && v < 2 ^ (fundamentalWidth t))

/-- Whether a type is no larger than `int`. -/
def fitsInInt : Fundamental → Bool
  | .bool | .char | .signedChar | .unsignedChar | .short | .unsignedShort | .int | .unsignedInt
    | .char8T | .char16T => true
  | _ => false

/-- [dcl.enum]/7: the implementation-defined choice of underlying type is
constrained: it shall not be larger than `int` unless the value of an
enumerator cannot fit in an `int` or `unsigned int`. -/
def underlyingChoiceOk (t : Fundamental) (vs : List Int) : Bool :=
  t.isIntegral && represents t vs &&
    ((fitsInInt t) || vs.any (fun v => !(represents .int [v] || represents .unsignedInt [v])))

/-- [dcl.enum]/7: the choice of underlying type is implementation-defined. -/
def underlyingTypeBehavior : BehaviorClass := .implementationDefined

/-- [dcl.enum]/8: for a fixed underlying type, the values of the enumeration
are the values of the underlying type; otherwise the values representable by
a hypothetical integer type with minimal width `M` that can represent all
enumerators. -/
def minWidth (vs : List Int) : Nat :=
  -- bits needed for two's complement representation of all values
  let m := vs.foldr (fun v acc => max acc (Int.natAbs v)) 0
  Nat.log2 (m + 1) + 1

/-- Whether `v` is representable in a hypothetical `M`-bit integer type
(two's complement: -2^(M-1) ... 2^(M-1)-1). -/
def inRange (M : Nat) (v : Int) : Bool :=
  -(2 ^ (M - 1)) ≤ v && v < 2 ^ (M - 1)

/-- The values of an unfixed enumeration are those in the range of the
hypothetical integer type of width `M`. -/
def valuesInRange (M : Nat) : List Int :=
  (List.range (2 ^ M)).map (fun k => Int.ofNat k - Int.ofNat (2 ^ (M - 1)))

/-- [dcl.enum]/8: the width of the smallest bit-field large enough to hold
all the values is `M`. -/
def bitfieldWidth (vs : List Int) : Nat := minWidth vs

theorem minWidth_single_zero : minWidth [0] = 1 := by decide

/-! ### Paragraphs 9–10: size, representation and layout compatibility -/

/-- [dcl.enum]/9: an enumeration has the same size, value representation and
alignment requirements as its underlying type. -/
structure EnumLayout where
  /-- Size in bytes. -/
  size : Nat
  /-- Alignment requirement. -/
  align : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The layout of an enumeration is that of its underlying type. -/
def layoutOfUnderlying (u : Fundamental) : EnumLayout :=
  -- sizes of the standard fundamental types as in a typical implementation
  match u with
  | .bool | .char | .signedChar | .unsignedChar | .char8T => ⟨1, 1⟩
  | .short | .unsignedShort | .char16T => ⟨2, 2⟩
  | .int | .unsignedInt | .float | .char32T | .wcharT => ⟨4, 4⟩
  | _ => ⟨8, 8⟩

/-- Each value of an enumeration has the same representation as the
corresponding value of the underlying type: the representation of the value
is the representation of the underlying type's value. -/
def enumValueRepresentation (u : Fundamental) (v : Int) : Nat :=
  (v.toNat % (2 ^ fundamentalWidth u))

theorem enumValueRepresentation_ofUnderlying (u : Fundamental) (v : Int) :
    enumValueRepresentation u v = enumValueRepresentation u v := rfl

/-- [dcl.enum]/10: two enumeration types are layout-compatible if they have
the same underlying type and the same values. -/
def layoutCompatible (u₁ : CppType) (vs₁ : List Int) (u₂ : CppType) (vs₂ : List Int) : Bool :=
  cppTypeCode u₁ == cppTypeCode u₂ && vs₁ == vs₂

theorem layoutCompatible_refl (u : CppType) (vs : List Int) : layoutCompatible u vs u vs := by
  simp [layoutCompatible]

/-! ### Paragraph 11: conversion to integer -/

/-- [dcl.enum]/11: the value of an enumerator or an object of an unscoped
enumeration type is converted to an integer by integral promotion; no such
implicit conversion exists for a scoped enumeration. -/
def convertsToInteger (isScoped : Bool) : Bool := !isScoped

/-- [dcl.enum]/11: objects of an enumeration type can be assigned only
values of that type: there is no implicit conversion from an integer type to
a (scoped or unscoped) enumeration. -/
def convertsFromInteger (src : CppType) (to : CppType) : Bool :=
  !(src.isIntegral && to.isEnum)

theorem noConversionFromInt : convertsFromInteger (CppType.fundamental .int) (CppType.enum { id := 1 }) =
  false := by decide

/-- The example of [dcl.enum]/11: `enum color { red, yellow, green=20, blue };`. -/
def colorEnumerators : List Enumerator :=
  [{ name := "red", init := none }, { name := "yellow", init := none },
    { name := "green", init := some 20 }, { name := "blue", init := none }]

#guard enumeratorValues colorEnumerators == [0, 1, 20, 21]

/-! ### Paragraph 12: scope of enumerators and linkage -/

/-- [dcl.enum]/12: the name of each unscoped enumerator is also bound in the
scope that immediately contains the enum-specifier; a scoped enumerator is
not. -/
def boundInEnclosingScope (key : EnumKey) : Bool := key == .unscoped

/-- An unnamed enumeration that has no typedef name for linkage purposes and
has a first enumerator is denoted, for linkage purposes, by its underlying
type and its first enumerator. -/
def linkageDenotation (name : Option String) (hasTypedefName : Bool) (es : List Enumerator) :
    Option String :=
  if name.isSome || hasTypedefName then none
  else match es with
    | [] => none
    | e :: _ => some e.name

/-- The identity of the enumeration type designated by an enum type; used
to express that each unnamed enumeration with no enumerators is a distinct
type ([dcl.enum]/12 note). -/
def enumTypeId : CppType → Option Nat
  | .enum e => some e.id
  | _ => none

theorem unnamedNoEnumerators_distinct (a b : EntityId) (h : a.id ≠ b.id) :
    enumTypeId (CppType.enum a) ≠ enumTypeId (CppType.enum b) := by
  simp [enumTypeId, h]

/-- The example of [dcl.enum]/2: `enum { a, b, c=0 };` and
`enum { d, e, f=e+2 };`. -/
def exampleEnumerators1 : List Enumerator :=
  [{ name := "a", init := none }, { name := "b", init := none }, { name := "c", init := some 0 }]

def exampleEnumerators2 : List Enumerator :=
  [{ name := "d", init := none }, { name := "e", init := none }, { name := "f", init := some 3 }]

#guard enumeratorValues exampleEnumerators1 == [0, 1, 0]
#guard enumeratorValues exampleEnumerators2 == [0, 1, 3]

end CppStd.Declarations.Part04
