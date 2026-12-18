import CppStd.Core

/-!
# [utilities.general], [utility.syn] and shared vocabulary for [utility], [pairs]

Type transformations and type-property queries used throughout the unit are
owned by [meta] (`<type_traits>`); they appear here as minimal local
definitions or as fields of the parameter structure `Traits`.
-/

namespace CppStd.Utilities.Part01

/-! ## [utilities.general] -/

/-- [utilities.general]/1, Table [tab:utilities.summary]: one row of the
"General utilities library summary" (subclause label, title, header). -/
structure SummaryRow where
  subclause : String
  title : String
  header : String
  deriving Repr, DecidableEq

/-- [utilities.general]/1, Table [tab:utilities.summary]. The row for [pairs]
has an empty header cell in the draft and shares the `<utility>` cell of the
row above it. -/
def utilitiesSummary : List SummaryRow := [
  ⟨"utility", "Utility components", "<utility>"⟩,
  ⟨"pairs", "Pairs", "<utility>"⟩,
  ⟨"tuple", "Tuples", "<tuple>"⟩,
  ⟨"optional", "Optional objects", "<optional>"⟩,
  ⟨"variant", "Variants", "<variant>"⟩,
  ⟨"any", "Storage for any type", "<any>"⟩,
  ⟨"expected", "Expected objects", "<expected>"⟩,
  ⟨"bitset", "Fixed-size sequences of bits", "<bitset>"⟩,
  ⟨"function.objects", "Function objects", "<functional>"⟩,
  ⟨"bit", "Bit manipulation", "<bit>"⟩]

/-- [utilities.general]/1: the header that Table [tab:utilities.summary]
assigns to a subclause. -/
def headerOfSubclause (label : String) : Option String :=
  (utilitiesSummary.find? (·.subclause == label)).map (·.header)

#guard utilitiesSummary.length = 10
#guard (utilitiesSummary.map (·.header)).eraseDups.length = 9
#guard headerOfSubclause "pairs" = some "<utility>"
#guard headerOfSubclause "bit" = some "<bit>"
#guard headerOfSubclause "memory" = none

/-! ## Type vocabulary ([dcl.ref], [defns.referenceable], [meta.trans]) -/

/-- `T&` for a non-reference `T` ([dcl.ref]). -/
def lref (t : QualType) : QualType := .mk {} (.reference .lvalue t)

/-- `T&&` for a non-reference `T` ([dcl.ref]). -/
def rref (t : QualType) : QualType := .mk {} (.reference .rvalue t)

/-- [meta.unary.cat] `is_lvalue_reference_v`. -/
def isLvalueReference (t : QualType) : Bool :=
  match t.ty with | .reference .lvalue _ => true | _ => false

/-- [meta.unary.cat] `is_rvalue_reference_v`. -/
def isRvalueReference (t : QualType) : Bool :=
  match t.ty with | .reference .rvalue _ => true | _ => false

/-- [meta.unary.prop] `is_const_v`: a const type. Reference and function
types are never const-qualified. -/
def isConst (t : QualType) : Bool := t.cv.const

/-- [defns.referenceable]: an object type, a function type that does not
have cv-qualifiers or a ref-qualifier, or a reference type. -/
def isReferenceable (t : QualType) : Bool :=
  match t.ty with
  | .function _ _ _ cv ref _ => cv == CV.none && ref.isNone
  | .fundamental .void => false
  | _ => true

/-- [meta.trans.ref] `remove_reference_t`. -/
def removeReference (t : QualType) : QualType :=
  match t.ty with
  | .reference _ r => r
  | _ => t

/-- [meta.trans.ref] `add_lvalue_reference_t`: `T&` if `T` is referenceable
(with reference collapsing, [dcl.ref]/6), otherwise `T`. -/
def addLvalueRef (t : QualType) : QualType :=
  match t.ty with
  | .reference _ r => lref r
  | _ => if isReferenceable t then lref t else t

/-- [meta.trans.ref] `add_rvalue_reference_t`: `T&&` if `T` is referenceable
(with reference collapsing, [dcl.ref]/6: `T& &&` is `T&`), otherwise `T`. -/
def addRvalueRef (t : QualType) : QualType :=
  match t.ty with
  | .reference _ _ => t
  | _ => if isReferenceable t then rref t else t

/-- [meta.trans.cv] `add_const_t`: `const T`, except that reference and
function types are unchanged. -/
def addConst (t : QualType) : QualType :=
  if t.ty.isReference || t.ty.isFunction then t else t.addCV CV.c

/-- [meta.trans.other] `remove_cvref_t`. -/
def removeCvref (t : QualType) : QualType := (removeReference t).removeCV

/-- [meta.trans.other] `decay_t`: with `U = remove_reference_t<T>`, array of
`X` becomes `X*`, a function type becomes a pointer to it, otherwise
`remove_cv_t<U>`. -/
def decay (t : QualType) : QualType :=
  let u := removeReference t
  match u.ty with
  | .array e _ => .mk {} (.pointer e)
  | .function .. => .mk {} (.pointer u)
  | _ => u.removeCV

/-- [meta.trans.other] `unwrap_ref_decay_t`, [refwrap.unwrapref]: `X&` if
`decay_t<T>` is `reference_wrapper<X>`, otherwise `decay_t<T>`. The
recognizer `refWrapper?` for specializations of `reference_wrapper`
([refwrap]) is a parameter. -/
def unwrapRefDecay (refWrapper? : QualType → Option QualType) (t : QualType) : QualType :=
  match refWrapper? (decay t) with
  | some x => lref x
  | none => decay t

/-- [expr.call]/13, [basic.lval]: the value category of a function call (or
cast) whose type is `r`: lvalue for an lvalue reference or an rvalue
reference to function, xvalue for an rvalue reference to object, prvalue
otherwise. -/
def callCategory (r : QualType) : ValueCategory :=
  match r.ty with
  | .reference .lvalue _ => .lvalue
  | .reference .rvalue t => if t.ty.isFunction then .lvalue else .xvalue
  | _ => .prvalue

/-- [temp.deduct.call]/3: deduction of `A` for a forwarding reference
parameter `A&&` from an argument of (non-reference) type `t` and the given
value category: `t&` for an lvalue, `t` otherwise. -/
def deduceForwardingRef (t : QualType) (cat : ValueCategory) : QualType :=
  if cat = .lvalue then lref t else t

/-- [dcl.init.ref]/5, restricted to reference-compatible operands: whether a
parameter of reference type `param` can bind an expression of category
`cat`. A non-const lvalue reference binds only lvalues, an rvalue reference
to object binds only rvalues, `const T&` binds anything. -/
def refBinds (param : QualType) (cat : ValueCategory) : Bool :=
  match param.ty with
  | .reference .lvalue t => cat == .lvalue || (t.cv.const && !t.cv.volatile)
  | .reference .rvalue t => cat.isRvalue || t.ty.isFunction
  | _ => true

/-! ## Type-property queries ([meta.unary.prop], [meta.rel]) -/

/-- Type properties that depend on the declarations of the program; owned by
[meta.unary.prop], [meta.rel] and [temp.param]. The primitive queries are
parameters; the derived queries below are defined from them exactly as
Table [tab:meta.unary.prop] defines them. -/
structure Traits where
  /-- `is_constructible_v<T, Args...>`. -/
  isConstructible : QualType → List QualType → Bool
  /-- `is_nothrow_constructible_v<T, Args...>`. -/
  isNothrowConstructible : QualType → List QualType → Bool
  /-- `is_assignable_v<T, U>`. -/
  isAssignable : QualType → QualType → Bool
  /-- `is_nothrow_assignable_v<T, U>`. -/
  isNothrowAssignable : QualType → QualType → Bool
  /-- `is_swappable_with_v<T, U>`. -/
  isSwappableWith : QualType → QualType → Bool
  /-- `is_nothrow_swappable_with_v<T, U>`. -/
  isNothrowSwappableWith : QualType → QualType → Bool
  /-- `is_convertible_v<From, To>`. -/
  isConvertible : QualType → QualType → Bool
  /-- `T` is implicitly default-constructible: copy-list-initialization from
  `{}` is well-formed ([pairs.pair]/7 and its note). -/
  isImplicitlyDefaultConstructible : QualType → Bool
  /-- `reference_constructs_from_temporary_v<T, U>`. -/
  referenceConstructsFromTemporary : QualType → QualType → Bool
  /-- `is_trivially_destructible_v<T>`. -/
  isTriviallyDestructible : QualType → Bool
  /-- `T` is a structural type ([temp.param]). -/
  isStructural : QualType → Bool
  /-- A nothrow-constructible type is constructible. -/
  nothrowConstructible_imp : ∀ t as, isNothrowConstructible t as = true → isConstructible t as = true
  /-- A nothrow-assignable type is assignable. -/
  nothrowAssignable_imp : ∀ t u, isNothrowAssignable t u = true → isAssignable t u = true
  /-- A nothrow-swappable type is swappable. -/
  nothrowSwappable_imp : ∀ t u, isNothrowSwappableWith t u = true → isSwappableWith t u = true

namespace Traits
variable (Tr : Traits)

/-- [meta.unary.prop] `is_default_constructible_v<T>` is
`is_constructible_v<T>`. -/
def isDefaultConstructible (t : QualType) : Bool := Tr.isConstructible t []

/-- [meta.unary.prop] `is_copy_constructible_v<T>`: for a referenceable `T`,
`is_constructible_v<T, const T&>`, otherwise `false`. -/
def isCopyConstructible (t : QualType) : Bool :=
  isReferenceable t && Tr.isConstructible t [addLvalueRef (addConst t)]

/-- [meta.unary.prop] `is_move_constructible_v<T>`: for a referenceable `T`,
`is_constructible_v<T, T&&>`, otherwise `false`. -/
def isMoveConstructible (t : QualType) : Bool :=
  isReferenceable t && Tr.isConstructible t [addRvalueRef t]

/-- [meta.unary.prop] `is_nothrow_move_constructible_v<T>`. -/
def isNothrowMoveConstructible (t : QualType) : Bool :=
  isReferenceable t && Tr.isNothrowConstructible t [addRvalueRef t]

/-- [meta.unary.prop] `is_copy_assignable_v<T>`: for a referenceable `T`,
`is_assignable_v<T&, const T&>`, otherwise `false`. -/
def isCopyAssignable (t : QualType) : Bool :=
  isReferenceable t && Tr.isAssignable (addLvalueRef t) (addLvalueRef (addConst t))

/-- [meta.unary.prop] `is_move_assignable_v<T>`: for a referenceable `T`,
`is_assignable_v<T&, T&&>`, otherwise `false`. -/
def isMoveAssignable (t : QualType) : Bool :=
  isReferenceable t && Tr.isAssignable (addLvalueRef t) (addRvalueRef t)

/-- [meta.unary.prop] `is_nothrow_move_assignable_v<T>`. -/
def isNothrowMoveAssignable (t : QualType) : Bool :=
  isReferenceable t && Tr.isNothrowAssignable (addLvalueRef t) (addRvalueRef t)

/-- [meta.unary.prop] `is_swappable_v<T>`: for a referenceable `T`,
`is_swappable_with_v<T&, T&>`, otherwise `false`. -/
def isSwappable (t : QualType) : Bool :=
  isReferenceable t && Tr.isSwappableWith (addLvalueRef t) (addLvalueRef t)

/-- [meta.unary.prop] `is_nothrow_swappable_v<T>`. -/
def isNothrowSwappable (t : QualType) : Bool :=
  isReferenceable t && Tr.isNothrowSwappableWith (addLvalueRef t) (addLvalueRef t)

/-- [meta.unary.prop]: a nothrow-move-constructible type is move-constructible. -/
theorem isMoveConstructible_of_nothrow {t : QualType}
    (h : Tr.isNothrowMoveConstructible t = true) : Tr.isMoveConstructible t = true := by
  simp only [isNothrowMoveConstructible, isMoveConstructible, Bool.and_eq_true] at *
  exact ⟨h.1, Tr.nothrowConstructible_imp _ _ h.2⟩

/-- [meta.unary.prop]: a nothrow-move-assignable type is move-assignable. -/
theorem isMoveAssignable_of_nothrow {t : QualType}
    (h : Tr.isNothrowMoveAssignable t = true) : Tr.isMoveAssignable t = true := by
  simp only [isNothrowMoveAssignable, isMoveAssignable, Bool.and_eq_true] at *
  exact ⟨h.1, Tr.nothrowAssignable_imp _ _ h.2⟩

/-- [meta.unary.prop]: a nothrow-swappable type is swappable. -/
theorem isSwappable_of_nothrow {t : QualType}
    (h : Tr.isNothrowSwappable t = true) : Tr.isSwappable t = true := by
  simp only [isNothrowSwappable, isSwappable, Bool.and_eq_true] at *
  exact ⟨h.1, Tr.nothrowSwappable_imp _ _ h.2⟩

end Traits

/-! ## Specification vocabulary ([structure.specifications]) -/

/-- [structure.specifications]/3: the translation-time elements of the
description of a function (template) for one choice of template arguments.
* *Constraints*: if not met, the function does not participate in overload
  resolution.
* *Mandates*: if not met, the program is ill-formed.
* "defined as deleted": selecting it makes the program ill-formed
  ([dcl.fct.def.delete]).
* the value of the *noexcept-specifier* and of `explicit(...)`. -/
structure TemplateSpec where
  constraints : Bool := true
  mandates : Bool := true
  deleted : Bool := false
  noexcept : Bool := false
  explicit : Bool := false
  deriving Repr, DecidableEq

/-- [structure.specifications]/3: outcome of naming a function with this
description in a call: `none` if it is not a candidate (*Constraints* not
satisfied), ill-formed if it is deleted or its *Mandates* are not met. -/
def TemplateSpec.select (s : TemplateSpec) : Option Conformance :=
  if !s.constraints then none
  else if s.deleted || !s.mandates then some .illFormed
  else some .wellFormed

/-- [structure.specifications]/3.3: violating a *Preconditions* element
results in undefined behavior. -/
def preconditionBehavior (p : Prop) [Decidable p] : BehaviorClass :=
  if p then .defined else .undefined

/-- Signature of a (specialization of a) function declared in a synopsis:
parameter types, return type, and declaration specifiers. -/
structure Signature where
  params : List QualType
  ret : QualType
  noexcept : Bool
  constexpr : Bool := true
  deleted : Bool := false
  /-- [support.signal]: usable in a signal handler. -/
  signalSafe : Bool := false

/-- `void`. -/
def voidTy : QualType := .mk {} (.fundamental .void)

/-- `bool`. -/
def boolTy : QualType := .mk {} (.fundamental .bool)

/-! ## [utility.syn] -/

/-- Kinds of declarations appearing in a header synopsis. -/
inductive DeclKind where
  | function | functionTemplate | classType | classTemplate
  | partialSpecialization | explicitSpecialization
  | variable | variableTemplate | aliasTemplate | concept
  deriving Repr, DecidableEq

/-- One declaration (or overload set) of a header synopsis. -/
structure SynopsisDecl where
  name : String
  kind : DeclKind
  /-- Subclause the synopsis comment refers to for the description. -/
  owner : String
  /-- Number of overloads / declarations with this name in this group. -/
  overloads : Nat := 1
  /-- Number of those overloads declared `= delete`. -/
  deletedOverloads : Nat := 0
  /-- Marked `// exposition only`. -/
  expositionOnly : Bool := false
  deriving Repr, DecidableEq

/-- A header synopsis. -/
structure HeaderSynopsis where
  header : String
  /-- `// all freestanding` ([freestanding.item]). -/
  allFreestanding : Bool
  includes : List String
  decls : List SynopsisDecl
  deriving Repr, DecidableEq

/-- [utility.syn]/1: the synopsis of header `<utility>`, in order. -/
def utilitySynopsis : HeaderSynopsis where
  header := "<utility>"
  allFreestanding := true
  includes := ["<compare>", "<initializer_list>"]
  decls := [
    { name := "swap", kind := .functionTemplate, owner := "utility.swap", overloads := 2 },
    { name := "exchange", kind := .functionTemplate, owner := "utility.exchange" },
    { name := "forward", kind := .functionTemplate, owner := "forward", overloads := 2 },
    { name := "forward_like", kind := .functionTemplate, owner := "forward" },
    { name := "move", kind := .functionTemplate, owner := "forward" },
    { name := "move_if_noexcept", kind := .functionTemplate, owner := "forward" },
    { name := "as_const", kind := .functionTemplate, owner := "utility.as.const",
      overloads := 2, deletedOverloads := 1 },
    { name := "declval", kind := .functionTemplate, owner := "declval" },
    { name := "cmp_equal", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "cmp_not_equal", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "cmp_less", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "cmp_greater", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "cmp_less_equal", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "cmp_greater_equal", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "in_range", kind := .functionTemplate, owner := "utility.intcmp" },
    { name := "to_underlying", kind := .functionTemplate, owner := "utility.underlying" },
    { name := "unreachable", kind := .function, owner := "utility.undefined" },
    { name := "observable_checkpoint", kind := .function, owner := "utility.undefined" },
    { name := "constant_wrapper", kind := .classTemplate, owner := "const.wrap.class" },
    { name := "constexpr-param", kind := .concept, owner := "const.wrap.class",
      expositionOnly := true },
    { name := "cw-operators", kind := .classType, owner := "const.wrap.class",
      expositionOnly := true },
    { name := "cw", kind := .variableTemplate, owner := "const.wrap.class" },
    { name := "integer_sequence", kind := .classTemplate, owner := "intseq" },
    { name := "index_sequence", kind := .aliasTemplate, owner := "intseq" },
    { name := "make_integer_sequence", kind := .aliasTemplate, owner := "intseq" },
    { name := "make_index_sequence", kind := .aliasTemplate, owner := "intseq" },
    { name := "index_sequence_for", kind := .aliasTemplate, owner := "intseq" },
    { name := "tuple_size", kind := .classTemplate, owner := "intseq.binding" },
    { name := "tuple_element", kind := .classTemplate, owner := "intseq.binding" },
    { name := "tuple_size<integer_sequence<T, Values...>>", kind := .partialSpecialization,
      owner := "intseq.binding" },
    { name := "tuple_element<I, integer_sequence<T, Values...>>",
      kind := .partialSpecialization, owner := "intseq.binding", overloads := 2 },
    { name := "get", kind := .functionTemplate, owner := "intseq.binding" },
    { name := "pair", kind := .classTemplate, owner := "pairs" },
    { name := "basic_common_reference<pair<T1, T2>, pair<U1, U2>, TQual, UQual>",
      kind := .partialSpecialization, owner := "pairs" },
    { name := "common_type<pair<T1, T2>, pair<U1, U2>>", kind := .partialSpecialization,
      owner := "pairs" },
    { name := "operator==", kind := .functionTemplate, owner := "pairs.spec" },
    { name := "operator<=>", kind := .functionTemplate, owner := "pairs.spec" },
    { name := "swap", kind := .functionTemplate, owner := "pairs.spec", overloads := 2 },
    { name := "make_pair", kind := .functionTemplate, owner := "pairs.spec" },
    { name := "tuple_size<pair<T1, T2>>", kind := .partialSpecialization,
      owner := "pair.astuple" },
    { name := "tuple_element<I, pair<T1, T2>>", kind := .partialSpecialization,
      owner := "pair.astuple" },
    { name := "get", kind := .functionTemplate, owner := "pair.astuple", overloads := 12 },
    { name := "piecewise_construct_t", kind := .classType, owner := "pair.piecewise" },
    { name := "piecewise_construct", kind := .variable, owner := "pair.piecewise" },
    { name := "tuple", kind := .classTemplate, owner := "tuple" },
    { name := "in_place_t", kind := .classType, owner := "utility.syn" },
    { name := "in_place", kind := .variable, owner := "utility.syn" },
    { name := "in_place_type_t", kind := .classTemplate, owner := "utility.syn" },
    { name := "in_place_type", kind := .variableTemplate, owner := "utility.syn" },
    { name := "in_place_index_t", kind := .classTemplate, owner := "utility.syn" },
    { name := "in_place_index", kind := .variableTemplate, owner := "utility.syn" },
    { name := "monostate", kind := .classType, owner := "variant.monostate" },
    { name := "operator==", kind := .function, owner := "variant.monostate.relops" },
    { name := "operator<=>", kind := .function, owner := "variant.monostate.relops" },
    { name := "hash", kind := .classTemplate, owner := "variant.hash" },
    { name := "hash<monostate>", kind := .explicitSpecialization, owner := "variant.hash" }]

/-- [utility.syn]: the declarations of the synopsis whose description is in
subclause `label`. -/
def HeaderSynopsis.ownedBy (s : HeaderSynopsis) (label : String) : List SynopsisDecl :=
  s.decls.filter (·.owner == label)

#guard utilitySynopsis.decls.length = 56
#guard (utilitySynopsis.ownedBy "utility.intcmp").length = 7
#guard ((utilitySynopsis.ownedBy "pair.astuple").map (·.overloads)).sum = 14
#guard (utilitySynopsis.decls.filter (·.expositionOnly)).map (·.name) =
  ["constexpr-param", "cw-operators"]
#guard ((utilitySynopsis.decls.filter (·.name == "swap")).map (·.overloads)).sum = 4

/-- [utility.syn]: the tag types `in_place_t`, `in_place_type_t<T>`,
`in_place_index_t<I>` and `piecewise_construct_t` ([pair.piecewise]) are
defined in the synopsis as classes with no members other than an explicit
defaulted default constructor, each with an `inline constexpr` object. The
parameter of the template (if any) is recorded as `param`. -/
inductive TagParam where
  | none | type | index
  deriving Repr, DecidableEq

/-- [utility.syn], [pair.piecewise]: description of a disambiguation tag
type and its tag object. -/
structure TagTypeDecl where
  typeName : String
  objectName : String
  param : TagParam
  /-- `explicit T() = default;`: not usable in copy-list-initialization from
  `{}` ([over.match.list]). -/
  explicitDefaultCtor : Bool
  /-- Number of non-static data members. -/
  dataMembers : Nat
  deriving Repr, DecidableEq

/-- [utility.syn], [pair.piecewise]: the four tag types of `<utility>`. -/
def tagTypes : List TagTypeDecl := [
  ⟨"piecewise_construct_t", "piecewise_construct", .none, true, 0⟩,
  ⟨"in_place_t", "in_place", .none, true, 0⟩,
  ⟨"in_place_type_t", "in_place_type", .type, true, 0⟩,
  ⟨"in_place_index_t", "in_place_index", .index, true, 0⟩]

#guard tagTypes.all fun t => t.explicitDefaultCtor && t.dataMembers == 0
#guard tagTypes.all fun t => utilitySynopsis.decls.any (·.name == t.typeName) &&
  utilitySynopsis.decls.any (·.name == t.objectName)

end CppStd.Utilities.Part01
