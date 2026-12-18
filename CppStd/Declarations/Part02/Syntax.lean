import CppStd.Core
import CppStd.Grammar
import CppStd.Declarations.Part02.TypeEq

/-!
# Syntactic vocabulary of [dcl.decl], [dcl.fct]

Declarators ([dcl.decl.general]/7), parameter-declaration-clauses ([dcl.fct]/2)
and the type a declarator denotes ([dcl.meaning.general]/5–8, [dcl.ptr],
[dcl.ref], [dcl.mptr], [dcl.array], [dcl.fct]/1). Every subclause module of
this unit builds on the types declared here.

A declarator is read as a *type transformer*: in a declaration `T D`, each
node of `D` replaces the type `T` by a modified type and hands the result to
the declarator nested inside it ([dcl.meaning.general]/5–8).
-/

namespace CppStd.Declarations.Part02

instance : Repr (Option QualType) where
  reprPrec q _ :=
    match q with
    | none => "none"
    | some t => "some (" ++ toString (repr t) ++ ")"

/-! ## `attribute-specifier-seq` ([dcl.attr.grammar]) -/

/-- An `attribute-specifier-seq`, represented by the names of the attributes
it contains. Their meaning is owned by [dcl.attr]. -/
abbrev AttrSeq := List String

/-! ## Names -/

/-- A `nested-name-specifier` ([expr.prim.id.qual]): the names it contains,
outermost first, and the class it designates. -/
structure NestedNameSpecifier where
  /-- Component names, outermost first. -/
  names : List String
  /-- The class the specifier designates. -/
  cls : EntityId
  deriving Repr, DecidableEq, Inhabited

/-- `constraint-expression` ([temp.pre]/1): a logical disjunction of atomic
constraints. The atomic constraints are kept abstract (their text). -/
inductive ConstraintExpression where
  /-- An atomic constraint. -/
  | atom (text : String)
  /-- `constraint-logical-or-expression`: disjunction. -/
  | or (l r : ConstraintExpression)
  deriving Repr, DecidableEq, Inhabited

/-- `constraint-logical-or-expression` ([temp.pre]) up to associativity: a
non-empty list of atomic constraints. -/
abbrev ConstraintLogicalOr := List String

/-- [dcl.decl.general]/5: a trailing `requires-clause` introduces the
constraint-expression obtained by interpreting its
`constraint-logical-or-expression` as a constraint-expression. -/
def RequiresClause.introduces (cs : ConstraintLogicalOr) : ConstraintExpression :=
  match cs with
  | [] => .atom ""
  | [a] => .atom a
  | a :: rest => .or (.atom a) (introduces rest)

/-! ## `initializer-clause` ([dcl.init.general]) -/

/-- An expression that an `initializer-clause` may denote, kept as abstract as
the examples of [dcl.fct.default] need: an integer literal, a named object, or
a function call. Evaluation of expressions is owned by [expr]; this is the
fragment needed to state the value of a default argument. -/
inductive InitExpr where
  /-- Integer literal. -/
  | intLit (v : Int)
  /-- Id-expression naming an object. -/
  | id (name : String)
  /-- Call expression whose arguments are all id-expressions. -/
  | call (fn : String) (args : List String)
  deriving Repr, DecidableEq, Inhabited

/-- Summary of an `initializer-clause` ([dcl.init.general]/1), used as a
default argument ([dcl.fct.default]). The clause itself is owned by
[dcl.init]; what [dcl.decl] and [dcl.fct.default] constrain about it is which
names it uses and how. -/
structure InitializerClause where
  /-- Names used as potentially evaluated expressions. -/
  evaluatedNames : List String
  /-- Names appearing only in unevaluated operands ([term.unevaluated.operand]). -/
  unevaluatedNames : List String
  /-- Whether `this` appears. -/
  mentionsThis : Bool
  /-- Non-static data members designated *directly*, i.e. not as the
  id-expression of a class-member-access, not to form a pointer to member,
  and not as the operand of a reflection. -/
  bareNonStaticMembers : List String
  /-- Immediate invocations ([expr.const.imm]) that are potentially evaluated. -/
  immediateInvocations : List String
  /-- The expression the clause denotes, when an example fixes it (`= 3`,
  `= f(a)`). -/
  value : Option InitExpr := none
  deriving Repr, DecidableEq, Inhabited

namespace InitializerClause

/-- A clause with no names at all. -/
def empty : InitializerClause :=
  { evaluatedNames := [], unevaluatedNames := [], mentionsThis := false, bareNonStaticMembers := [], immediateInvocations := [] }

end InitializerClause

/-! ## `parameter-declaration-clause` ([dcl.fct]/2) -/

/-- A `placeholder-type-specifier` ([dcl.spec.auto.general]) occurring in the
`decl-specifier-seq` of a parameter-declaration. -/
inductive PlaceholderTypeSpecifier where
  /-- `auto` -/
  | auto
  /-- `type-constraint auto`; the constraint is kept abstract. -/
  | constrainedAuto (constraint : String)
  /-- `decltype(auto)` (possibly constrained). -/
  | decltypeAuto (constraint : Option String)
  deriving Repr, DecidableEq, Inhabited

/-- One `parameter-declaration`. Its type is the type determined by its
`decl-specifier-seq` and `declarator` ([dcl.meaning.general]/5); a parameter
with an omitted declarator has an `abstract-declarator` instead. -/
structure Parameter where
  /-- Declared type, before the adjustment of [dcl.fct]/5. -/
  type : QualType
  /-- Parameter name, if given ([dcl.fct]/20). -/
  name : Option String := none
  /-- The `declarator-id` or `abstract-declarator` contains `...`
  ([dcl.fct]/26): a function parameter pack. -/
  pack : Bool := false
  /-- Default argument ([dcl.fct.default]/1). -/
  default : Option InitializerClause := none
  /-- `explicit-object-parameter-declaration` ([dcl.fct]/7). -/
  isThis : Bool := false
  /-- Placeholder in the type specifiers ([dcl.fct]/23). -/
  placeholder : Option PlaceholderTypeSpecifier := none
  deriving Repr, Inhabited

/-- `parameter-declaration-clause` ([dcl.fct]/2 grammar). -/
inductive ParameterClause where
  /-- Empty: `( )`. -/
  | empty
  /-- `( ... )`. -/
  | ellipsisOnly
  /-- `( parameter-declaration-list )`. -/
  | params (ps : List Parameter)
  /-- `( parameter-declaration-list ... )`; `deprecated` records that no comma
  precedes the ellipsis ([dcl.fct]/4, [depr.ellipsis.comma]). -/
  | paramsEllipsis (ps : List Parameter) (deprecated : Bool)
  deriving Repr, Inhabited

namespace ParameterClause

/-- The declared parameters, in order (pack expansions not expanded). -/
def parameters : ParameterClause → List Parameter
  | empty | ellipsisOnly => []
  | params ps | paramsEllipsis ps _ => ps

/-- Ends with an ellipsis. -/
def hasEllipsis : ParameterClause → Bool
  | ellipsisOnly | paramsEllipsis .. => true
  | _ => false

/-- [dcl.fct]/1: the parameter-type-list has an ellipsis (or the function has
a function parameter pack) — "variadic". -/
def variadic (c : ParameterClause) : Bool :=
  c.hasEllipsis || c.parameters.any (·.pack)

end ParameterClause

/-! ## `ptr-operator` ([dcl.decl.general]/7) -/

/-- `ptr-operator` ([dcl.decl.general]/7): `* cv`, `&`, `&&`, or
`nested-name-specifier * cv`. -/
inductive PtrOperator where
  /-- `*` attributes cv-qualifier-seq -/
  | star (cv : CV) (attrs : AttrSeq)
  /-- `&` attributes -/
  | amp (attrs : AttrSeq)
  /-- `&&` attributes -/
  | ampamp (attrs : AttrSeq)
  /-- `nested-name-specifier *` attributes cv-qualifier-seq -/
  | member (nested : NestedNameSpecifier) (cv : CV) (attrs : AttrSeq)
  deriving Repr, DecidableEq, Inhabited

namespace PtrOperator

/-- [dcl.mptr]/1: the component names of a ptr-operator are those of its
`nested-name-specifier`, if any. -/
def componentNames : PtrOperator → List String
  | star .. | amp .. | ampamp .. => []
  | member n _ _ => n.names

/-- Whether the operator declares a pointer (to object, function or member). -/
def isPointer : PtrOperator → Bool
  | star .. | member .. => true
  | _ => false

/-- Whether the operator declares a reference. -/
def isReference : PtrOperator → Bool
  | amp .. | ampamp .. => true
  | _ => false

/-- The attribute-specifier-seq of the ptr-operator. -/
def attrs : PtrOperator → AttrSeq
  | star _ a | amp a | ampamp a | member _ _ a => a

end PtrOperator

/-! ## Declarators ([dcl.decl.general]/7) -/

/-- A `declarator` ([dcl.decl.general]/7), abstracting from attributes as
follows: every optional `attribute-specifier-seq` is kept. The grammar's split
between `declarator` with and without a `trailing-return-type` is recorded as
`trailing : Option QualType` on the function node. -/
inductive Declarator where
  /-- `declarator-id attribute-specifier-seq opt`: the identifier (and
  whether the declarator-id begins with `...`). -/
  | id (name : String) (pack : Bool) (attrs : AttrSeq)
  /-- `( D )`: parentheses do not alter the type ([dcl.meaning.general]/8). -/
  | paren (d : Declarator)
  /-- `D1 [ constant-expression opt ] attribute-specifier-seq opt`. -/
  | array (d : Declarator) (bound : Option Nat) (attrs : AttrSeq)
  /-- `D1 parameters-and-qualifiers trailing-return-type opt`. -/
  | function (d : Declarator) (clause : ParameterClause) (cv : CV) (ref : RefQualifier)
      (noexcept : Bool) (attrs : AttrSeq) (trailing : Option QualType)
  /-- `ptr-operator D1`. -/
  | op (p : PtrOperator) (d : Declarator)
  deriving Repr, Inhabited

namespace Declarator

/-- The outermost ptr-operator of a declarator, if any. -/
def ptrOperator? : Declarator → Option PtrOperator
  | op p _ => some p
  | _ => none

/-- The declarator-ids of a declarator, in order of appearance. -/
def ids : Declarator → List (String × Bool)
  | id n p _ => [(n, p)]
  | paren d | array d _ _ | op _ d => d.ids
  | function d .. => d.ids

/-- The name of the single entity declared, if named ([dcl.decl.general]/2). -/
def name? (d : Declarator) : Option String := (d.ids.map fun p => p.1).head?

/-- [dcl.meaning.general]/1: a declarator contains exactly one declarator-id. -/
theorem ids_length (d : Declarator) : d.ids.length = 1 := by
  induction d <;> simp [ids, *]

/-- Whether the declarator-id begins with `...` ([dcl.fct]/26). -/
def isPack (d : Declarator) : Bool := (d.ids.map fun p => p.2).getD 0 false

/-- Attribute sequences appearing in the declarator. -/
def attrSeqs : Declarator → List AttrSeq
  | id _ _ a => [a]
  | paren d => d.attrSeqs
  | array d _ a => a :: d.attrSeqs
  | function d _ _ _ _ a _ => a :: d.attrSeqs
  | op p d => p.attrs :: d.attrSeqs

end Declarator

/-! ## The type denoted by a declarator ([dcl.meaning.general]/5–8) -/

/-- Drop cv-qualifiers when the type they qualify is a reference
([dcl.ref]/1: cv-qualified references are ill-formed; those introduced
through a typedef-name or decltype-specifier are ignored). -/
def dropCVOnReference (T : QualType) : QualType :=
  if T.ty.isReference then T.removeCV else T

/-- Reference collapsing ([dcl.ref]/7): creating "k reference to cv TR" where
`TR` is itself a reference. -/
def collapse (k : RefKind) (TR : QualType) : QualType :=
  dropCVOnReference
    (match k, TR.ty with
      | .lvalue, .reference _ T => QualType.mk {} (CppType.reference .lvalue T)
      | .rvalue, .reference .lvalue T => QualType.mk {} (CppType.reference .lvalue T)
      | .rvalue, .reference .rvalue _ => TR
      | _, _ => QualType.mk {} (CppType.reference k TR))

/-- [dcl.fct]/5: the adjustment applied to a parameter's type when forming the
function type: "array of T" and "function of T" become "pointer to T", then
top-level cv-qualifiers are deleted. -/
def adjustParamType (q : QualType) : QualType :=
  (match q.ty with
    | .array elem _ => QualType.mk q.cv (CppType.pointer elem)
    | .function ret ps v cv ref ne => QualType.mk q.cv (CppType.pointer (CppType.function ret ps v cv ref ne))
    | t => QualType.mk q.cv t).removeCV

/-- The `parameter-type-list` ([dcl.fct]/5) of a parameter-declaration-clause. -/
def parameterTypeList (c : ParameterClause) : List QualType :=
  c.parameters.map (fun p => adjustParamType p.type)

/-- [dcl.meaning.general]/5–8, [dcl.ptr]/1, [dcl.ref]/1, [dcl.mptr]/2,
[dcl.array]/1–2, [dcl.fct]/1: in a declaration `T D`, the type of the
declared entity. Each node of `D` transforms `T` and the result is handed to
the nested declarator. -/
def typeOf : Declarator → QualType → QualType
  | .id _ _ _, T => dropCVOnReference T
  | .paren d, T => typeOf d T
  | .array d b _, T => typeOf d (QualType.mk {} (CppType.array T b))
  | .function d c cv ref ne _ trailing, T =>
      typeOf d (QualType.mk {} (CppType.function (trailing.getD T) (parameterTypeList c) (c.variadic) cv ref ne))
  | .op (.star cv _) d, T => typeOf d (QualType.mk cv (CppType.pointer T))
  | .op (.amp _) d, T => typeOf d (collapse .lvalue T)
  | .op (.ampamp _) d, T => typeOf d (collapse .rvalue T)
  | .op (.member n cv _) d, T => typeOf d (QualType.mk cv (CppType.memberPointer n.cls T))

/-! ## Examples of [dcl.name]/1 used as checks -/

/-- Entity ids for the examples. -/
def X : EntityId := ⟨1⟩
def Y : EntityId := ⟨2⟩

namespace Ex

/-- `int *pi` : pointer to `int`. -/
def pi : Declarator := .op (.star {} []) (.id "pi" false [])
/-- `int *p[3]` : array of 3 pointers to `int`. -/
def p3 : Declarator := .op (.star {} []) (.array (.id "p" false []) (some 3) [])
/-- `int (*p3i)[3]` : pointer to array of 3 `int`. -/
def p3i : Declarator := .array (.paren (.op (.star {} []) (.id "p3i" false []))) (some 3) []
/-- `int *f()` : function of () returning pointer to `int`. -/
def f : Declarator := .op (.star {} []) (.function (.id "f" false []) .empty {} none false [] none)
/-- `int (*pf)(double)` : pointer to function of (double) returning `int`. -/
def pf : Declarator :=
  .op (.star {} []) (.paren (.function (.id "pf" false []) (.params [{ type := .unqual (.fundamental .double) }]) {} none false [] none))

end Ex

end CppStd.Declarations.Part02
