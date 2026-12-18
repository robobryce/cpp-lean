import CppStd.Declarations.Part02.DeclGeneral

/-!
# [dcl.name]: Type names

A type is named by a `type-id`, `nofun-type-id` or `new-type-id`: a
declaration of an entity of that type whose name is omitted
([dcl.name]/1). The omitted name has a unique location in the abstract
declarator, and the named type is the type of the hypothetical identifier.
-/

namespace CppStd.Declarations.Part02

open CppStd.Grammar

/-! ## Abstract declarators ([dcl.name]/1 grammar) -/

/-- An `abstract-declarator` ([dcl.name]/1). The place where the identifier
would appear is the `.none` leaf (an omitted `noptr-abstract-declarator`); in
an `abstract-pack-declarator` it is the `.pack` leaf, which stands for `...`. -/
inductive AbstractDeclarator where
  /-- The omitted declarator-id. -/
  | none
  /-- `( ptr-abstract-declarator )`. -/
  | paren (a : AbstractDeclarator)
  /-- `( noptr-abstract-declarator opt ) [ constant-expression opt ]`. -/
  | array (a : AbstractDeclarator) (bound : Option Nat)
  /-- `( noptr-abstract-declarator opt ) parameters-and-qualifiers trailing-return-type opt`. -/
  | function (a : AbstractDeclarator) (clause : ParameterClause) (cv : CV) (ref : RefQualifier)
      (noexcept : Bool) (trailing : Option QualType)
  /-- `ptr-operator ( ptr-abstract-declarator opt )`. -/
  | op (p : PtrOperator) (a : AbstractDeclarator)
  /-- `noptr-abstract-declarator parameters-and-qualifiers ...` or `...`: the
  pack expansion of a pack of declarators. -/
  | pack
  deriving Repr, Inhabited

namespace AbstractDeclarator

/-- The places in which the identifier would appear ([dcl.name]/1). -/
def nameLocations : AbstractDeclarator → Nat
  | none => 1
  | pack => 1
  | paren a => a.nameLocations
  | array a _ => a.nameLocations
  | function a .. => a.nameLocations
  | op _ a => a.nameLocations

/-- [dcl.name]/1: it is possible to identify uniquely the location in the
abstract-declarator where the identifier would appear. -/
theorem nameLocations_eq_one (a : AbstractDeclarator) : a.nameLocations = 1 := by
  induction a <;> simp [nameLocations, *]

/-- [dcl.name]/1: put the identifier at the place where it would appear if
the construction were a declarator in a declaration. -/
def insertName (n : String) : AbstractDeclarator → Declarator
  | none => .id n false []
  | pack => .id n true []
  | paren a => .paren (insertName n a)
  | array a b => .array (insertName n a) b []
  | function a c cv ref ne tr => .function (insertName n a) c cv ref ne [] tr
  | op p a => .op p (insertName n a)

/-- Whether the declarator-id is a pack (`...`). -/
def isPack : AbstractDeclarator → Bool
  | pack => true
  | paren a => a.isPack
  | array a _ => a.isPack
  | function a .. => a.isPack
  | op _ a => a.isPack
  | none => false

/-- [dcl.name]/1: the inserted name is the single declarator-id. -/
theorem insertName_ids (n : String) (a : AbstractDeclarator) :
    (insertName n a).ids = [(n, a.isPack)] := by
  induction a <;> simp [insertName, Declarator.ids, isPack, *]

/-- Whether the abstract declarator is the omitted (empty) one. -/
def isNone : AbstractDeclarator → Bool
  | none => true
  | _ => false

/-- [dcl.name]/1 grammar: a `nofun-declarator` is a `ptr-nofun-declarator` or a
`noptr-nofun-declarator parameters-and-qualifiers trailing-return-type`, and
`noptr-nofun-declarator parameters-and-qualifiers` needs a non-empty
`noptr-nofun-declarator` before the parameters. So a function node is a
nofun-declarator only if it has a trailing-return-type or a non-empty
noptr-nofun-declarator inside. -/
def isNofunDeclarator : AbstractDeclarator → Bool
  | function a _ _ _ _ trailing => !isNone a || trailing.isSome
  | paren a => isNofunDeclarator a
  | op _ a => isNofunDeclarator a
  | _ => true

end AbstractDeclarator

/-! ## [dcl.name]/1: the named type -/

/-- [dcl.name]/1: the named type is the same as the type of the hypothetical
identifier. Defined structurally; `typeOf_insertName` shows it agrees with
the type of the corresponding declaration. -/
def abstractTypeOf : AbstractDeclarator → QualType → QualType
  | .none, T => dropCVOnReference T
  | .pack, T => dropCVOnReference T
  | .paren a, T => abstractTypeOf a T
  | .array a b, T => abstractTypeOf a (QualType.mk {} (CppType.array T b))
  | .function a c cv ref ne trailing, T =>
      abstractTypeOf a
        (QualType.mk {} (CppType.function (trailing.getD T) (parameterTypeList c) (c.variadic) cv ref ne))
  | .op (.star cv _) a, T => abstractTypeOf a (QualType.mk cv (CppType.pointer T))
  | .op (.amp _) a, T => abstractTypeOf a (collapse .lvalue T)
  | .op (.ampamp _) a, T => abstractTypeOf a (collapse .rvalue T)
  | .op (.member n cv _) a, T => abstractTypeOf a (QualType.mk cv (CppType.memberPointer n.cls T))

/-- [dcl.name]/1: the type named by an abstract declarator is the type of the
declarator-id of the declarator obtained by inserting the name. -/
theorem typeOf_insertName (n : String) (a : AbstractDeclarator) (T : QualType) :
    typeOf (AbstractDeclarator.insertName n a) T = abstractTypeOf a T := by
  induction a generalizing T with
  | op p a ih => cases p <;> simp [AbstractDeclarator.insertName, typeOf, abstractTypeOf, ih]
  | _ => simp [AbstractDeclarator.insertName, typeOf, abstractTypeOf, *]

/-- A `type-id` (`nofun-type-id`, `new-type-id`): a type-specifier-seq and an
optional abstract declarator. The denoted type is computed by the abstract
declarator. -/
structure TypeId where
  /-- The type denoted by the `type-specifier-seq` ([dcl.type.general]). -/
  spec : QualType
  /-- The optional abstract declarator. -/
  decl : Option AbstractDeclarator
  deriving Repr, Inhabited

/-- The type named by a type-id. -/
def TypeId.denotes (t : TypeId) : QualType :=
  match t.decl with
  | none => t.spec
  | some a => abstractTypeOf a t.spec

/-- A `nofun-type-id` or `new-type-id`: the abstract declarator is a
`nofun-declarator` ([dcl.name]/1). -/
def TypeId.isNofun (t : TypeId) : Bool :=
  t.decl.all AbstractDeclarator.isNofunDeclarator

/-- A `type-id` whose abstract declarator is not a nofun-declarator names a
function type, which only a `type-id` can do. `int *()` and `int ()` are such
type-ids, so they cannot be the operand of `sizeof`. -/
example : ({ spec := .unqual (.fundamental .int), decl := some (.function .none .empty {} none false none) } : TypeId).isNofun = false := by rfl
example : ({ spec := .unqual (.fundamental .int), decl := some (.op (.star {} []) (.function .none .empty {} none false none)) } : TypeId).isNofun = false := by rfl

/-! ## [dcl.name]/1 example -/

namespace Ex


/-- `int *` names pointer to `int`. -/
example : abstractTypeOf (.op (.star {} []) .none) (.unqual (.fundamental .int))
    == typeOf pi (.unqual (.fundamental .int)) := by decide

/-- `int *[3]` names array of 3 pointers to `int`. -/
example :
    abstractTypeOf (.op (.star {} []) (.array .none (some 3))) (.unqual (.fundamental .int)) ==
      typeOf p3 (.unqual (.fundamental .int)) := by decide

/-- `int (*)[3]` names pointer to array of 3 `int`. -/
example :
    abstractTypeOf (.array (.paren (.op (.star {} []) .none)) (some 3)) (.unqual (.fundamental .int)) ==
      typeOf p3i (.unqual (.fundamental .int)) := by decide

/-- `int *()` names function of () returning pointer to `int`. -/
example :
    abstractTypeOf (.op (.star {} []) (.function .none .empty {} none false none)) (.unqual (.fundamental .int)) ==
      typeOf f (.unqual (.fundamental .int)) := by decide

/-- `int (*)(double)` names pointer to a function of (`double`) returning `int`. -/
example :
    abstractTypeOf (.op (.star {} []) (.paren (.function .none (.params [{ type := .unqual (.fundamental .double) }]) {} none false none)))
      (.unqual (.fundamental .int)) ==
      typeOf pf (.unqual (.fundamental .int)) := by decide

/-- The hypothetical identifier of `int (*)[3]` is `p3i`. -/
example :
    AbstractDeclarator.insertName "p3i" (.array (.paren (.op (.star {} []) .none)) (some 3)) = p3i := by
  rfl

/-- The hypothetical identifier of `int *[3]` is `pi`. -/
example :
    AbstractDeclarator.insertName "p" (.op (.star {} []) (.array .none (some 3))) = p3 := by
  rfl

/-- The name location is unique for the example type-ids. -/
example :
    (AbstractDeclarator.array (.paren (.op (.star {} []) .none)) (some 3)).nameLocations = 1 :=
  by decide

/-- `int (*)[3]` (pointer to array) and `int *[3]` (array of pointers) are
distinct types. -/
example :
    (abstractTypeOf (.op (.star {} []) (.array .none (some 3))) (.unqual (.fundamental .int)) ==
      abstractTypeOf (.array (.paren (.op (.star {} []) .none)) (some 3)) (.unqual (.fundamental .int))) = false := by
  decide

end Ex

/-! ## [dcl.name]/2 (note): typedef-names -/

/-- [dcl.name]/2: a type can also be named by a typedef-name introduced by a
typedef declaration or alias-declaration ([dcl.typedef]). The association
between typedef-names and types is kept as a function. -/
abbrev TypedefEnv := String → Option QualType

/-- [dcl.name]/2: the type named by a typedef-name. -/
def typedefNameDenotes (env : TypedefEnv) (n : String) : Option QualType := env n

/-- In the example of [dcl.ref]/1, `A` is a typedef-name for `int&`. -/
example (env : TypedefEnv) (h : env "A" = some (.unqual (.reference .lvalue (.unqual (.fundamental .int))))) :
    typedefNameDenotes env "A" = some (.unqual (.reference .lvalue (.unqual (.fundamental .int)))) := h

/-- The grammar of [dcl.name]/1, from the generated rules. -/
def typeNameGrammar : Grammar :=
  [ rule_declarations_46, rule_declarations_47, rule_declarations_48, rule_declarations_49,
    rule_declarations_50, rule_declarations_51, rule_declarations_52, rule_declarations_53,
    rule_declarations_54, rule_declarations_55, rule_declarations_56 ]

/-- Every rule belongs to [dcl.name]. -/
example : typeNameGrammar.all (·.label == "dcl.name") := by decide

/-- `abstract-declarator` has three alternatives ([dcl.name]/1). -/
example : (typeNameGrammar.find? "abstract-declarator").map (·.alts.length) = some 3 := by decide

end CppStd.Declarations.Part02
