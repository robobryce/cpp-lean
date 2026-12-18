import CppStd.Core
import CppStd.Grammar
import CppStd.Lex.Token
import CppStd.Grammar.Rules

/-!
# [basic.pre] Preamble: names, declarations, entities, variables, local entities
-/

namespace CppStd.Basic.Part01

/-! ## Equality of the core type vocabulary

`CppStd.QualType` and `CppStd.CppType` come without `DecidableEq`; the
declarations of this unit compare names that contain types, so equality is
provided here as scoped instances (active only while this namespace is open). -/

/-- Extend a decision of `y = z` by an equality `x = y` to a decision of `x = z`. -/
def decTrans {x y z : α} (hxy : x = y) : Decidable (y = z) → Decidable (x = z)
  | isTrue h => isTrue (hxy.trans h)
  | isFalse h => isFalse (fun he => h (hxy.symm.trans he))

/-- Lift a decision of `a = b` along an injective function `f` (a constructor). -/
def decEqCast {α β : Type} (f : α → β) (inj : ∀ x y : α, f x = f y → x = y) (a b : α) :
    Decidable (a = b) → Decidable (f a = f b)
  | isTrue h => isTrue (congrArg f h)
  | isFalse h => isFalse (fun he => h (inj a b he))

/-- Equality of `f a = f b` from decidable equality of `a` and `b`, for an
injective `f`. -/
def wrapEq (f : α → β) (inj : ∀ a b : α, f a = f b → a = b) [DecidableEq α] (a b : α) :
    Decidable (f a = f b) := decEqCast f inj a b (decEq a b)

mutual
/-- Decidable equality of types ([basic.types.general]). -/
scoped instance decEqCppType : DecidableEq CppType
  | .fundamental a, .fundamental b => wrapEq CppType.fundamental (fun x y => by intro h; injection h with h') a b
  | .pointer a, .pointer b =>
      decEqCast CppType.pointer (fun x y => by intro h'; injection h' with h1) a b (decEqQualType a b)
  | .reference k a, .reference l b =>
      if h : k = l then
        match h with
        | rfl => decEqCast (CppType.reference k ·) (fun x y => by intro h'; injection h' with h1) a b (decEqQualType a b)
      else isFalse (fun he => h (by injection he with h1))
  | .array a n, .array b m =>
      if hn : n = m then
        match hn with
        | rfl => decEqCast (fun x => CppType.array x n) (fun x y => by intro h'; injection h' with h1) a b (decEqQualType a b)
      else isFalse (fun he => hn (by injection he with h2))
  | .function r p v c q n, .function r' p' v' c' q' n' =>
      if h1 : v = v' then
        if h2 : c = c' then
          if h3 : q = q' then
            if h4 : n = n' then
              match h1, h2, h3, h4 with
              | rfl, rfl, rfl, rfl =>
                (match decEqQualList p p' with
                | isTrue hp =>
                  decTrans (congrArg (fun x => CppType.function r x v c q n) hp)
                    (decEqCast (fun x => CppType.function x p' v c q n)
                      (fun x y => by intro h'; injection h' with h') r r' (decEqQualType r r'))
                | isFalse hp => isFalse (fun he => hp (by injection he with h2)))
            else isFalse (fun he => h4 (by injection he with _ _ _ _ _ h5))
          else isFalse (fun he => h3 (by injection he with _ _ _ _ h5 _))
        else isFalse (fun he => h2 (by injection he with _ _ _ h5 _ _))
      else isFalse (fun he => h1 (by injection he with _ _ h5 _ _ _))
  | .class_ a, .class_ b => wrapEq CppType.class_ (fun x y => by intro h; injection h with h') a b
  | .enum a, .enum b => wrapEq CppType.enum (fun x y => by intro h; injection h with h') a b
  | .memberPointer a t, .memberPointer b u =>
      if h : a = b then
        match h with
        | rfl => decEqCast (CppType.memberPointer a ·) (fun x y => by intro h'; injection h' with h1) t u (decEqQualType t u)
      else isFalse (fun he => h (by injection he with h1))
  | .fundamental _, .pointer _ => isFalse (fun he => nomatch he)
  | .fundamental _, .reference _ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .array _ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .class_ _ => isFalse (fun he => nomatch he)
  | .fundamental _, .enum _ => isFalse (fun he => nomatch he)
  | .fundamental _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .fundamental _ => isFalse (fun he => nomatch he)
  | .pointer _, .reference _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .array _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .pointer _, .class_ _ => isFalse (fun he => nomatch he)
  | .pointer _, .enum _ => isFalse (fun he => nomatch he)
  | .pointer _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .reference _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .reference _ _, .array _ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .reference _ _, .enum _ => isFalse (fun he => nomatch he)
  | .reference _ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .array _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .array _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .array _ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .array _ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .array _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .array _ _, .enum _ => isFalse (fun he => nomatch he)
  | .array _ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .array _ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .enum _ => isFalse (fun he => nomatch he)
  | .function _ _ _ _ _ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .class_ _, .pointer _ => isFalse (fun he => nomatch he)
  | .class_ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .array _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .class_ _, .enum _ => isFalse (fun he => nomatch he)
  | .class_ _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .enum _, .fundamental _ => isFalse (fun he => nomatch he)
  | .enum _, .pointer _ => isFalse (fun he => nomatch he)
  | .enum _, .reference _ _ => isFalse (fun he => nomatch he)
  | .enum _, .array _ _ => isFalse (fun he => nomatch he)
  | .enum _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .enum _, .class_ _ => isFalse (fun he => nomatch he)
  | .enum _, .memberPointer _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .fundamental _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .pointer _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .reference _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .array _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .function _ _ _ _ _ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .class_ _ => isFalse (fun he => nomatch he)
  | .memberPointer _ _, .enum _ => isFalse (fun he => nomatch he)

/-- Decidable equality of cv-qualified types ([basic.type.qualifier]). -/
scoped instance decEqQualType : DecidableEq QualType
  | .mk c t, .mk c' t' =>
      if h : c = c' then
        match h with
        | rfl => decEqCast (QualType.mk c ·) (fun x y => by intro h'; injection h' with h1) t t' (decEqCppType t t')
      else isFalse (fun he => h (by injection he with h1))

/-- Pointwise equality of lists of types. -/
def decEqQualList : (as bs : List QualType) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
      match decEqQualType a b with
      | isTrue h =>
        match h with
        | rfl => decEqCast (fun l => a :: l) (fun x y => by intro h'; injection h' with h1) as bs (decEqQualList as bs)
      | isFalse h => isFalse (fun he => h (by injection he with h1))
  | _ :: _, [] => isFalse (fun he => nomatch he)
  | [], _ :: _ => isFalse (fun he => nomatch he)
end

example : (CppType.fundamental .int = CppType.pointer (CppType.fundamental .void)) ↔ False := by decide
example : QualType.mk CV.c (CppType.fundamental .int) = QualType.mk CV.c (CppType.fundamental .int) := by decide

def decIsTrue {a b : α} (d : Decidable (a = b)) : Bool :=
  match d with | isTrue _ => true | isFalse _ => false

def qt (f : Fundamental) : QualType := QualType.unqual (CppType.fundamental f)

#guard decIsTrue (decEqQualList [qt .int] [qt .int])
#guard !decIsTrue (decEqQualList [QualType.unqual (CppType.fundamental .int)] [QualType.mk CV.c (CppType.fundamental .int)])
#guard decIsTrue (decEqQualList [] [])
#guard !decIsTrue (decEqQualList [] [qt .int])
#guard decIsTrue (decEqCppType (.function (qt .int) [qt .bool] false CV.none none true) (.function (qt .int) [qt .bool] false CV.none none true))
#guard !decIsTrue (decEqCppType (.function (qt .int) [qt .bool] false CV.none none true) (.function (qt .int) [qt .int] false CV.none none true))
#guard decIsTrue (decEqCppType (.array (qt .int) (some 3)) (.array (qt .int) (some 3)))
#guard !decIsTrue (decEqCppType (.array (qt .int) (some 3)) (.array (qt .int) (some 4)))
#guard decIsTrue (decEqCppType (.reference .lvalue (qt .int)) (.reference .lvalue (qt .int)))
#guard !decIsTrue (decEqCppType (.reference .lvalue (qt .int)) (.reference .rvalue (qt .int)))
#guard decIsTrue (decEqCppType (.memberPointer ⟨1⟩ (qt .int)) (.memberPointer ⟨1⟩ (qt .int)))
#guard !decIsTrue (decEqCppType (.memberPointer ⟨1⟩ (qt .int)) (.memberPointer ⟨2⟩ (qt .int)))
#guard !decIsTrue (decEqCppType (.class_ ⟨1⟩) (.enum ⟨1⟩))
#guard decIsTrue (decEqQualType (QualType.mk CV.cv (CppType.fundamental .int)) (QualType.mk CV.cv (CppType.fundamental .int)))
#guard !decIsTrue (decEqQualType (QualType.mk CV.c (CppType.fundamental .int)) (QualType.mk CV.cv (CppType.fundamental .int)))

/-! ## Shared identifiers -/

/-- Identity of a scope in a program (owned by [basic.scope.scope]). -/
abbrev ScopeId := Nat

/-! ## [basic.pre]/3: Names -/

/-- The roles an `identifier` token can play. Only an `ordinary` identifier is
itself a name ([basic.pre]/3). -/
inductive IdentifierUse where
  /-- None of the excluded cases. -/
  | ordinary
  /-- The `identifier` of a `label` [stmt.label] or of a `literal-operator-id`
  [over.literal]. -/
  | ofLabelOrLiteralOperatorId
  /-- An identifier following `goto`, `break` or `continue` in a
  `jump-statement` [stmt.jump.general]. -/
  | jumpTarget
  /-- An identifier in a `module-name` [module.unit]. -/
  | inModuleName
  /-- An `attribute-token` [dcl.attr.grammar]. -/
  | attributeToken
  deriving Repr, DecidableEq, Inhabited

/-- [basic.pre]/3: an `identifier` token is a name unless it falls under one
of the excluded cases. -/
def IdentifierUse.isName : IdentifierUse → Bool
  | .ordinary => true
  | _ => false

/-- The `operator` nonterminal of [over.oper.general]: the operators that an
`operator-function-id` can name. -/
def overloadableOperators : List String :=
  (CppStd.Grammar.rule_overloading_1.alts.filterMap fun
    | [.t s] => some s
    | _ => none)

theorem overloadableOperators_nodup : overloadableOperators.Nodup := by decide

/-- [basic.pre]/3: a *name*. -/
inductive Name where
  /-- An `identifier` token that is not excluded by [basic.pre]/3. -/
  | identifier (spelling : String)
  /-- A `conversion-function-id` [class.conv.fct], formed with its
  `conversion-type-id`. -/
  | conversionFunctionId (conversionType : QualType)
  /-- An `operator-function-id` [over.oper], formed with an operator of
  [over.oper.general]. -/
  | operatorFunctionId (op : String)
  /-- A `literal-operator-id` [over.literal], formed with a literal suffix
  identifier. -/
  | literalOperatorId (suffix : String)
  deriving DecidableEq, BEq, Inhabited

/-- The name of an identifier token with the given use, if it is a name. -/
def Name.ofIdentifier (spelling : String) (use : IdentifierUse) : Option Name :=
  if use.isName then some (.identifier spelling) else none

/-- [basic.pre]/3: an identifier occurrence that is not a name yields no name. -/
theorem ofIdentifier_excluded (s : String) (u : IdentifierUse) (h : ¬u.isName) :
    Name.ofIdentifier s u = none := by
  simp [Name.ofIdentifier, h]

theorem ofIdentifier_ordinary (s : String) :
    Name.ofIdentifier s .ordinary = some (.identifier s) := by
  simp [Name.ofIdentifier, IdentifierUse.isName]

/-- Well-formedness of a name ([basic.pre]/3): an `operator-function-id`
names an `operator`. -/
def Name.wellFormed : Name → Bool
  | .operatorFunctionId op => op ∈ overloadableOperators
  | _ => true

/-- Type equivalence as defined in [temp.over.link] (the relation under which
two `conversion-function-id`s are the same name); supplied by the clause that
owns it. -/
structure TypeEquiv where
  equiv : QualType → QualType → Prop
  refl (t : QualType) : equiv t t
  symm {a b : QualType} : equiv a b → equiv b a
  trans {a b c : QualType} : equiv a b → equiv b c → equiv a c

/-- [basic.pre]/4: two names are *the same*. -/
def SameName (te : TypeEquiv) : Name → Name → Prop
  | .identifier a, .identifier b => a = b
  | .conversionFunctionId a, .conversionFunctionId b => te.equiv a b
  | .operatorFunctionId a, .operatorFunctionId b => a = b
  | .literalOperatorId a, .literalOperatorId b => a = b
  | _, _ => False

namespace SameName

theorem refl (te : TypeEquiv) (n : Name) : SameName te n n := by
  cases n with
  | identifier _ => rfl
  | conversionFunctionId t => exact te.refl t
  | operatorFunctionId _ => rfl
  | literalOperatorId _ => rfl

theorem symm (te : TypeEquiv) {a b : Name} (h : SameName te a b) : SameName te b a := by
  cases a with
  | identifier a =>
    cases b with
    | identifier b => exact Eq.symm h
    | _ => simp [SameName] at h
  | conversionFunctionId a =>
    cases b with
    | conversionFunctionId b => exact te.symm h
    | _ => simp [SameName] at h
  | operatorFunctionId a =>
    cases b with
    | operatorFunctionId b => exact Eq.symm h
    | _ => simp [SameName] at h
  | literalOperatorId a =>
    cases b with
    | literalOperatorId b => exact Eq.symm h
    | _ => simp [SameName] at h

theorem trans (te : TypeEquiv) {a b c : Name} (h₁ : SameName te a b) (h₂ : SameName te b c) :
    SameName te a c := by
  cases a with
  | identifier a =>
    cases b with
    | identifier b =>
      cases c with
      | identifier c => exact Eq.trans h₁ h₂
      | _ => simp [SameName] at h₂
    | _ => simp [SameName] at h₁
  | conversionFunctionId a =>
    cases b with
    | conversionFunctionId b =>
      cases c with
      | conversionFunctionId c => exact te.trans h₁ h₂
      | _ => simp [SameName] at h₂
    | _ => simp [SameName] at h₁
  | operatorFunctionId a =>
    cases b with
    | operatorFunctionId b =>
      cases c with
      | operatorFunctionId c => exact Eq.trans h₁ h₂
      | _ => simp [SameName] at h₂
    | _ => simp [SameName] at h₁
  | literalOperatorId a =>
    cases b with
    | literalOperatorId b =>
      cases c with
      | literalOperatorId c => exact Eq.trans h₁ h₂
      | _ => simp [SameName] at h₂
    | _ => simp [SameName] at h₁

end SameName

/-! ## [basic.pre]/5: Declarations -/

/-- The grammar forms that are declarations ([basic.pre]/5); a declaration
introduces at least one name, and every name is introduced by one of these.
The term *declaration* is not the grammar non-terminal `declaration`
([basic.pre]/5 note). -/
inductive DeclarationForm where
  | nameDeclaration
  | blockDeclaration
  | memberDeclaration
  | initDeclarator
  /-- `identifier` in a structured binding declaration [dcl.struct.bind]. -/
  | structuredBindingIdentifier
  /-- `result-name-introducer` in a postcondition assertion [dcl.contract.res]. -/
  | resultNameIntroducer
  | initCapture
  /-- `condition` with a `declarator` [stmt.pre]. -/
  | conditionWithDeclarator
  | memberDeclarator
  | usingDeclarator
  | parameterDeclaration
  | typeParameter
  | typeTtParameter
  | variableTtParameter
  | conceptTtParameter
  /-- `elaborated-type-specifier` that introduces a name [dcl.type.elab]. -/
  | elaboratedTypeSpecifier
  | classSpecifier
  | enumSpecifier
  | enumeratorDefinition
  | exceptionDeclaration
  /-- Implicit declaration of an injected-class-name [class.pre]. -/
  | injectedClassName
  deriving Repr, DecidableEq, Inhabited

/-- Effects a declaration can have besides introducing names ([basic.pre]/5
note, [basic.def]/1 note). -/
inductive DeclarationEffect where
  | staticAssertion
  | controlsTemplateInstantiation
  | deductionGuide
  | usesAttributes
  /-- An `empty-declaration` [dcl.pre] does nothing. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-! ## [basic.pre]/8: Entities -/

/-- The kinds of entity ([basic.pre]/8). -/
inductive EntityKind where
  | variable | structuredBinding | resultBinding | function | enumerator
  | type | typeAlias | nonStaticDataMember | bitField | template | namespace
  | namespaceAlias | templateParameter | functionParameter | initCapture
  deriving Repr, DecidableEq, Inhabited

/-- An entity: an identity together with its kind and, for an alias, the
entity it names. -/
structure Entity where
  /-- Unique identity of the entity. -/
  id : CppStd.EntityId
  kind : EntityKind
  /-- For a type alias or namespace alias, the entity designated by the
  alias; `none` for every other entity. -/
  aliasOf : Option CppStd.EntityId := none
  deriving Repr, DecidableEq, Inhabited

/-- [basic.pre]/8: the *underlying entity* of an entity is that entity unless
otherwise specified; for an alias it is the aliased entity. -/
def Entity.underlying (e : Entity) : CppStd.EntityId := e.aliasOf.getD e.id

theorem underlying_of_nonAlias (e : Entity) (h : e.aliasOf = none) : e.underlying = e.id := by
  simp [Entity.underlying, h]

/-- Kinds whose names have an underlying entity distinct from themselves
([basic.pre]/8 note). -/
def EntityKind.isAlias : EntityKind → Bool
  | .typeAlias | .namespaceAlias => true
  | _ => false

/-! ## [basic.pre]/7: Variables -/

/-- What an object declaration introduces ([basic.pre]/7 note). -/
inductive ObjectOrReference where
  | object | reference
  deriving Repr, DecidableEq, Inhabited

/-- Facts about an object declaration needed to decide whether it introduces a
variable. -/
structure ObjectDeclarationInfo where
  /-- Whether this is the `parameter-declaration` of a `template-parameter`. -/
  isTemplateParameterDeclaration : Bool
  /-- Whether it declares a non-static member [class.mem.general]. -/
  declaresNonStaticMember : Bool
  /-- Object or reference introduced. -/
  introduced : ObjectOrReference
  deriving Repr, DecidableEq, Inhabited

/-- [basic.pre]/7: a *variable* is introduced by an object declaration that is
not the `parameter-declaration` of a `template-parameter` and does not declare
a non-static member. -/
def ObjectDeclarationInfo.introducesVariable (d : ObjectDeclarationInfo) : Bool :=
  !d.isTemplateParameterDeclaration && !d.declaresNonStaticMember

/-! ## [basic.pre]/9: Local entities -/

/-- Facts about a variable relevant to [basic.pre]/9 and [basic.def.odr]/10. -/
structure VariableFacts where
  duration : StorageDuration
  /-- Whether the variable is a reference. -/
  isReference : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [basic.pre]/9: a *local entity*. -/
inductive LocalEntity where
  /-- A variable with automatic storage duration [basic.stc.auto]. -/
  | automaticVariable (v : CppStd.EntityId)
  /-- A structured binding [dcl.struct.bind] whose corresponding variable has
  automatic storage duration. -/
  | structuredBinding (sb : CppStd.EntityId) (correspondingVariable : CppStd.EntityId)
  /-- A result binding [dcl.contract.res]. -/
  | resultBinding (r : CppStd.EntityId)
  /-- The `*this` object [expr.prim.this]. -/
  | thisObject
  deriving Repr, DecidableEq, Inhabited

/-- Whether a variable with these facts is a local entity (as a variable). -/
def VariableFacts.isLocalVariable (f : VariableFacts) : Bool := f.duration == .automatic

/-- Whether a structured binding whose corresponding variable has these facts
is a local entity. -/
def VariableFacts.makesStructuredBindingLocal (f : VariableFacts) : Bool := f.isLocalVariable

def LocalEntity.isThis : LocalEntity → Bool
  | .thisObject => true
  | _ => false

/-! ## [basic.pre]/10: Names in more than one translation unit -/

/-- A use of a name in one translation unit ([basic.pre]/10). -/
structure NameUse where
  tu : Nat
  name : Name
  entity : CppStd.EntityId
  linkage : Linkage
  deriving Inhabited

/-- The rules of [basic.link] (owned by [basic.link], not by this unit):
whether a name with the first linkage, used in one translation unit, can refer
to the same entity as the name with the second linkage used in another
translation unit. -/
structure LinkageRules where
  mayReferToSameEntity : Linkage → Linkage → Prop

/-- [basic.pre]/10: a name used in more than one translation unit can
potentially refer to the same entity in these translation units, depending on
the linkage of the name specified in each translation unit. -/
def potentiallySameEntity (te : TypeEquiv) (R : LinkageRules) (u₁ u₂ : NameUse) : Prop :=
  u₁.tu ≠ u₂.tu ∧ SameName te u₁.name u₂.name ∧
    R.mayReferToSameEntity u₁.linkage u₂.linkage

end CppStd.Basic.Part01
