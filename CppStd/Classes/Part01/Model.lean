import CppStd.Core

/-!
# Shared model for clause [class] (unit classes-01)

The unit covers [class.pre] through [class.dtor]. This file fixes the
vocabulary used by all helper modules: the syntactic forms of [class.pre]
and [class.mem.general], and an abstract description of a class (its
"shape") together with a snapshot of the properties of each class-type
subobject ("facts"), on which the rules of [class.prop], [special],
[class.default.ctor], [class.copy.ctor], [class.copy.assign] and
[class.dtor] are stated as executable definitions.
-/

namespace CppStd.Classes.Part01

/-! ## Instances missing from `CppStd.Core`

`CppType`/`QualType` carry no `DecidableEq`; this unit needs to decide
equality of types, so the instance is supplied here (by structural recursion).
-/

namespace CppStd
/-- Lifts a decision along a unary constructor. -/
def decLift {α β : Type} (f : α → β) (inj : ∀ a b, f a = f b → a = b) (a b : α)
    (h : Decidable (a = b)) : Decidable (f a = f b) :=
  match h with
  | isTrue h' => isTrue (by cases h'; rfl)
  | isFalse h' => isFalse (fun hc => h' (inj a b hc))

/-- Lifts two decisions along a binary constructor. -/
def decLift2 {α β γ : Type} (f : α → β → γ) (inj : ∀ a b c d, f a b = f c d → a = c ∧ b = d)
    (a c : α) (b d : β) (h₁ : Decidable (a = c)) (h₂ : Decidable (b = d)) :
    Decidable (f a b = f c d) :=
  match h₁, h₂ with
  | isTrue h₁', isTrue h₂' => isTrue (by cases h₁'; cases h₂'; rfl)
  | _, isFalse h₂' => isFalse (fun hc => h₂' (inj a b c d hc).2)
  | isFalse h₁', _ => isFalse (fun hc => h₁' (inj a b c d hc).1)

/-- Conjunction of two decisions. -/
def decPair {p q : Prop} (h₁ : Decidable p) (h₂ : Decidable q) : Decidable (p ∧ q) :=
  match h₁, h₂ with
  | isTrue h₁', isTrue h₂' => isTrue ⟨h₁', h₂'⟩
  | isFalse h₁', _ => isFalse (fun hc => h₁' hc.1)
  | _, isFalse h₂' => isFalse (fun hc => h₂' hc.2)

/-- Decision along the six-ary constructor `CppType.function`. -/
def decFun (r p v c q n r' p' v' c' q' n')
    (d₁ : Decidable (r = r')) (d₂ : Decidable (p = p')) (d₃ : Decidable (v = v'))
    (d₄ : Decidable (c = c')) (d₅ : Decidable (q = q')) (d₆ : Decidable (n = n')) :
    Decidable (CppType.function r p v c q n = CppType.function r' p' v' c' q' n') :=
  let d : Decidable (r = r' ∧ p = p' ∧ v = v' ∧ c = c' ∧ q = q' ∧ n = n') :=
    decPair d₁ (decPair d₂ (decPair d₃ (decPair d₄ (decPair d₅ d₆))))
  match d with
  | isTrue h =>
      match h with
      | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => isTrue (by simp only [h₁, h₂, h₃, h₄, h₅, h₆])
  | isFalse h =>
      isFalse (fun hc => h (by injection hc with e₁ e₂ e₃ e₄ e₅ e₆; exact ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩))

mutual
/-- Decidable equality of types, by structural recursion. -/
def decEqType : (a b : CppType) → Decidable (a = b)
  | .fundamental a, .fundamental b => decLift CppType.fundamental (fun _ _ h => by injection h) a b (decEq a b)
  | .pointer a, .pointer b => decLift CppType.pointer (fun _ _ h => by injection h) a b (decEqQual a b)
  | .reference k a, .reference k' b' =>
      decLift2 CppType.reference (fun _ _ _ _ h => by injection h with e₁ e₂; exact ⟨e₁, e₂⟩) k k' a b' (decEq k k') (decEqQual a b')
  | .array a n, .array b m =>
      decLift2 (fun q n => CppType.array q n) (fun _ _ _ _ h => by injection h with e₁ e₂; exact ⟨e₁, e₂⟩) a b n m (decEqQual a b) (decEq n m)
  | .function r p v c q n, .function r' p' v' c' q' n' =>
      decFun r p v c q n r' p' v' c' q' n' (decEqQual r r') (decEqQualList p p') (decEq v v')
        (decEq c c') (decEq q q') (decEq n n')
  | .class_ a, .class_ b => decLift CppType.class_ (fun _ _ h => by injection h) a b (decEq a b)
  | .enum a, .enum b => decLift CppType.enum (fun _ _ h => by injection h) a b (decEq a b)
  | .memberPointer c m, .memberPointer c' m' =>
      decLift2 CppType.memberPointer (fun _ _ _ _ h => by injection h with e₁ e₂; exact ⟨e₁, e₂⟩) c c' m m' (decEq c c') (decEqQual m m')
  | .fundamental _, .pointer _ => isFalse (fun hc => by cases hc)
  | .pointer _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .fundamental _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .fundamental _, .array _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .fundamental _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .fundamental _, .class_ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .fundamental _, .enum _ => isFalse (fun hc => by cases hc)
  | .enum _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .fundamental _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .fundamental _ => isFalse (fun hc => by cases hc)
  | .pointer _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .pointer _ => isFalse (fun hc => by cases hc)
  | .pointer _, .array _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .pointer _ => isFalse (fun hc => by cases hc)
  | .pointer _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .pointer _ => isFalse (fun hc => by cases hc)
  | .pointer _, .class_ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .pointer _ => isFalse (fun hc => by cases hc)
  | .pointer _, .enum _ => isFalse (fun hc => by cases hc)
  | .enum _, .pointer _ => isFalse (fun hc => by cases hc)
  | .pointer _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .pointer _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .array _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .class_ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .enum _ => isFalse (fun hc => by cases hc)
  | .enum _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .reference _ _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .reference _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .array _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .class_ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .array _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .enum _ => isFalse (fun hc => by cases hc)
  | .enum _, .array _ _ => isFalse (fun hc => by cases hc)
  | .array _ _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .array _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .class_ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .enum _ => isFalse (fun hc => by cases hc)
  | .enum _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .function _ _ _ _ _ _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .function _ _ _ _ _ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .enum _ => isFalse (fun hc => by cases hc)
  | .enum _, .class_ _ => isFalse (fun hc => by cases hc)
  | .class_ _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .class_ _ => isFalse (fun hc => by cases hc)
  | .enum _, .memberPointer _ _ => isFalse (fun hc => by cases hc)
  | .memberPointer _ _, .enum _ => isFalse (fun hc => by cases hc)
/-- Decidable equality of qualified types. -/
def decEqQual : (a b : QualType) → Decidable (a = b)
  | .mk c t, .mk c' t' => decLift2 QualType.mk (fun _ _ _ _ h => by injection h with e₁ e₂; exact ⟨e₁, e₂⟩) c c' t t' (decEq c c') (decEqType t t')
/-- Decidable equality of parameter-type-lists. -/
def decEqQualList : (a b : List QualType) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys => decLift2 List.cons (fun _ _ _ _ h => by injection h with e₁ e₂; exact ⟨e₁, e₂⟩) x y xs ys (decEqQual x y) (decEqQualList xs ys)
  | _ :: _, [] => isFalse (fun hc => by cases hc)
  | [], _ :: _ => isFalse (fun hc => by cases hc)
/-- A structural `Repr` for `CppType` (absent from `CppStd.Core`). -/
def reprType : CppType → Std.Format
  | .fundamental f => "fundamental " ++ repr f
  | .pointer q => "pointer (" ++ reprQual q ++ ")"
  | .reference k q => "reference " ++ repr k ++ " (" ++ reprQual q ++ ")"
  | .array q n => "array (" ++ reprQual q ++ ") " ++ repr n
  | .function r p _ _ _ _ => "function (" ++ reprQual r ++ ") " ++ reprQualList p
  | .class_ id => "class " ++ repr id
  | .enum id => "enum " ++ repr id
  | .memberPointer c m => "memberPointer " ++ repr c ++ " (" ++ reprQual m ++ ")"
def reprQual : QualType → Std.Format
  | .mk c t => "(" ++ repr c ++ " " ++ reprType t ++ ")"
def reprQualList : List QualType → Std.Format
  | [] => "[]" | q :: qs => reprQual q ++ " :: " ++ reprQualList qs
end

instance : DecidableEq CppType := decEqType
instance : DecidableEq QualType := decEqQual
instance : Repr CppType := ⟨fun t _ => reprType t⟩
instance : Repr QualType := ⟨fun q _ => reprQual q⟩
end CppStd

/-! ## Access ([class.access]) and class keys -/

/-- Access level of a member ([class.access.spec]). -/
inductive Access where
  | publicAccess | protectedAccess | privateAccess
    deriving DecidableEq, Repr, Inhabited, Ord

/-! ## Grammar of [class.pre] -/

/-- `class-key` ([class.pre]/1). -/
inductive ClassKey where
  | struct | class_ | union
    deriving DecidableEq, Repr, Inhabited

namespace ClassKey
/-- [class.pre]/4: the class-key determines whether the class is a union. -/
def isUnion : ClassKey → Bool | .union => true | _ => false
/-- [class.pre]/4, [class.access.base]: default access of members and base
classes is public for `struct`, private for `class` and `union`. -/
def defaultAccess : ClassKey → Access
  | .struct => .publicAccess
  | _ => .privateAccess
end ClassKey

/-- `class-name` ([class.pre]/1): an `identifier` or a
`simple-template-id`. -/
inductive ClassName where
  | identifier (name : String)
  | simpleTemplateId (templateName : String) (args : List String)
    deriving DecidableEq, Repr, Inhabited

/-- [class.pre]/2: the component name of a class-name; for a
`simple-template-id` it is the template-name. -/
def ClassName.component : ClassName → String
  | .identifier n => n
  | .simpleTemplateId n _ => n

/-- [class.pre]/1: a class-name is a template-id, so the declaration is an
explicit specialization or a template specialization ([temp.expl.spec]). -/
def ClassName.isTemplateId : ClassName → Bool
  | .simpleTemplateId _ _ => true | _ => false

/-- Phases of a class declaration ([class.pre]/2, [class.mem.general]/11). -/
inductive ClassPhase where
  /-- Declared (by an elaborated-type-specifier or before the closing brace). -/
  | declared
  /-- The closing brace of the class-specifier has been seen. -/
  | defined
  deriving DecidableEq, Repr, Inhabited

/-- `class-property-specifier` ([class.pre]/1). -/
inductive ClassProperty where
  | final
    deriving DecidableEq, Repr, Inhabited

/-- One `base-specifier` of a `base-clause` ([class.derived]); the draft
defines the base clause elsewhere, this is the part [class.pre] needs. -/
structure BaseSpecifier where
  /-- `class-or-decltype` naming the base. -/
  name : ClassName
  /-- Declared `virtual`. -/
  virtual : Bool := false
  /-- Explicit access specifier, if any. -/
  access : Option Access := none
  deriving DecidableEq, Repr, Inhabited

/-- `class-head` ([class.pre]/1). -/
structure ClassHead where
  key : ClassKey
  /-- Optional `attribute-specifier-seq` ([dcl.attr.grammar]). -/
  attrs : List String := []
  /-- `class-head-name`: optional `nested-name-specifier` and class-name. -/
  nestedNameSpecifier : Option String := none
  /-- `none` for an unnamed class ([class.pre]/1). -/
  name : Option ClassName := none
  properties : List ClassProperty := []
  /-- Optional `base-clause`. -/
  bases : List BaseSpecifier := []
  deriving DecidableEq, Repr, Inhabited

/-! ## Grammar of [class.mem.general] -/

/-- `virt-specifier` ([class.mem.general]/1). -/
inductive VirtSpecifier where
  | override | final
    deriving DecidableEq, Repr, Inhabited

/-- Part of `decl-specifier-seq` ([dcl.spec]) that [class.mem.general]
constrains. -/
inductive DeclSpec where
  /-- A `type-specifier` that is not a cv-qualifier. -/
  | typeSpec (ty : CppType)
  | cv (q : CV)
  | static | extern | threadLocal | inline | constexpr | consteval
  | virtual | explicit_ | friend
    deriving DecidableEq, Repr, Inhabited

/-- A `declarator-id` together with the type it denotes ([dcl.meaning.general]). -/
structure Declarator where
  /-- `none` for an unnamed bit-field ([class.bit]). -/
  name : Option String
  /-- Type of the declared entity. -/
  ty : CppType
  /-- `true` if declared `static`. -/
  isStatic : Bool := false
  /-- Access under which the entity is declared ([class.access.spec]). -/
  access : Access := Access.privateAccess
  /-- `no_unique_address` attribute present ([dcl.attr.nouniqueaddr]). -/
  noUniqueAddress : Bool := false
  /-- Alignment of an `alignas` ([dcl.align]) if present. -/
  alignment : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- `member-declarator` ([class.mem.general]/1):
`declarator virt-specifier-seq_opt function-contract-specifier-seq_opt pure-specifier_opt`,
`declarator requires-clause function-contract-specifier-seq_opt`, or
`declarator brace-or-equal-initializer`; the bit-field alternative is the
fourth, `identifier_opt attribute-specifier-seq_opt : constant-expression
brace-or-equal-initializer_opt`. -/
structure MemberDeclarator where
  declarator : Declarator
  /-- `virt-specifier-seq`. -/
  virtSpecifiers : List VirtSpecifier := []
  /-- `function-contract-specifier-seq` ([dcl.contract.func]) present. -/
  hasFunctionContracts : Bool := false
  /-- `requires-clause` present. -/
  hasRequiresClause : Bool := false
  /-- A `pure-specifier` `= 0`. -/
  pure : Bool := false
  /-- A `brace-or-equal-initializer`. -/
  initializer : Option String := none
  /-- Bit-field width `: constant-expression`. -/
  bitFieldWidth : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a `member-declaration` ([class.mem.general]/1) as far as
[class.mem.general]/4 (which declarations declare members) is concerned. -/
inductive MemberDeclaration where
  /-- `attribute-specifier-seq_opt decl-specifier-seq_opt member-declarator-list_opt ;` -/
  | simple (attrs : List String) (declSpecs : List DeclSpec) (declarators : Option (List MemberDeclarator))
  /-- `function-definition`. -/
  | functionDefinition (attrs : List String) (declarator : Declarator) (isFriend : Bool := false)
  /-- `friend-type-declaration`: `friend friend-type-specifier-list ;`. -/
  | friendType (types : List String)
  /-- `using-declaration` ([namespace.udecl]). -/
  | usingDeclaration (names : List String)
  /-- `using-enum-declaration`. -/
  | usingEnum (names : List String)
  | staticAssert
  | constevalBlock
  /-- `template-declaration` whose declaration is `inner`. -/
  | template (inner : MemberDeclaration)
  /-- `explicit-specialization` whose declaration is `inner`. -/
  | explicitSpecialization (inner : MemberDeclaration)
  /-- `deduction-guide` ([temp.deduct.guide]). -/
  | deductionGuide
  /-- `alias-declaration`. -/
  | aliasDeclaration (name : String)
  /-- `enum-declaration without an enumerator-list` ([dcl.enum]). -/
  | fwdEnum (name : String)
  | emptyDeclaration
    deriving DecidableEq, Repr, Inhabited

/-- One item of a `member-specification`: a member-declaration or an
`access-specifier :`. -/
inductive MemberSpecification where
  | decl (d : MemberDeclaration)
  | accessSpecifier (a : Access)
    deriving DecidableEq, Repr, Inhabited

/-- All member-declarations of a member-specification, in order. -/
def MemberSpecification.declarations : List MemberSpecification → List MemberDeclaration
  | [] => []
  | .decl d :: rest => d :: declarations rest
  | .accessSpecifier _ :: rest => declarations rest

/-- `class-specifier` ([class.pre]/1): class-head, `{`, optional
member-specification, `}`. -/
structure ClassSpecifier where
  head : ClassHead
  /-- [class.mem.general]/1 `member-specification`. -/
  members : List MemberDeclaration := []
  deriving DecidableEq, Repr, Inhabited

/-! ## The shape of a class -/

/-- Kinds of special member functions ([special]/1). -/
inductive SpecialKind where
  | defaultCtor | copyCtor | moveCtor | copyAssign | moveAssign | dtor
    deriving DecidableEq, Repr, Inhabited

/-- A constraint ([temp.constr]) is modelled as the set of atomic
constraints it comprises; `moreConstrained` is then strict inclusion. -/
abbrev Constraint := List Nat

/-- [temp.constr.order]: `c₁` subsumes `c₂` if `c₁`'s atoms include `c₂`'s. -/
def Constraint.subsumes (c₁ c₂ : Constraint) : Bool := c₂.all (· ∈ c₁)

/-- [temp.constr.order]: strictly more constrained. -/
def Constraint.moreConstrained (c₁ c₂ : Constraint) : Bool :=
  c₁.subsumes c₂ && !c₂.subsumes c₁

/-- Whether a constraint is satisfied under a set of satisfied atoms. -/
def Constraint.satisfied (atoms : List Nat) (c : Constraint) : Bool := c.all (· ∈ atoms)

/-- Kind of the (first) parameter of a special member function, as far as
[class.copy.ctor]/1–2 and [class.copy.assign]/1,3 need it. -/
inductive ParamKind where
  /-- By value (`M`). -/
  | byValue
  /-- Lvalue reference (`M&`). -/
  | lvalueRef
  /-- Rvalue reference (`M&&`). -/
  | rvalueRef
  deriving DecidableEq, Repr, Inhabited

/-- A parameter type `cv M`, `cv M&` or `cv M&&`. -/
structure ParamType where
  cv : CV
  kind : ParamKind
  cls : EntityId
  deriving DecidableEq, Repr, Inhabited

/-- A special member function as declared ([special]/1, [special]/4–6). -/
structure SMF where
  kind : SpecialKind
  /-- First parameter, if any (default constructors have none). -/
  firstParam : Option ParamType := none
  /-- cv-qualifier-seq and ref-qualifier of the implicit object parameter. -/
  cv : CV := {}
  ref : RefQualifier := none
  /-- Defined as deleted ([dcl.fct.def.delete]). -/
  deleted : Bool := false
  /-- Declared `explicit` ([dcl.fct.spec]). -/
  explicit : Bool := false
  /-- Associated constraints ([temp.constr]). -/
  constraints : Constraint := []
  /-- User-provided (declared and not defaulted on first declaration). -/
  userProvided : Bool := false
  /-- Not declared in this class, but named by a using-declaration that
  names a constructor or assignment operator from a base class
  ([class.copy.ctor]/11, [class.copy.assign]/10). -/
  inheritedViaUsing : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A type as far as the set `M(X)` of [class.prop]/2 is concerned. -/
inductive LayoutType where
  /-- A class type. -/
  | classType (id : EntityId)
  /-- Any other (non-class, non-array) type. -/
  | otherType (q : QualType)
  deriving DecidableEq, Repr, Inhabited

/-- Properties of a class type `M` that the rules about another class
`X` refer to when `M` is a base class or a member of `X`. Each field is
defined by the clause cited; `computedFacts` below derives the snapshot
from the shape of `M`. -/
structure ClassFacts where
  /-- [class.default.ctor]/2: overload resolution finds a usable default
  constructor of `M`. -/
  defaultCtorUsable : Bool
  /-- [class.default.ctor]/3: `M` has a trivial default constructor. -/
  trivialDefaultCtor : Bool
  /-- [class.copy.ctor]/10: a usable copy constructor is found. -/
  copyCtorUsable : Bool
  /-- [class.copy.ctor]/12: `M` has a trivial copy constructor. -/
  trivialCopyCtor : Bool
  /-- [class.copy.ctor]/7: `M` has a copy constructor whose first parameter
  is `const M&` or `const volatile M&`. -/
  constCopyCtorParam : Bool
  moveCtorUsable : Bool
  /-- [class.copy.ctor]/12: `M` has a trivial move constructor. -/
  trivialMoveCtor : Bool
  copyAssignUsable : Bool
  /-- [class.copy.assign]/9: `M` has a trivial copy assignment operator. -/
  trivialCopyAssign : Bool
  /-- [class.copy.assign]/2: `M` has a copy assignment operator whose
  non-object parameter is `const M&`, `const volatile M&` or `M`. -/
  constCopyAssignParam : Bool
  moveAssignUsable : Bool
  /-- [class.copy.assign]/9: `M` has a trivial move assignment operator. -/
  trivialMoveAssign : Bool
  /-- `M` has a destructor that is deleted or inaccessible. -/
  dtorDeletedOrInaccessible : Bool
  /-- [class.dtor]/8: `M` has a trivial destructor. -/
  trivialDtor : Bool
  /-- [class.prop]/2: `M` is a standard-layout class. -/
  standardLayout : Bool
  /-- [class.prop]/2: the class in which all non-static data members and
  bit-fields of `M` are first declared, if there is exactly one such class. -/
  memberDeclClass : Option EntityId
  /-- [class.prop]/2: the set `M(M)` of types that can be at zero offset. -/
  mSet : List LayoutType
  deriving DecidableEq, Repr, Inhabited


/-- Classification of the type of a non-static data member. -/
inductive MemberType where
  /-- A non-class, non-reference type (scalar, array of scalars, enum...). -/
  | scalar (ty : QualType)
  /-- A reference type; `rvalue` is `true` for `T&&`. -/
  | reference (rvalue : Bool)
  /-- A class type or an (possibly multidimensional) array of it. -/
  | classType (id : EntityId) (isArray : Bool) (facts : ClassFacts)
    deriving DecidableEq, Repr, Inhabited

/-- A non-static data member of a class. -/
structure DataMember where
  /-- `none` for an unnamed bit-field. -/
  name : Option String
  ty : MemberType
  /-- Declared with a `brace-or-equal-initializer` ([class.mem.general]/15). -/
  hasInitializer : Bool := false
  /-- `true` if the member is a variant member ([class.union.anon]). -/
  variant : Bool := false
  /-- Access control under which the member is declared. -/
  access : Access := Access.privateAccess
  /-- Declared a bit-field, with its width. -/
  bitFieldWidth : Option Nat := none
  /-- The member's type is const-qualified. -/
  constQualified : Bool := false
  /-- For a const-qualified non-class member type: whether the type is
  const-default-constructible ([dcl.init]). -/
  constDefaultConstructible : Bool := true
  /-- The member is of zero size ([intro.object], e.g. an empty class or
  one marked `[[no_unique_address]]`). -/
  zeroSize : Bool := false
  /-- `alignas` alignment ([dcl.align]) if present. -/
  alignment : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The class-type facts of a data member, if its type is a class type or
an array of class type. -/
def DataMember.classFacts (m : DataMember) : Option ClassFacts :=
  match m.ty with
  | .classType _ _ f => some f
  | _ => none

/-- Whether the member's type is a class type or an array thereof. -/
def DataMember.isClassType (m : DataMember) : Bool := m.classFacts.isSome

/-- Whether the member has reference type. -/
def DataMember.isReference (m : DataMember) : Bool :=
  match m.ty with
  | .reference _ => true
  | _ => false

/-- Whether the member has rvalue reference type. -/
def DataMember.isRvalueReference (m : DataMember) : Bool :=
  match m.ty with
  | .reference true => true
  | _ => false

/-- A direct base class. -/
structure BaseClass where
  id : EntityId
  name : ClassName
  virtual : Bool
  access : Access := Access.privateAccess
  facts : ClassFacts
  deriving DecidableEq, Repr, Inhabited

/-- The abstract description of a class `X`: everything the normative
paragraphs of this unit need to know about `X` itself. -/
structure ClassShape where
  id : EntityId
  key : ClassKey := .struct
  /-- The class is an anonymous union ([class.union.anon]). -/
  anonymousUnion : Bool := false
  hasVirtualFunctions : Bool := false
  hasVirtualBases : Bool := false
  /-- Direct base classes in `base-specifier-list` order. -/
  bases : List BaseClass := []
  /-- Non-static data members in declaration order (including members of
  anonymous unions and unnamed bit-fields). -/
  members : List DataMember := []
  /-- The special member functions of `X` declared in the class definition
  (user-declared ones; implicit ones are derived by `implicitlyDeclared`). -/
  smfs : List SMF := []
  /-- `X` has a user-declared constructor or constructor template
  ([class.default.ctor]/1). -/
  userDeclaredCtor : Bool := false
  /-- `X` is abstract ([class.abstract]). -/
  isAbstract : Bool := false
  /-- `X` is an aggregate ([dcl.init.aggr]). -/
  isAggregate : Bool := false
  /-- The destructor of `X` is user-provided ([class.prop]/8). -/
  dtorUserProvided : Bool := false
  /-- The lookup of the non-array deallocation function for a virtual
  destructor fails or finds a deleted function ([class.dtor]/14). -/
  deallocationLookupFails : Bool := false
  /-- The destructor of `X` is virtual ([class.dtor]/9,11). -/
  dtorVirtual : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace ClassShape

/-- [class.default.ctor]/1: not a union. -/
def isUnion (X : ClassShape) : Bool := X.key.isUnion

/-- [class.mem.general]/7, [class.dtor]/10: the variant members. -/
def nonVariantMembers (X : ClassShape) : List DataMember := X.members.filter (!·.variant)

/-- [special]/7, [class.dtor]/7: the potentially constructed subobjects:
direct non-static data members, non-virtual direct base classes and, if
the class is not abstract, its virtual base classes. -/
def potentiallyConstructedBases (X : ClassShape) : List BaseClass :=
  X.bases.filter fun b => !b.virtual || !X.isAbstract

/-- All potentially constructed subobjects as members and bases. -/
def potentiallyConstructedMembers (X : ClassShape) : List DataMember := X.members

/-- [class.copy.assign]/10: direct base classes and non-static data
members (no virtual base repetition is required for the deletion rule). -/
def directSubobjects (X : ClassShape) : List DataMember := X.members

/-- The special member functions declared in the class itself (excluding
constructors inherited through a using-declaration). -/
def ownSMFs (X : ClassShape) : List SMF := X.smfs.filter (!·.inheritedViaUsing)

/-- Whether a special member function of kind `k` is user-declared. -/
def hasUserDeclared (X : ClassShape) (k : SpecialKind) : Bool := X.ownSMFs.any (·.kind == k)

/-- The user-provided special member functions of `X`. -/
def userProvided (X : ClassShape) : List SpecialKind := (X.smfs.filter (·.userProvided)).map (·.kind)

/-- Whether the special member function of kind `k` is user-provided. -/
def hasUserProvided (X : ClassShape) (k : SpecialKind) : Bool := X.userProvided.contains k

/-- Whether `X` user-declares any of the given kinds. -/
def hasUserDeclaredAny (X : ClassShape) (ks : List SpecialKind) : Bool :=
  ks.any X.hasUserDeclared

/-- [class.copy.ctor]/6, [class.copy.assign]/4: the conditions under which
a move operation is implicitly declared: nothing else is user-declared. -/
def moveImplicitlyDeclared (X : ClassShape) : Bool :=
  !X.anonymousUnion &&
  !X.hasUserDeclaredAny [.copyCtor, .moveCtor, .copyAssign, .moveAssign, .dtor]

end ClassShape

end CppStd.Classes.Part01
