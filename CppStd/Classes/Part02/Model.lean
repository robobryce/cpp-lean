import CppStd.Core
import CppStd.Grammar.Basic

/-!
# A model of classes shared by the units [class.conv]–[class.abstract]

The draft's notion of a class ([class.mem], [class.name], [class.pre]) is not
part of `CppStd.Core`; this file gives the minimal structure that the
subclauses formalized in this unit need: classes with members, base
specifiers and declaration contexts.
-/

namespace CppStd.Classes.Part02

/-! ## Type equality

Structural equality test on types ([basic.types]); `CppStd.Core` does not
provide `DecidableEq` for them, so this unit compares types with `==`. -/

mutual
  /-- Structural equality test on `QualType`. -/
  def qualTypeBeq : QualType → QualType → Bool
    | .mk c t, .mk c' t' => c == c' && cppTypeBeq t t'

  /-- Structural equality test on lists of types. -/
  def qualTypeListBeq : List QualType → List QualType → Bool
    | [], [] => true
    | a :: p, b :: q => qualTypeBeq a b && qualTypeListBeq p q
    | _, _ => false

  /-- Structural equality test on `CppType`. -/
  def cppTypeBeq : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer a, .pointer b => qualTypeBeq a b
    | .reference k a, .reference k' b => k == k' && qualTypeBeq a b
    | .array a n, .array b m => qualTypeBeq a b && n == m
    | .function r p v c q e, .function r' p' v' c' q' e' =>
        qualTypeBeq r r' && qualTypeListBeq p p' && v == v' && c == c' && q == q' && e == e'
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer c a, .memberPointer c' b => c == c' && qualTypeBeq a b
    | _, _ => false
end

/-- The type component of a `QualType` is strictly smaller than it. -/
theorem qtSize (q : QualType) : sizeOf q.ty < sizeOf q := by
  cases q
  rename_i c t
  rw [QualType.mk.sizeOf_spec]
  show sizeOf t < 1 + sizeOf c + sizeOf t
  omega

/-- Reflexivity of the structural equality tests, by induction on a `sizeOf`
bound. -/
theorem beqReflAux : ∀ n : Nat, (∀ t : CppType, sizeOf t ≤ n → cppTypeBeq t t = true) ∧
    (∀ q : QualType, sizeOf q ≤ n → qualTypeBeq q q = true) ∧
    (∀ l : List QualType, sizeOf l ≤ n → qualTypeListBeq l l = true) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun t ht => ?_, fun q hq => absurd hq (by
      cases q; rename_i c t; rw [QualType.mk.sizeOf_spec]
      omega), fun l hl => ?_⟩
    · cases t with
      | pointer q => rw [CppType.pointer.sizeOf_spec] at ht; omega
      | reference k q => rw [CppType.reference.sizeOf_spec] at ht; omega
      | array q _ => rw [CppType.array.sizeOf_spec] at ht; omega
      | function r p _ _ _ _ => rw [CppType.function.sizeOf_spec] at ht; omega
      | memberPointer c q => rw [CppType.memberPointer.sizeOf_spec] at ht; omega
      | fundamental f => simp [cppTypeBeq]
      | class_ c => simp [cppTypeBeq]
      | enum c => simp [cppTypeBeq]
    · cases l with
      | nil => rfl
      | cons h t => rw [List.cons.sizeOf_spec] at hl; omega
  | succ n ih =>
    have ih1 := ih.1
    have ih2 := ih.2.1
    have ih3 := ih.2.2
    refine ⟨fun t _ => ?_, fun q hq => ?_, fun l hl => ?_⟩
    · cases t with
      | fundamental f => simp [cppTypeBeq]
      | pointer q =>
        simp [cppTypeBeq, ih2 q (by rw [CppType.pointer.sizeOf_spec] at *; omega)]
      | reference k q =>
        simp [cppTypeBeq, ih2 q (by rw [CppType.reference.sizeOf_spec] at *; omega)]
      | array q _ =>
        simp [cppTypeBeq, ih2 q (by rw [CppType.array.sizeOf_spec] at *; omega)]
      | function r p _ _ _ _ =>
        simp [cppTypeBeq, ih2 r (by rw [CppType.function.sizeOf_spec] at *; omega),
          ih3 p (by rw [CppType.function.sizeOf_spec] at *; omega)]
      | class_ c => simp [cppTypeBeq]
      | enum c => simp [cppTypeBeq]
      | memberPointer c q =>
        simp [cppTypeBeq, ih2 q (by rw [CppType.memberPointer.sizeOf_spec] at *; omega)]
    · cases q with
      | mk c t => simp [qualTypeBeq, ih1 t (by rw [QualType.mk.sizeOf_spec] at *; omega)]
    · cases l with
      | nil => rfl
      | cons h t =>
        simp [qualTypeListBeq, ih2 h (by rw [List.cons.sizeOf_spec] at *; omega),
          ih3 t (by rw [List.cons.sizeOf_spec] at *; omega)]

/-- Structural equality on `CppType` is reflexive. -/
theorem cppTypeBeq_refl (t : CppType) : cppTypeBeq t t = true := beqReflAux (sizeOf t) |>.1 t (Nat.le_refl _)

/-- Structural equality on `QualType` is reflexive. -/
theorem qualTypeBeq_refl (q : QualType) : qualTypeBeq q q = true := beqReflAux (sizeOf q) |>.2.1 q (Nat.le_refl _)

/-- Structural equality on lists of types is reflexive. -/
theorem qualTypeListBeq_refl (l : List QualType) : qualTypeListBeq l l = true :=
  beqReflAux (sizeOf l) |>.2.2 l (Nat.le_refl _)

instance : BEq QualType := ⟨qualTypeBeq⟩
instance : BEq (List QualType) := ⟨qualTypeListBeq⟩
instance : BEq CppType := ⟨cppTypeBeq⟩

abbrev ClassId := EntityId

/-- [class.mem]/1: the `class-key` of a class definition. -/
inductive ClassKey where
  | classK
  | structK
  | unionK
  deriving Repr, DecidableEq, Inhabited

/-- [class.access.spec]/1: `access-specifier`s. -/
inductive Access where
  /-- `private`. -/
  | priv
  /-- `protected`. -/
  | prot
  /-- `public`. -/
  | pub
  deriving Repr, DecidableEq, Inhabited

/-- [class.access.spec]/1: members are `public` by default in a `struct` or
`union` and `private` by default in a `class`. -/
def ClassKey.defaultAccess : ClassKey → Access
  | .classK => .priv
  | .structK | .unionK => .pub

/-- [class.mem]/1, [class.static]: the kinds of members a class can have. -/
inductive MemberKind where
  /-- Non-static data member (not a bit-field per se; see `Member.bitWidth`). -/
  | data
  /-- Non-static member function (including constructors, destructors and
  conversion functions). -/
  | function
  /-- Static data member ([class.static.data]). -/
  | staticData
  /-- Static member function ([class.static.mfct]). -/
  | staticFunction
  /-- Nested class ([class.nest]). -/
  | nestedClass
  /-- Member enumeration ([dcl.enum]). -/
  | enumeration
  /-- Type alias (`typedef-name`, alias-declaration). -/
  | typeAlias
  deriving Repr, DecidableEq, Inhabited

/-- One member of a class. Fields that do not apply to a kind are simply
ignored (e.g. `params` of a data member). -/
structure ClassMember where
  name : String
  kind : MemberKind
  access : Access := .pub
  /-- Declared type of a data member; return type of a function. -/
  ty : QualType := .unqual (.fundamental .void)
  /-- Parameter types of a function, including those with default arguments. -/
  params : List QualType := []
  /-- Number of parameters that have no default argument ([dcl.fct.default]). -/
  nRequired : Nat := 0
  /-- cv-qualifier-seq of a member function ([dcl.fct]) or qualifiers of a
  data member's type. -/
  cv : CV := {}
  /-- ref-qualifier of a member function ([dcl.fct]). -/
  ref : RefQualifier := none
  /-- The `conversion-type-id` if this is a conversion function
  ([class.conv.fct]/1). -/
  convType : Option QualType := none
  isVirtual : Bool := false
  /-- Declared with a `pure-specifier` ([class.abstract]). -/
  isPure : Bool := false
  isExplicit : Bool := false
  isMutable : Bool := false
  isInline : Bool := false
  isConstexpr : Bool := false
  isThreadLocal : Bool := false
  /-- `virt-specifier` `final` ([class.virtual]/4). -/
  isFinal : Bool := false
  /-- `virt-specifier` `override` ([class.virtual]/5). -/
  hasOverride : Bool := false
  /-- The declarator has a trailing `requires-clause` ([dcl.decl]). -/
  hasTrailingRequires : Bool := false
  /-- Immediate function ([dcl.fct.spec]). -/
  isImmediate : Bool := false
  /-- Defined as deleted ([dcl.fct.def.delete]). -/
  isDeleted : Bool := false
  /-- Defined somewhere (in the class or out of line). -/
  isDefined : Bool := false
  /-- Defined in the class definition itself. -/
  isDefinedInClass : Bool := false
  /-- An explicit `noexcept-specifier` is present ([except.spec]). -/
  hasNoexceptSpec : Bool := false
  /-- The explicit `noexcept-specifier` is `noexcept` without a `false`
  operand. -/
  isNoexcept : Bool := false
  /-- Declared with a `brace-or-equal-initializer`. -/
  hasInitializer : Bool := false
  /-- Width of a bit-field ([class.bit]/1). -/
  bitWidth : Option Nat := none
  /-- The declarator has a trailing return type ([dcl.decl]). -/
  trailingReturn : Bool := false
  isTemplate : Bool := false
  /-- Return type is a placeholder for a deduced type ([dcl.spec.auto]). -/
  hasDeducedReturn : Bool := false
  /-- A friend declaration ([class.friend]). -/
  isFriend : Bool := false
  /-- Declared with a `static` specifier. -/
  isStatic : Bool := false
  /-- The member is an anonymous union ([class.union.anon]). -/
  isAnonymousUnion : Bool := false
  /-- The declaration is a `using-declaration` naming a base-class member
  ([namespace.udecl]); it does not declare a member function and does not
  override. -/
  isUsingDeclaration : Bool := false
  deriving Inhabited

/-- Identity of a member function: its class and name. -/
abbrev FunId := ClassId × String

/-- Non-member declarations that can appear in a `member-specification`
([class.mem.general]). -/
inductive OtherDecl where
  /-- `;` ([dcl.pre]). -/
  | emptyDecl
  /-- `static_assert-declaration` ([dcl.pre]). -/
  | staticAssert
  /-- Any other member-declaration (friend, using-declaration, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-! ## Base classes and classes -/

/-- [dcl.stc]: storage-class-specifiers. -/
inductive StorageClassSpecifier where
  | static | threadLocal | extern | constinit
  deriving Repr, DecidableEq, Inhabited


/-- One `base-specifier` ([class.derived.general]/1): the class, whether it is
`virtual`, the `access-specifier`, whether it is a pack expansion and its
`attribute-specifier-seq`. -/
structure BaseSpec where
  base : ClassId
  virtual : Bool := false
  access : Access := .pub
  /-- Followed by an ellipsis ([class.derived.general]/3). -/
  isPackExpansion : Bool := false
  attributes : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- A class definition: key, completeness, enclosing class, scope, members,
base specifiers and other member-declarations. -/
structure Class where
  id : ClassId
  key : ClassKey := .classK
  /-- Completely defined ([class.mem]/1). -/
  isComplete : Bool := true
  /-- An unnamed class (anonymous union, [class.union.anon]/1). -/
  isUnnamed : Bool := false
  /-- The class in which this class is declared, if nested ([class.nest]/1). -/
  enclosing : Option ClassId := none
  /-- The declaration inhabits a block scope ([class.local]/1). -/
  inBlockScope : Bool := false
  members : List ClassMember := []
  bases : List BaseSpec := []
  /-- Member-declarations that do not declare members ([class.union.anon]/1). -/
  otherDecls : List OtherDecl := []
  /-- A `storage-class-specifier` on the declaration, if any
  ([class.union.anon]/2). -/
  storageSpec : Option StorageClassSpecifier := none
  deriving Inhabited

/-- A set of class definitions, looked up by id. -/
structure ClassTable where
  classes : List Class := []
  deriving Inhabited

/-- Look up a class by id. -/
def ClassTable.find? (ct : ClassTable) (c : ClassId) : Option Class :=
  ct.classes.find? (·.id == c)

/-- The members declared in `D` (own members, not inherited). -/
def ClassTable.membersOf (ct : ClassTable) (D : ClassId) : List ClassMember :=
  (ct.find? D).map (·.members) |>.getD []

/-- The base specifiers of `D`. -/
def ClassTable.basesOf (ct : ClassTable) (D : ClassId) : List BaseSpec :=
  (ct.find? D).map (·.bases) |>.getD []

/-- The class id named by a member's type, if it is a class type. -/
def ClassMember.classTypeId (m : ClassMember) : ClassId :=
  match m.ty.ty with
  | .class_ id => id
  | _ => ⟨0⟩

/-- The direct base classes of a class, in order of declaration. -/
def Class.directBases (c : Class) : List ClassId := c.bases.map (·.base)

/-- [class.derived.general]/1: `b` is a direct base class of `c`. -/
def Class.hasDirectBase (c : Class) (b : ClassId) : Bool :=
  c.bases.any (·.base == b)

/-- The non-static data members of a class. -/
def Class.dataMembers (c : Class) : List ClassMember :=
  c.members.filter (·.kind == .data)

/-- The members of a class with a given name. -/
def Class.membersNamed (c : Class) (n : String) : List ClassMember :=
  c.members.filter (·.name == n)

/-- A class is a union ([class.union.general]/1). -/
def Class.isUnion (c : Class) : Bool := c.key == .unionK

/-- A class is polymorphic ([class.virtual]/1): it has a virtual member
function. -/
def Class.isPolymorphic (c : Class) : Bool := c.members.any (·.isVirtual)

/-- The default access for a member of a class ([class.access.spec]/1). -/
def Class.defaultAccessOf (c : Class) : Access := c.key.defaultAccess

/-- A member is a non-static member function. -/
def ClassMember.isNonStaticMemberFunction (m : ClassMember) : Bool := m.kind == .function

/-- A member is a non-static data member. -/
def ClassMember.isDataMember (m : ClassMember) : Bool := m.kind == .data

/-- A member is static (data or function). -/
def ClassMember.isStaticMember (m : ClassMember) : Bool :=
  m.kind == .staticData || m.kind == .staticFunction

/-- A member function declaration: a function member that is not a
`using-declaration` ([namespace.udecl]); a `using-declaration` names a
member but does not declare a function. -/
def ClassMember.isFunctionDeclaration (m : ClassMember) : Bool := m.kind == .function && !m.isUsingDeclaration

/-- A member is a conversion function ([class.conv.fct]/1). -/
def ClassMember.isConversionFunction (m : ClassMember) : Bool := m.convType.isSome

/-- The type of a member without top-level cv-qualifiers ([basic.type.qualifier]). -/
def ClassMember.unqualifiedType (m : ClassMember) : QualType := m.ty.removeCV

end CppStd.Classes.Part02
