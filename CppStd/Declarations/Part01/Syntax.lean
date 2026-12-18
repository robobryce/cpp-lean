import CppStd.Core
import CppStd.Grammar

/-!
# Syntactic vocabulary of [dcl]

The declarations of [dcl] are built from specifiers and declarators. This
module fixes one representation of those syntactic categories for all
subclause modules of this unit. Where the draft owns a category in a later
subclause (e.g. `declarator` in [dcl.decl]), the representation here is a
minimal local one, named in the docstring.
-/

namespace CppStd.Declarations.Part01

/-! ## `attribute-specifier-seq` ([dcl.attr]) -/

/-- An `attribute-specifier-seq` ([dcl.attr.grammar]), represented by the
names of the attributes it contains. Their meaning is owned by [dcl.attr]. -/
abbrev AttrSeq := List String

/-! ## `storage-class-specifier` ([dcl.stc]) -/

/-- `storage-class-specifier` ([dcl.stc]/1). -/
inductive StorageClassSpecifier where
  | static | threadLocal | extern | mutable
  deriving Repr, DecidableEq, Inhabited

namespace StorageClassSpecifier

def spelling : StorageClassSpecifier → String
  | static => "static" | threadLocal => "thread_local" | extern => "extern" | mutable => "mutable"

end StorageClassSpecifier

/-! ## `function-specifier` and `explicit-specifier` ([dcl.fct.spec]) -/

/-- `explicit-specifier` ([dcl.fct.spec]/1): `explicit` or
`explicit ( constant-expression )`. The condition is the value of the
constant expression after contextual conversion to `bool` ([dcl.fct.spec]/4). -/
inductive ExplicitSpecifier where
  | bare | cond (value : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- `function-specifier` ([dcl.fct.spec]/1). -/
inductive FunctionSpecifier where
  | virtual | explicit (e : ExplicitSpecifier)
  deriving Repr, DecidableEq, Inhabited

/-! ## `cv-qualifier` ([dcl.type.cv]) -/

/-- The two `cv-qualifier`s ([dcl.type.cv]/1). -/
inductive CVQual where
  | const | volatile
  deriving Repr, DecidableEq, Inhabited

namespace CVQual

/-- [dcl.type.cv]/1: the qualification denoted by each `cv-qualifier`. -/
def toCV : CVQual → CV
  | const => CV.c | volatile => CV.v

/-- [dcl.type.cv]/1 "redundant cv-qualifications are ignored": the
qualification denoted by a `cv-qualifier-seq`. -/
def seqCV (qs : List CVQual) : CV :=
  qs.foldl (fun c q => c.union (toCV q)) CV.none

end CVQual

/-! ## Type specifiers ([dcl.type.general], [dcl.type.simple], [dcl.type.elab]) -/

/-- Integral, character, floating and `void` keywords of the
`simple-type-specifier` grammar ([dcl.type.simple]/1); the rows of Table
[dcl.type.simple] are spelled with these. -/
inductive TypeKeyword where
  | char | char8T | char16T | char32T | wcharT | bool
  | short | int | long | signed | unsigned
  | float | double | void
  deriving Repr, DecidableEq, Inhabited

namespace TypeKeyword

def spelling : TypeKeyword → String
  | char => "char" | char8T => "char8_t" | char16T => "char16_t" | char32T => "char32_t"
  | wcharT => "wchar_t" | bool => "bool" | short => "short" | int => "int" | long => "long"
  | signed => "signed" | unsigned => "unsigned" | float => "float" | double => "double"
  | void => "void"

end TypeKeyword

/-- `type-constraint` ([temp.param]), represented by the name of the
concept it uses. -/
abbrev TypeConstraint := String

/-- `placeholder-type-specifier` ([dcl.spec.auto.general] grammar). -/
inductive PlaceholderTypeSpecifier where
  | auto (tc : Option TypeConstraint)
  | decltypeAuto (tc : Option TypeConstraint)
  deriving Repr, DecidableEq, Inhabited

/-- `computed-type-specifier` ([dcl.type.simple]/1). -/
inductive ComputedTypeSpecifier where
  | decltype | packIndex | splice
  deriving Repr, DecidableEq, Inhabited

/-- `type-name` ([dcl.type.simple]/1): a possibly qualified `class-name`,
`enum-name` or `typedef-name`. The names are listed outermost first. -/
structure TypeName where
  /-- The qualified names of the type-name, outermost first. -/
  names : List String
  deriving Repr, DecidableEq, Inhabited

/-- A `nested-name-specifier` ([expr.prim.id.qual]): the names it contains,
outermost first. -/
abbrev NestedNameSpecifier := List String

/-- `simple-type-specifier` ([dcl.type.simple]/1), without its keyword
alternatives, which are `SimpleTypeSpecifier.keyword`. -/
inductive SimpleTypeSpecifier where
  | typeName (nested : NestedNameSpecifier) (n : TypeName)
  | simpleTemplateId (nested : NestedNameSpecifier) (name : String)
  | computed (c : ComputedTypeSpecifier)
  | placeholder (p : PlaceholderTypeSpecifier)
  | simpleTemplateName (nested : NestedNameSpecifier) (name : String)
  | packIndexTemplateName (name : String)
  | keyword (k : TypeKeyword)
  deriving Repr, DecidableEq, Inhabited

/-- `class-key` ([class.pre]). -/
inductive ClassKey where
  | struct | class | union
  deriving Repr, DecidableEq, Inhabited

/-- `elaborated-type-specifier` ([dcl.type.elab] grammar). -/
inductive ElaboratedTypeSpecifier where
  /-- `class-key attribute-specifier-seq opt nested-name-specifier opt identifier` -/
  | simple (k : ClassKey) (attrs : AttrSeq) (nested : NestedNameSpecifier) (id : String)
  /-- `class-key simple-template-id` -/
  | templateId (k : ClassKey) (name : String)
  /-- `class-key nested-name-specifier template opt simple-template-id` -/
  | nestedTemplateId (k : ClassKey) (nested : NestedNameSpecifier) (name : String)
  /-- `enum nested-name-specifier opt identifier` -/
  | enum (nested : NestedNameSpecifier) (id : String)
  deriving Repr, DecidableEq, Inhabited

/-- `type-specifier` ([dcl.type.general]/1). -/
inductive TypeSpecifier where
  | simple (s : SimpleTypeSpecifier)
  | elaborated (e : ElaboratedTypeSpecifier)
  /-- `typename-specifier` ([temp.res]). -/
  | typename
  | cv (q : CVQual)
  deriving Repr, DecidableEq, Inhabited

/-- `defining-type-specifier` ([dcl.type.general]/1). -/
inductive DefiningTypeSpecifier where
  | type (t : TypeSpecifier)
  /-- `class-specifier` ([class]), with the name it defines, if any. -/
  | classSpec (id : Option String)
  /-- `enum-specifier` ([dcl.enum]), with the name it defines, if any. -/
  | enumSpec (id : Option String)
  deriving Repr, DecidableEq, Inhabited

/-! ## `decl-specifier` ([dcl.spec.general]) -/

/-- `decl-specifier` ([dcl.spec.general]/1). -/
inductive DeclSpecifier where
  | storage (s : StorageClassSpecifier)
  | definingType (t : DefiningTypeSpecifier)
  | function (f : FunctionSpecifier)
  | friend | typedef | constexpr | consteval | constinit | inline
  deriving Repr, DecidableEq, Inhabited

/-- `decl-specifier-seq` ([dcl.spec.general]/1): its `decl-specifier`s in
order; the attribute-specifier-seqs of the grammar are summarized in
`attrsAfter`, which lists, for each specifier, the attributes that follow
it (see [dcl.spec.general]/1). -/
structure DeclSpecifierSeq where
  /-- The `decl-specifier`s in source order. -/
  specs : List DeclSpecifier
  /-- For each specifier, the `attribute-specifier-seq` that follows it. -/
  attrsAfter : AttrSeq
  deriving Repr, DecidableEq, Inhabited

instance : Coe (List DeclSpecifier) DeclSpecifierSeq := ⟨fun s => ⟨s, []⟩⟩

namespace DeclSpecifierSeq

/-- The `attribute-specifier-seq` of the sequence ([dcl.spec.general]/1). -/
def attrs (s : DeclSpecifierSeq) : AttrSeq := s.attrsAfter

/-- Whether `p` holds for at most one specifier of the sequence. -/
def atMostOne (p : DeclSpecifier → Bool) (s : DeclSpecifierSeq) : Bool :=
  s.specs.countP p ≤ 1

end DeclSpecifierSeq

/-! ## Declarators ([dcl.decl], [dcl.name]) -/

/-- `declarator-id` ([dcl.decl.general] grammar): `unqualified-id` or
`qualified-id`, classified by what it can name ([dcl.pre]/5, /11). -/
inductive DeclaratorId where
  /-- An unqualified `identifier`. -/
  | name (id : String)
  /-- A `qualified-id` whose final component is an identifier. -/
  | qualified (qual : List String) (id : String)
  /-- A `qualified-id` naming a destructor. -/
  | destructor (qual : List String) (id : String)
  /-- An unqualified `template-id`. -/
  | templateId (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- A minimal `declarator` ([dcl.decl.general] grammar): the declarator
operators applied, outermost first. -/
inductive Declarator where
  /-- A bare `declarator-id`. -/
  | id (d : DeclaratorId)
  /-- `* declarator`: pointer to. -/
  | ptr (d : Declarator)
  /-- `declarator [ constant-expression opt ]`: array of. -/
  | array (n : Option Nat) (d : Declarator)
  /-- `declarator ( parameter-list )`: function returning. -/
  | function (params : List QualType) (d : Declarator)
  /-- `& declarator` / `&& declarator`. -/
  | ref (k : RefKind) (d : Declarator)
  deriving Inhabited

/-- The type associated with a `declarator-id` ([dcl.pre]/5): the
recursive `declarator` structure applied to the type of the
`decl-specifier-seq` ([dcl.meaning.general]). -/
def Declarator.typeOf : Declarator → QualType → QualType
  | id _, t => t
  | ptr d, t => d.typeOf (.mk {} (.pointer t))
  | array n d, t => d.typeOf (.mk {} (.array t n))
  | function ps d, t => d.typeOf (.mk {} (.function t ps false {} none false))
  | ref k d, t => d.typeOf (.mk {} (.reference k t))

/-- The `declarator-id` of a declarator. -/
def Declarator.declaratorId : Declarator → DeclaratorId
  | id d => d | ptr d => d.declaratorId | array _ d => d.declaratorId
  | function _ d => d.declaratorId | ref _ d => d.declaratorId

/-! ## Declarations ([dcl.pre]) -/

/-- What a declaration declares a name to be; the classification of
[dcl.pre]/8. -/
inductive DeclKind where
  | typedef | function | object
  deriving Repr, DecidableEq, Inhabited

/-- The grammatical contexts in which a `decl-specifier-seq` may appear
that exempt it from rules of this clause. -/
inductive DeclContext where
  /-- A declaration that is not one of the special cases below. -/
  | ordinary
  /-- Declaration of a constructor, destructor or conversion function
  ([dcl.type.general]/3). -/
  | specialMember
  /-- `parameter-declaration` ([dcl.fct]). -/
  | parameter
  /-- `function-definition` ([dcl.fct.def]). -/
  | functionDefinition
  /-- `explicit-specialization` ([temp.expl.spec]). -/
  | explicitSpecialization
  /-- Partial specialization ([temp.spec.partial]). -/
  | partialSpecialization
  /-- `explicit-instantiation` ([temp.explicit]). -/
  | explicitInstantiation
  /-- `template-declaration` ([temp.pre]). -/
  | templateDeclaration
  deriving Repr, DecidableEq, Inhabited

end CppStd.Declarations.Part01

namespace CppStd.Declarations.Part01

/-! ## Equality of types -/

mutual
/-- Size of a cv-qualified type (number of constructors). -/
def QualType.size : QualType → Nat
  | .mk _ t => 1 + CppType.size t

/-- Size of a type (number of constructors). -/
def CppType.size : CppType → Nat
  | .fundamental _ => 1
  | .pointer a => 1 + QualType.size a
  | .reference _ a => 1 + QualType.size a
  | .array a _ => 1 + QualType.size a
  | .function r p _ _ _ _ => 1 + QualType.size r + sizeList p
  | .class_ _ => 1
  | .enum _ => 1
  | .memberPointer _ a => 1 + QualType.size a

/-- Sum of the sizes of a list of types. -/
def sizeList : List QualType → Nat
  | [] => 0
  | a :: p => QualType.size a + sizeList p

/-- Structural equality of possibly cv-qualified types, for checks of the
draft's examples (Core gives `CppType` no `DecidableEq`). -/
def beqQual : QualType → QualType → Bool
  | .mk c (.fundamental a), .mk c' (.fundamental b) => c == c' && a == b
  | .mk c (.pointer a), .mk c' (.pointer b) => c == c' && beqQual a b
  | .mk c (.reference k a), .mk c' (.reference k' b) => c == c' && k == k' && beqQual a b
  | .mk c (.array a n), .mk c' (.array b m) => c == c' && beqQual a b && n == m
  | .mk c (.function r p v q e x), .mk c' (.function r' p' v' q' e' x') =>
      c == c' && beqQual r r' && beqList p p' && v == v' && q == q' && e == e' && x == x'
  | .mk c (.class_ a), .mk c' (.class_ b) => c == c' && a == b
  | .mk c (.enum a), .mk c' (.enum b) => c == c' && a == b
  | .mk c (.memberPointer a m), .mk c' (.memberPointer b m') =>
      c == c' && a == b && beqQual m m'
  | _, _ => false

/-- Pointwise structural equality of two lists of types. -/
def beqList : List QualType → List QualType → Bool
  | [], [] => true
  | a :: p, b :: q => beqQual a b && beqList p q
  | _, _ => false
end

instance : BEq QualType := ⟨beqQual⟩

/-- `QualType` is the type named by the keyword `k` (Table [dcl.type.simple],
single-keyword rows). -/
def QualType.ofKeyword (k : TypeKeyword) : QualType :=
  .mk {} (.fundamental (match k with
    | .char => .char | .char8T => .char8T | .char16T => .char16T | .char32T => .char32T
    | .wcharT => .wcharT | .bool => .bool | .short => .short | .int => .int | .long => .long
    | .signed => .int | .unsigned => .unsignedInt | .float => .float | .double => .double
    | .void => .void))

/-- `T&` with reference collapsing ([dcl.ref]). -/
def QualType.mkLRef (t : QualType) : QualType :=
  match t.ty with
  | .reference _ r => .mk {} (.reference .lvalue r)
  | _ => .mk {} (.reference .lvalue t)

/-- `T&&` with reference collapsing ([dcl.ref]). -/
def QualType.mkRRef (t : QualType) : QualType :=
  match t.ty with
  | .reference .lvalue r => .mk {} (.reference .lvalue r)
  | .reference .rvalue r => .mk {} (.reference .rvalue r)
  | _ => .mk {} (.reference .rvalue t)

/-- `pointer to T`. -/
def QualType.mkPtr (t : QualType) : QualType := .mk {} (.pointer t)

/-- The type `T` ([dcl.type.decltype] examples use it as a base name). -/
abbrev QualType.int : QualType := .mk {} (.fundamental .int)
abbrev QualType.double : QualType := .mk {} (.fundamental .double)

end CppStd.Declarations.Part01
