import CppStd.Declarations.Part03.Types

/-!
# Zero-, default- and value-initialization; contexts ([dcl.init.general]/1–14, 22)

The three basic forms of initialization are given as executable plans over
`InitType`, and zero-initialization also as a function producing the
initial object state.
-/

namespace CppStd.Declarations.Part03

/-- The state of an object after zero-initialization ([dcl.init.general]/5). -/
inductive Object where
  /-- A scalar object holding `v` (a null pointer value for pointer types,
  obtained by converting the literal `0`). -/
  | scalar (v : Int)
  /-- A `std::meta::info` object holding a reflection value; `0` is the null
  reflection value. -/
  | metaInfo (v : Int)
  /-- A class object: its subobjects, in order, and its padding bits. -/
  | class_ (subs : List Object) (padding : Nat)
  /-- An array object: its elements in subscript order. -/
  | array_ (elems : List Object)
  /-- No initialization performed (an object with indeterminate value). -/
  | uninitialized
  /-- A reference: no initialization is performed. -/
  | reference

mutual
  def Object.beqList : List Object → List Object → Bool
    | [], [] => true
    | a :: as, b :: bs => Object.beq a b && Object.beqList as bs
    | _, _ => false
  /-- Structural equality of object states. -/
  def Object.beq : Object → Object → Bool
    | .scalar a, .scalar b => a == b
    | .metaInfo a, .metaInfo b => a == b
    | .class_ as p, .class_ bs q => p == q && Object.beqList as bs
    | .array_ as, .array_ bs => Object.beqList as bs
    | .uninitialized, .uninitialized => true
    | .reference, .reference => true
    | _, _ => false
end

instance : BEq Object := ⟨Object.beq⟩

mutual
/-- The subobjects, among the directly nested types `subs` whose descriptions
are `descs[k..]`, that zero-initialization initializes ([dcl.init.general]/5):
each non-static data member, each non-virtual base class subobject and, if
the object is not a base class subobject, each virtual base class subobject. -/
def zeroSubs (tbl : ClassTable) (isBaseSubobject : Bool) (descs : List SubDesc) :
    Nat → List InitType → List Object
  | _, [] => []
  | k, t :: rest =>
      let s := descs[k]!
      (if !s.isStatic && !s.isUnnamedBitfield && (!s.isVirtualBase || !isBaseSubobject) then
        [zeroInit tbl s.isBase t] else []) ++
      zeroSubs tbl isBaseSubobject descs (k + 1) rest

/-- Zero-initialization of the first non-static named data member of a union,
if any. -/
def zeroUnionMember (tbl : ClassTable) (descs : List SubDesc) : Nat → List InitType → Option Object
  | _, [] => none
  | k, t :: rest =>
      let s := descs[k]!
      if !s.isStatic && !s.isUnnamedBitfield && !s.isBase then some (zeroInit tbl false t)
      else zeroUnionMember tbl descs (k + 1) rest

/-- Zero-initialization of an object or reference of type `cv T`
([dcl.init.general]/5): `std::meta::info` gets a null reflection value; other
scalar types get the value of `0` converted to `T`; a non-union class gets
zero padding and zero-initialized members and base subobjects; a union gets
zero padding and a zero-initialized first member; array elements are
zero-initialized; for a reference no initialization is performed. -/
def zeroInit (tbl : ClassTable) (isBaseSubobject : Bool) (T : InitType) : Object :=
  match T with
  | .scalar q =>
      if q.ty == .fundamental .metaInfo then .metaInfo 0 else .scalar 0
  | .enum_ _ _ _ _ => .scalar 0
  | .class_ _ i subs =>
      if (tbl i).isUnion then
        .class_ ((zeroUnionMember tbl (tbl i).subs 0 subs).map (fun o => [o]) |>.getD []) 0
      else
        .class_ (zeroSubs tbl isBaseSubobject (tbl i).subs 0 subs) 0
  | .array e (some n) => .array_ (List.replicate n (zeroInit tbl false e))
  | .array _ none => .array_ []
  | .initList _ => .class_ [.scalar 0, .scalar 0] 0
  | .ref _ _ => .reference
end

/-! ## Default-initialization ([dcl.init.general]/6) -/

/-- What default-initialization does. -/
inductive DefaultInitPlan where
  /-- A constructor of a class type was selected by overload resolution for
  the initializer `()` and is called with an empty argument list. -/
  | ctor (ctorId : Nat)
  /-- An array: each element is default-initialized with the given plan. -/
  | array (elems : List DefaultInitPlan)
  /-- `std::meta::info`: the object is zero-initialized. -/
  | metaZero
  /-- Otherwise, no initialization is performed. -/
  | noInit
  /-- The semantic constraints are not met: the initialization is ill-formed. -/
  | impossible

mutual
  def DefaultInitPlan.beqList : List DefaultInitPlan → List DefaultInitPlan → Bool
    | [], [] => true
    | a :: as, b :: bs => DefaultInitPlan.beq a b && DefaultInitPlan.beqList as bs
    | _, _ => false
  /-- Structural equality of plans. -/
  def DefaultInitPlan.beq : DefaultInitPlan → DefaultInitPlan → Bool
    | .ctor a, .ctor b => a == b
    | .array as, .array bs => DefaultInitPlan.beqList as bs
    | .metaZero, .metaZero | .noInit, .noInit | .impossible, .impossible => true
    | _, _ => false
end

instance : BEq DefaultInitPlan := ⟨DefaultInitPlan.beq⟩

mutual
  /-- Whether each direct non-variant non-static data member of the class has
  a default member initializer or is of const-default-constructible type. -/
  def cdcMembers (tbl : ClassTable) (isUnion : Bool) (descs : List SubDesc) : Nat → List InitType → Bool
    | _, [] => true
    | k, t :: rest =>
        let s := descs[k]!
        ((if !s.isBase && !s.isStatic then
            isUnion || s.dmi.isSome || isConstDefaultConstructible tbl t else true) &&
        cdcMembers tbl isUnion descs (k + 1) rest)
  /-- Whether each anonymous union member of a (non-union) class is of
  const-default-constructible type. -/
  def cdcAnon (tbl : ClassTable) (isUnion : Bool) (descs : List SubDesc) : Nat → List InitType → Bool
    | _, [] => true
    | k, t :: rest =>
        let s := descs[k]!
        ((if s.isAnonymousUnion then isUnion || isConstDefaultConstructible tbl t else true) &&
        cdcAnon tbl isUnion descs (k + 1) rest)
  /-- Whether each potentially constructed base class of the class is
  const-default-constructible. -/
  def cdcBases (tbl : ClassTable) (descs : List SubDesc) : Nat → List InitType → Bool
    | _, [] => true
    | k, t :: rest =>
        let s := descs[k]!
        ((if s.isBase then isConstDefaultConstructible tbl t else true) &&
        cdcBases tbl descs (k + 1) rest)

  /-- Whether `T` is const-default-constructible ([dcl.init.general]/7). -/
  def isConstDefaultConstructible (tbl : ClassTable) (T : InitType) : Bool :=
    match T with
    | .scalar q => q.ty == .fundamental .metaInfo || q.ty == .fundamental .nullptrT
    | .enum_ _ _ _ _ => false
    | .initList _ => false
    | .ref _ _ => false
    | .array e _ => isConstDefaultConstructible tbl e
    | .class_ _ i subs =>
        let d := tbl i
        -- default-initialization of T would invoke a user-provided constructor of T
        -- (not inherited from a base class), or
        ((tbl.selectDefaultCtor i).any fun c => c.userProvided && !c.inherited) ||
          -- T is a class type where
          (cdcMembers tbl d.isUnion d.subs 0 subs &&
            -- if T is a union with at least one non-static data member, exactly one
            -- variant member has a default member initializer,
            (d.isUnion ||
              ((d.subs.filter fun s => !s.isBase && !s.isStatic) |>.isEmpty) ||
              ((d.subs.filter fun s => !s.isBase && !s.isStatic && s.dmi.isSome) |>.length) == 1) &&
            -- if T is not a union, the type of each anonymous union member is
            -- const-default-constructible, and
            cdcAnon tbl d.isUnion d.subs 0 subs &&
            -- each potentially constructed base class of T is const-default-constructible.
            cdcBases tbl d.subs 0 subs)
end

/-- Default-initialization of an object of type `cv T` ([dcl.init.general]/6). -/
def defaultInit (tbl : ClassTable) (T : InitType) : DefaultInitPlan :=
  match T with
  | .class_ _ i _ => (tbl.selectDefaultCtor i).map (fun c => DefaultInitPlan.ctor c.id) |>.getD .impossible
  | .array e (some n) =>
      if defaultInit tbl e matches .impossible then .impossible
      else .array (List.replicate n (defaultInit tbl e))
  | .array _ none => .impossible
  | .scalar q => if q.ty == .fundamental .metaInfo then .metaZero else .noInit
  | .enum_ _ _ _ _ => .noInit
  | .initList _ => .impossible
  | .ref _ _ => .impossible

/-- Whether the semantic constraints of default-initializing an object of type
`T` are met: references cannot be so initialized ([dcl.init.general]/9), and a
const-qualified object must be of const-default-constructible type
([dcl.init.general]/7). -/
def defaultInitWellFormed (tbl : ClassTable) (T : InitType) : Bool :=
  !T.isReference && !(defaultInit tbl T matches .impossible) &&
    (!T.isConst || isConstDefaultConstructible tbl T)

/-- The elements of an array are each default-initialized with the plan of the
(hypothetical) element type when the constraints for that element are met;
otherwise the array's initialization is impossible. -/
theorem defaultInit_array_elem (tbl : ClassTable) (e : InitType) (n : Nat)
    (h : defaultInit tbl e ≠ .impossible) :
    defaultInit tbl (.array e (some n)) = .array (List.replicate n (defaultInit tbl e)) := by
  simp [defaultInit, h]

theorem defaultInit_array_impossible (tbl : ClassTable) (e : InitType) (n : Nat)
    (h : defaultInit tbl e = .impossible) :
    defaultInit tbl (.array e (some n)) = .impossible := by
  simp [defaultInit, h]

/-! ## Value-initialization ([dcl.init.general]/8) -/

/-- What value-initialization does. -/
inductive ValueInitPlan where
  /-- For a (possibly cv-qualified) class type: whether the object is first
  zero-initialized (the selected constructor is not user-provided), and the
  default-initialization then performed in all cases. -/
  | class_ (zeroFirst : Bool) (d : DefaultInitPlan)
  /-- An array: each element is value-initialized with the given plan. -/
  | array (elems : List ValueInitPlan)
  /-- Otherwise, the object is zero-initialized. -/
  | zero

mutual
  def ValueInitPlan.beqList : List ValueInitPlan → List ValueInitPlan → Bool
    | [], [] => true
    | a :: as, b :: bs => ValueInitPlan.beq a b && ValueInitPlan.beqList as bs
    | _, _ => false
  /-- Structural equality of plans. -/
  def ValueInitPlan.beq : ValueInitPlan → ValueInitPlan → Bool
    | .class_ z d, .class_ z' d' => z == z' && d == d'
    | .array as, .array bs => ValueInitPlan.beqList as bs
    | .zero, .zero => true
    | _, _ => false
end

instance : BEq ValueInitPlan := ⟨ValueInitPlan.beq⟩

/-- Value-initialization of an object of type `T` ([dcl.init.general]/8). -/
def valueInit (tbl : ClassTable) (T : InitType) : ValueInitPlan :=
  match T with
  | .class_ _ i _ =>
      .class_ ((tbl.selectDefaultCtor i).all fun c => !c.userProvided) (defaultInit tbl T)
  | .array e (some n) => .array (List.replicate n (valueInit tbl e))
  | .array _ none => .array []
  | _ => .zero

/-- Whether the semantic constraints of value-initializing an object of type
`T` are met ([dcl.init.general]/8–9). -/
def valueInitWellFormed (tbl : ClassTable) (T : InitType) : Bool :=
  !T.isReference &&
    match valueInit tbl T with
    | .class_ _ d => !(d matches .impossible) && (!T.isConst || isConstDefaultConstructible tbl T)
    | .array es => es.all fun p => match p with
      | .class_ _ d => !(d matches .impossible)
      | _ => true
    | _ => true

/-! ## Declarations without initializer ([dcl.init.general]/10–11) -/

/-- Copy-initialization or direct-initialization. -/
inductive InitKind where
  /-- [dcl.init.general]/13 -/
  | copy
  /-- [dcl.init.general]/14 -/
  | direct
  deriving Repr, DecidableEq, Inhabited

/-- How a declaration initializes its variable. -/
inductive InitializerKind where
  /-- An explicit initializer is present. -/
  | explicit
  /-- No initializer: the object is default-initialized ([dcl.init.general]/11). -/
  | defaultInit
  deriving Repr, DecidableEq

/-- Storage duration of a variable together with whether it is declared
`constexpr`, as [dcl.init.general]/2 needs. -/
structure VarDecl where
  /-- Type of the variable. -/
  ty : InitType
  storage : StorageDuration := .automatic
  /-- Declared with the `constexpr` specifier ([dcl.constexpr]). -/
  isConstexpr : Bool := false
  /-- The initializer, if any. -/
  initializer : Option Initializer := none
  /-- Whether the declaration is a definition ([basic.def]). -/
  isDefinition : Bool := true
  /-- Whether the declaration is a non-inline static data member declared
  inside the class ([class.static.data]). -/
  isInClassStaticDataMember : Bool := false

namespace VarDecl

/-- [dcl.init.general]/2: except for objects declared `constexpr`, an
initializer in the definition of a variable can consist of arbitrary
expressions involving literals and previously declared variables and
functions, regardless of the variable's storage duration. -/
def arbitraryInitializerAllowed (d : VarDecl) : Bool :=
  !d.isConstexpr

/-- [dcl.init.general]/11: if no initializer is specified for an object, the
object is default-initialized. -/
def initialization (d : VarDecl) : InitializerKind :=
  match d.initializer with
  | some _ => .explicit
  | none => .defaultInit

/-- [dcl.init.general]/22: a declaration that specifies the initialization of
a variable, whether from an explicit initializer or by default-initialization,
is the initializing declaration of that variable. -/
def isInitializingDeclaration (d : VarDecl) : Bool :=
  d.initializer.isSome || (d.isDefinition && !d.isInClassStaticDataMember)

/-- Whether the initialization called for by the declaration is well-formed. -/
def wellFormed (tbl : ClassTable) (d : VarDecl) : Bool :=
  match d.initializer with
  | some _ => arbitraryInitializerAllowed d
  | none => defaultInitWellFormed tbl d.ty

end VarDecl

/-! ## Syntactic contexts ([dcl.init.general]/1, /12, /13, /14) -/

/-- The syntactic contexts in which initialization occurs ([dcl.init.general]/1
and /13–14). -/
inductive InitContext where
  /-- The initializer follows a declarator in the `=` form of a
  `brace-or-equal-initializer`. -/
  | braceOrEqual
  /-- A `condition` ([stmt.select]) in the `=` form. -/
  | conditionEqual
  /-- Argument passing ([expr.call]). -/
  | argumentPassing
  /-- Function value return ([stmt.return]). -/
  | returnValue
  /-- Throwing an exception ([except.throw]). -/
  | throw_
  /-- Handling an exception ([except.handle]). -/
  | catch_
  /-- Aggregate member initialization other than by a
  `designated-initializer-clause`. -/
  | aggregateMember
  /-- A parenthesized `expression-list` initializer or a `braced-init-list`
  initializer ([dcl.init.general]/14). -/
  | directInitializer
  /-- A `new-initializer` ([expr.new]). -/
  | newInitializer
  /-- A `static_cast` expression ([expr.static.cast]). -/
  | staticCast
  /-- A functional notation type conversion ([expr.type.conv]). -/
  | functionalCast
  /-- The `braced-init-list` form of a `condition`. -/
  | conditionBraced
  /-- A default argument ([dcl.fct.default]). -/
  | defaultArgument
  /-- A `mem-initializer` ([class.base.init]). -/
  | memInitializer
  deriving Repr, DecidableEq, Inhabited

/-- The kind of initialization that occurs in a context: copy-initialization
([dcl.init.general]/13) or direct-initialization ([dcl.init.general]/14). -/
def InitContext.initKind : InitContext → InitKind
  | .braceOrEqual | .conditionEqual | .argumentPassing | .returnValue | .throw_ | .catch_ |
    .aggregateMember => .copy
  | .directInitializer | .newInitializer | .staticCast | .functionalCast | .conditionBraced => .direct
  | .defaultArgument => .copy
  | .memInitializer => .direct
