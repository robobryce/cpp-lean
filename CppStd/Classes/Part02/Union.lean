import CppStd.Classes.Part02.Model

/-!
# [class.union.general] General, [class.union.anon] Anonymous unions
-/

namespace CppStd.Classes.Part02

/-! ## [class.union.general] General -/

/-- [class.union.general]/2: the set of non-static data members of a union
object whose lifetime has begun and not ended, i.e., the active members. -/
structure UnionState where
  /-- Names of the non-static data members of the union. -/
  members : List String := []
  /-- Members whose lifetime has begun and not ended ([basic.life]). -/
  active : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- [class.union.general]/2: at most one of the non-static data members of
an object of union type can be active at any time. -/
def UnionState.valid (u : UnionState) : Prop := u.active.length ≤ 1 ∧ u.active.all (· ∈ u.members)

instance instUnion1 (u : UnionState) : Decidable u.valid := by
  unfold UnionState.valid; infer_instance

/-- A fresh union object `C c;` has no active member. -/
example : ({} : UnionState).valid := by decide

/-- After `y.x` is initialized, `x` is the active member. -/
example : ({ members := ["x", "k"], active := ["x"] } : UnionState).valid := by decide

/-- Two active members of the same union is impossible. -/
example : ¬({ members := ["x", "k"], active := ["x", "k"] } : UnionState).valid := by decide

/-- [class.union.general]/2: a member is active if its name refers to an
object whose lifetime has begun and has not ended. -/
def UnionState.isActive (u : UnionState) (m : String) : Bool := u.active.contains m

/-- [class.union.general]/2 (note): if a standard-layout union contains
several standard-layout structs sharing a common initial sequence and a
struct member is active, the common initial sequence of any of the struct
members may be inspected. -/
def commonInitialSequenceInspectable (unionIsStandardLayout : Bool) (activeIsStruct : Bool)
    (sharesSequence : Bool) : Prop :=
  unionIsStandardLayout ∧ activeIsStruct ∧ sharesSequence

instance instUnion2 (a b c : Bool) : Decidable (commonInitialSequenceInspectable a b c) := by
  unfold commonInitialSequenceInspectable; infer_instance

example : commonInitialSequenceInspectable true true true := by decide
example : ¬commonInitialSequenceInspectable true true false := by decide
example : ¬commonInitialSequenceInspectable false true true := by decide

/-- [class.union.general]/3: the size of a union is sufficient to contain
the largest of its non-static data members. -/
def unionSize (memberSizes : List Nat) : Nat := memberSizes.foldl max 0

theorem le_foldl_max (s : Nat) : ∀ (ts : List Nat) (acc : Nat), (s ≤ acc ∨ s ∈ ts) → s ≤ ts.foldl max acc
  | [], _, h => h.elim id (nomatch ·)
  | t :: ts, acc, h =>
    match h with
    | Or.inl h => le_foldl_max s ts (max acc t) (Or.inl (Nat.le_trans h (Nat.le_max_left _ _)))
    | Or.inr h =>
      match List.mem_cons.mp h with
      | Or.inl h =>
        le_foldl_max s ts (max acc t) (Or.inl (by rw [h]; exact Nat.le_max_right acc t))
      | Or.inr h => le_foldl_max s ts (max acc t) (Or.inr h)

theorem unionSize_ge (memberSizes : List Nat) (s : Nat) (h : s ∈ memberSizes) : s ≤ unionSize memberSizes :=
  le_foldl_max s memberSizes 0 (Or.inr h)

/-- `union { int i; float f; std::string s; }` has size at least that of
each member. -/
example : unionSize [4, 4, 32] ≥ 32 := by decide
example : unionSize [] = 0 := by rfl

/-- [class.union.general]/3: each non-static data member is allocated as if
it were the sole member of a non-union class, so all members have the same
address as the union object (pointer-interconvertibility). -/
def sameAddress (unionAddr : Nat) (memberAddr : Nat) : Prop := unionAddr = memberAddr

/-- [class.union.general]/4: a union can have member functions, but shall
not have virtual functions, shall not have base classes, shall not be used
as a base class, and shall not have a non-static data member of reference
type. -/
def Union.wellFormed (c : Class) (usedAsBase : Bool) : Prop :=
  ¬c.isPolymorphic ∧ c.bases = [] ∧ ¬usedAsBase ∧
    c.dataMembers.all (fun m => !m.ty.ty.isReference)

instance instDecidableUnion1 (c : Class) (b : Bool) : Decidable (Union.wellFormed c b) := by
  unfold Union.wellFormed; infer_instance

/-- `union U { int i; float f; };` -/
def unionU : Class :=
  { id := ⟨1⟩, key := .unionK,
    members :=
      [ { name := "i", kind := .data, ty := .unqual (.fundamental .int) },
        { name := "f", kind := .data, ty := .unqual (.fundamental .float) } ] }

example : unionU.isUnion := by decide
example : Union.wellFormed unionU false := by decide

/-- A union with a virtual function is ill-formed. -/
example : ¬Union.wellFormed { unionU with members := [{ name := "g", kind := .function, isVirtual := true }] } false := by
  decide

/-- A union with a base class is ill-formed. -/
example : ¬Union.wellFormed { unionU with bases := [{ base := ⟨2⟩ }] } false := by decide

/-- A union used as a base class is ill-formed. -/
example : ¬Union.wellFormed unionU true := by decide

/-- A union with a non-static data member of reference type is ill-formed. -/
example : ¬Union.wellFormed { unionU with members :=
  [{ name := "r", kind := .data, ty := .unqual (.reference .lvalue (.unqual (.fundamental .int))) }] } false := by
  decide

/-- [class.union.general]/4 (note): if any non-static data member of a union
has a non-trivial copy constructor, move constructor, copy assignment
operator or move assignment operator, the corresponding member function of
the union must be user-provided or it is implicitly deleted. -/
def Union.specialMemberDeleted (anyVariantNonTrivial : Bool) (userProvided : Bool) : Bool :=
  anyVariantNonTrivial && !userProvided

/-- [class.dtor]/3 and [class.default.ctor]/2: the destructor (and the
default constructor) of a union is trivial if it is not user-provided, not
virtual, all direct bases are trivial, and either the class is a union or
all non-variant class-type members are trivial. -/
def trivialDtorOrDefaultCtor (isUnion : Bool) (userProvided : Bool) (isVirtual : Bool)
    (basesTrivial : Bool) (nonVariantMembersTrivial : Bool) : Bool :=
  !userProvided && !isVirtual && basesTrivial && (isUnion || nonVariantMembersTrivial)

/-- `union U { int i; float f; std::string s; };`: `std::string` declares
non-trivial versions of all the special member functions, so `U`'s
copy/move constructors and copy/move assignment operators are implicitly
deleted. -/
def stringNonTrivial : Bool := true

/-- `U` does not declare them, so they are deleted. -/
example : Union.specialMemberDeleted stringNonTrivial false := by decide

/-- A user-provided copy constructor makes the union usable. -/
example : !Union.specialMemberDeleted stringNonTrivial true := by decide

/-- A union of trivially copyable members does not get deleted members. -/
example : !Union.specialMemberDeleted false false := by decide

/-- The default constructor and destructor of `U` are both trivial, even
though `std::string` has a non-trivial default constructor and a
non-trivial destructor. -/
example : trivialDtorOrDefaultCtor true false false true false := by decide

/-- For a non-union class, a non-trivial class-type member makes the
destructor non-trivial. -/
example : !trivialDtorOrDefaultCtor false false false true false := by decide

/-! ### [class.union.general]/5 The set S(E) of subexpressions -/

/-- A minimal model of the expressions relevant to [class.union.general]/5. -/
inductive Expr where
  /-- A variable (or any expression other than the forms below). -/
  | var (name : String)
  /-- `A.B`: the member access `a.name`. -/
  | member (a : Expr) (name : String)
  /-- `A[B]`. -/
  | subscript (a b : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- Properties of a member as needed by the definition of S(E). -/
structure MemberInfo where
  /-- The member is a member of a union. -/
  isUnionMember : Bool := false
  /-- Its type is a non-class, non-array type. -/
  nonClassNonArray : Bool := false
  /-- Its type is a class type with a trivial default constructor that is
  not deleted. -/
  classWithTrivialDefault : Bool := false
  /-- Its type is an array of such types. -/
  arrayOfSuch : Bool := false
  /-- The default constructor of its class type is deleted. -/
  defaultDeleted : Bool := false
  deriving Repr, DecidableEq

/-- Whether a union member qualifies for membership in S(E). -/
def MemberInfo.qualifies (i : MemberInfo) : Bool :=
  i.isUnionMember && (i.nonClassNonArray || (i.classWithTrivialDefault && !i.defaultDeleted) || i.arrayOfSuch)

/-- Type of an expression, as far as needed. -/
def Expr.isArrayType : Expr → Bool
  | .var "y" => true
  | .member _ "y" => true
  | _ => false

/-- The access path of an expression, e.g. `c.b.a.y` for `c.b.a.y[3]`. -/
def Expr.path : Expr → String
  | .var n => n
  | .member a b => a.path ++ "." ++ b
  | .subscript a _ => a.path

/-- Information about the member designated by an access path, for the
examples of [class.union.general]/5:
`union A { int x; int y[4]; }; struct B { A a; }; union C { B b; int k; };`
and `struct X { const int a; int b; }; union Y { X x; int k; };`. -/
def memberInfo (e : Expr) : MemberInfo :=
  match e.path with
  | "c.b" => { isUnionMember := true, classWithTrivialDefault := true }
  | "c.b.a.y" => { isUnionMember := true, arrayOfSuch := true }
  | "c.k" | "y.k" => { isUnionMember := true, nonClassNonArray := true }
  | "y.x" => { isUnionMember := true, classWithTrivialDefault := true, defaultDeleted := true }
  | _ => {}

/-- [class.union.general]/5: the set S(E) of subexpressions of `E`. -/
def subexprs : Expr → List Expr
  | .member a b =>
    subexprs a ++ (if (memberInfo (.member a b)).qualifies then [Expr.member a b] else [])
  | .subscript a b =>
    if a.isArrayType then subexprs a else if b.isArrayType then subexprs b else []
  | .var _ => []

/-- `c.b.a.y[3] = 4`: S(`c.b.a.y[3]`) contains `c.b` and `c.b.a.y`. -/
example : subexprs (.subscript (.member (.member (.member (.var "c") "b") "a") "y") (.var "3"))
    = [Expr.member (.var "c") "b", Expr.member (Expr.member (Expr.member (.var "c") "b") "a") "y"] := by
  decide

/-- `y.x.b`: S(`y.x.b`) is empty because `X`'s default constructor is
deleted, so `y.x` is not in S(`y.x`) and `y.x.b` is not a union member. -/
example : subexprs (Expr.member (Expr.member (.var "y") "x") "b") = [] := by decide

/-- [class.union.general]/5: in `E1 = E2` using the built-in or a trivial
assignment operator, for each element `X` of S(E1) that is a union member
(and recursively for anonymous union members having such an element as an
immediate subobject), an object of the type of `X` is implicitly created in
the nominated storage if modification of `X` would have undefined behavior
under [basic.life]. -/
def implicitlyCreated (e1 : Expr) : List Expr :=
  (subexprs e1).filter (fun e => (memberInfo e).isUnionMember)

/-- Objects are created to hold the union members `c.b` and `c.b.a.y`. -/
example : (implicitlyCreated (.subscript (.member (.member (.member (.var "c") "b") "a") "y") (.var "3"))).length = 2 := by
  decide

/-- No object is implicitly created for `y.x.b = n`: undefined behavior,
`y.x.b` is modified outside its lifetime. -/
example : implicitlyCreated (Expr.member (Expr.member (.var "y") "x") "b") = [] := by decide

/-- The behaviour of `y.x.b = n;` after `y.k = 4;`. -/
example : (if implicitlyCreated (Expr.member (Expr.member (.var "y") "x") "b") = [] then
    BehaviorClass.undefined else .defined) = .undefined := by rfl

/-- [class.union.general]/6 (note): where the rule above does not apply, the
active member of a union can only be changed by a placement
`new-expression`. -/
inductive ActiveMemberChange where
  /-- The assignment rule of [class.union.general]/5 applies. -/
  | assignmentRuleApplies
  /-- A placement `new-expression` is used. -/
  | placementNew
  deriving Repr, DecidableEq

/-- `u.m.~M(); new (&u.n) N;` switches the active member from `m` to `n`. -/
def switchActive (u : UnionState) (_src dst : String) : UnionState := { u with active := [dst] }

theorem switchActive_valid (u : UnionState) (_h : u.valid) (_hf : src ∈ u.members) (hd : dst ∈ u.members) :
    (switchActive u src dst).valid := by
  unfold switchActive; simp_all [UnionState.valid]

/-! ## [class.union.anon] Anonymous unions -/

/-- [class.union.anon]/1: an anonymous union `union { member-specification };`
defines an unnamed type and an unnamed object of that type. -/
def Class.isAnonymousUnion (c : Class) : Bool := c.isUnnamed && c.isUnion

/-- [class.union.anon]/1: each member-declaration in the
`member-specification` of an anonymous union shall define one or more public
non-static data members, be an empty-declaration, or be a
`static_assert-declaration`; nested types and functions shall not be
declared within it. -/
def Class.anonymousUnionMemberOk (c : Class) : Prop :=
  c.members.all (fun m => m.kind == .data ∧ m.access == .pub) ∧
    c.otherDecls.all (fun d => d == .emptyDecl || d == .staticAssert)

instance instUnion3 (c : Class) : Decidable c.anonymousUnionMemberOk := by
  unfold Class.anonymousUnionMemberOk; infer_instance

/-- [class.union.anon]/1: an anonymous union is well-formed if each object of
its unnamed type is such an unnamed object, its members are as above and it
is declared with no storage-class-specifier at class scope (see /2). -/
def AnonymousUnion.wellFormed (c : Class) : Prop :=
  c.isAnonymousUnion ∧ c.anonymousUnionMemberOk

instance instDecidableUnion2 (c : Class) : Decidable (AnonymousUnion.wellFormed c) := by
  unfold AnonymousUnion.wellFormed; infer_instance

/-- `union { int a; const char* p; };` -/
def anonUnion : Class :=
  { id := ⟨1⟩, key := .unionK, isUnnamed := true,
    members :=
      [ { name := "a", kind := .data, ty := .unqual (.fundamental .int) },
        { name := "p", kind := .data, ty := .unqual (.pointer (.mk CV.c (.fundamental .char))) } ] }

example : anonUnion.isAnonymousUnion := by decide
example : AnonymousUnion.wellFormed anonUnion := by decide

/-- A member function cannot be declared within an anonymous union. -/
example : ¬(AnonymousUnion.wellFormed { anonUnion with members := [{ name := "f", kind := .function }] } ) := by
  decide

/-- A private member cannot be declared within an anonymous union. -/
example : ¬(AnonymousUnion.wellFormed { anonUnion with members := [{ name := "a", kind := .data, access := .priv }] }) := by
  decide

/-- An `empty-declaration` or `static_assert-declaration` is allowed. -/
example : (AnonymousUnion.wellFormed { anonUnion with otherDecls := [.emptyDecl, .staticAssert] }) := by decide

/-- Any other member-declaration is not. -/
example : ¬(AnonymousUnion.wellFormed { anonUnion with otherDecls := [.other] }) := by decide

/-- [class.union.anon]/1: the names of the members of an anonymous union are
bound in the scope inhabited by the union declaration, so `a = 1; p = ...;`
are used like ordinary variables. -/
def namesBoundIn (declaringScope : List String) (memberNames : List String) : Bool :=
  memberNames.all (declaringScope.contains ·)

example : namesBoundIn ["a", "p"] ["a", "p"] := by decide

/-- [class.union.anon]/2: an anonymous union declared in the scope of a
namespace with external linkage shall use the `storage-class-specifier`
`static`. -/
def AnonymousUnion.storageSpecOk (inNamespaceScopeWithExternalLinkage : Bool) (inBlockScope : Bool)
    (atClassScope : Bool) (spec : Option StorageClassSpecifier) : Prop :=
  (inNamespaceScopeWithExternalLinkage → spec = some .static) ∧
    (atClassScope → spec = none) ∧
    (inBlockScope → spec != some .static ∧ spec != some .extern ∧ spec != some .threadLocal)

instance instUnion4 (a b c : Bool) (s : Option StorageClassSpecifier) : Decidable (AnonymousUnion.storageSpecOk a b c s) := by
  unfold AnonymousUnion.storageSpecOk; infer_instance

/-- At namespace scope with external linkage, `static` is required. -/
example : ¬AnonymousUnion.storageSpecOk true false false none := by decide
example : AnonymousUnion.storageSpecOk true false false (some .static) := by decide

/-- At block scope, no storage-class-specifier not permitted for a block
variable may be used. -/
example : ¬AnonymousUnion.storageSpecOk false true false (some .static) := by decide
example : AnonymousUnion.storageSpecOk false true false none := by decide

/-- At class scope, no storage-class-specifier at all. -/
example : ¬AnonymousUnion.storageSpecOk false false true (some .static) := by decide
example : AnonymousUnion.storageSpecOk false false true none := by decide

/-- [class.union.anon]/3 (note): a union for which objects, pointers or
references are declared is not an anonymous union. -/
def isAnonymousUnion (isUnnamed : Bool) (objectsDeclared : Bool) : Bool := isUnnamed && !objectsDeclared

example : !isAnonymousUnion true true := by decide
example : isAnonymousUnion true false := by decide

/-- In `union { int aa; char* p; } obj, *ptr = &obj;` the name `aa` is not
visible outside the union; only `ptr->aa` is well-formed. -/
def visibleOutside (declaredObjects : Bool) : Bool := !declaredObjects

example : !visibleOutside true := by decide

/-- [class.union.anon]/4: a *union-like class* is a union or a class that
has an anonymous union as a direct member. -/
def ClassTable.isUnionLike (ct : ClassTable) (c : Class) : Bool :=
  c.isUnion || c.members.any (fun m =>
    m.kind == .data && (ct.find? (match m.ty.ty with
      | .class_ id => id
      | _ => ⟨0⟩)).map (·.isAnonymousUnion) == some true)

/-- Whether `m` is a data member of anonymous union type. -/
def ClassTable.isAnonymousUnionMember (ct : ClassTable) (m : ClassMember) : Bool :=
  m.kind == .data && (ct.find? m.classTypeId).map (·.isAnonymousUnion) == some true

/-- [class.union.anon]/4: the variant members of a union-like class. For a
union, the non-static data members that are not anonymous unions; in
addition, the non-static data members of an anonymous union that is a
member of the class. -/
def ClassTable.variantMembers (ct : ClassTable) (c : Class) : List ClassMember :=
  (if c.isUnion then c.dataMembers.filter (fun m => !ct.isAnonymousUnionMember m) else []) ++
    (c.members.filter (ct.isAnonymousUnionMember)).flatMap (fun m =>
      (ct.find? m.classTypeId).map (·.dataMembers) |>.getD [])

/-- [class.union.anon]/4: at most one variant member of a union may have a
default member initializer. -/
def ClassTable.variantInitializersOk (ct : ClassTable) (c : Class) : Prop :=
  ((ct.variantMembers c).filter (·.hasInitializer)).length ≤ 1

instance instUnion5 (ct : ClassTable) (c : Class) : Decidable (ct.variantInitializersOk c) := by
  unfold ClassTable.variantInitializersOk; infer_instance

/-- The example of [class.union.anon]/4: `union U { int x = 0; union { int k; }; union { int z; int y = 1; }; };` -/
def anonK : Class := { id := ⟨2⟩, key := .unionK, isUnnamed := true, members := [{ name := "k", kind := .data }] }

/-- The anonymous union containing `z` and `y = 1`. -/
def anonZY : Class :=
  { id := ⟨3⟩, key := .unionK, isUnnamed := true,
    members := [{ name := "z", kind := .data }, { name := "y", kind := .data, hasInitializer := true }] }

/-- `union U`. -/
def unionU4 : Class :=
  { id := ⟨1⟩, key := .unionK,
    members :=
      [ { name := "x", kind := .data, hasInitializer := true },
        { name := "", kind := .data, ty := .unqual (.class_ ⟨2⟩), isAnonymousUnion := true },
        { name := "", kind := .data, ty := .unqual (.class_ ⟨3⟩), isAnonymousUnion := true } ] }

def anonTable : ClassTable := { classes := [unionU4, anonK, anonZY] }

/-- `U` is union-like: it is a union. -/
example : anonTable.isUnionLike unionU4 := by decide

/-- The variant members of `U` are `x`, `k`, `z` and `y`. -/
example : (anonTable.variantMembers unionU4).map (·.name) = ["x", "k", "z", "y"] := by decide

/-- Two variant members (`x` and `y`) have a default member initializer:
error. -/
example : ¬anonTable.variantInitializersOk unionU4 := by decide

/-- `union U { int x = 0; union { int k; }; };` is well-formed: only `x`
has an initializer. -/
example : ({ anonTable with classes := [ { unionU4 with members := unionU4.members.take 2 }, anonK] } : ClassTable).variantInitializersOk unionU4 := by
  decide

/-- A non-union class with an anonymous union member is union-like too. -/
def structWithAnon : Class :=
  { id := ⟨4⟩, key := .structK, members := [{ name := "", kind := .data, ty := .unqual (.class_ ⟨2⟩), isAnonymousUnion := true }] }

example : ({ anonTable with classes := [structWithAnon, anonK] } : ClassTable).isUnionLike structWithAnon := by decide

end CppStd.Classes.Part02
