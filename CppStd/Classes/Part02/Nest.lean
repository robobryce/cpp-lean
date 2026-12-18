import CppStd.Classes.Part02.Model

/-!
# [class.nest] Nested class declarations
-/

namespace CppStd.Classes.Part02

/-- [class.nest]/1: a class declared within another class is a *nested*
class. -/
def Class.isNested (c : Class) : Bool := c.enclosing.isSome

/-- `c` is nested directly in `outer`. -/
def Class.isNestedIn (c : Class) (outer : ClassId) : Bool := c.enclosing == some outer

/-- The example of [class.nest]/1: `struct enclose { int x; static int s; struct inner { ... }; };`. -/
def enclose : Class :=
  { id := ⟨1⟩, key := .structK, members :=
      [ { name := "x", kind := .data, ty := .unqual (.fundamental .int) },
        { name := "s", kind := .staticData, ty := .unqual (.fundamental .int) } ] }

/-- `struct inner` nested in `enclose`. -/
def inner : Class := { id := ⟨2⟩, key := .structK, enclosing := some ⟨1⟩ }

example : inner.isNested := by decide
example : inner.isNestedIn ⟨1⟩ := by decide
example : !enclose.isNested := by decide

/-- The names declared in a scope, used for lookup. -/
def namesDeclaredIn : String → List String
  | "enclose" => ["x", "s", "inner"]
  | "inner" => ["f", "g"]
  | _ => []

/-- The global namespace scope of the example declares `x` and `y`. -/
def globalScope : List String := ["x", "y"]

/-- [expr.prim.id] (note in [class.nest]/1): a non-static member can only be
used in the body of a non-static member function or where an object operand
is available (`p->x`, `p.x`). -/
def MemberUse.needsObject (m : ClassMember) : Bool := m.kind == .data

/-- Whether a use of member `m` is well-formed in a given context. -/
def MemberUse.wellFormed (m : ClassMember) (viaObject : Bool) : Prop :=
  !MemberUse.needsObject m ∨ viaObject

instance instDecidableNest1 (m : ClassMember) (b : Bool) : Decidable (MemberUse.wellFormed m b) := by
  unfold MemberUse.wellFormed; infer_instance

/-- `x = i;` inside `inner::f` without an object: error. -/
example : ¬MemberUse.wellFormed (enclose.members[0]!) false := by decide

/-- `s = i;`: `s` is a static member; no object needed. -/
example : MemberUse.wellFormed (enclose.members[1]!) false := by decide

/-- `p->x = i;` in `inner::g(enclose* p, int i)`: OK, assigns `enclose::x`. -/
example : MemberUse.wellFormed (enclose.members[0]!) true := by decide

/-- The context in which a member name is used ([expr.prim.id],
[basic.def.odr]): whether an object is available and whether the operand is
unevaluated. -/
structure UseContext where
  /-- The name is used with an object expression (`p->x`, `p.x`, or inside a
  non-static member function with `this`). -/
  hasObject : Bool := false
  /-- The operand is an unevaluated operand (`sizeof`, `decltype`, ...). -/
  unevaluated : Bool := false
  deriving Repr, DecidableEq

/-- `int a = sizeof(x);` is well-formed: the operand of `sizeof` is an
unevaluated operand, so naming `enclose::x` without an object is allowed. -/
def MemberUse.wellFormedIn (m : ClassMember) (ctx : UseContext) : Prop :=
  !MemberUse.needsObject m ∨ ctx.hasObject ∨ ctx.unevaluated

instance instDecidableNest2 (m : ClassMember) (ctx : UseContext) : Decidable (MemberUse.wellFormedIn m ctx) := by
  unfold MemberUse.wellFormedIn; infer_instance

/-- `sizeof(x)` in `inner::f`: OK. -/
example : MemberUse.wellFormedIn (enclose.members[0]!) { unevaluated := true } := by decide

/-- `x = i;` in `inner::f` without an object: error. -/
example : ¬MemberUse.wellFormedIn (enclose.members[0]!) {} := by decide

/-- `p->x = i;`: OK. -/
example : MemberUse.wellFormedIn (enclose.members[0]!) { hasObject := true } := by decide

/-- An unevaluated operand does not make an odr-use; a use that does is
subject to [basic.def.odr]. -/
def MemberUse.isOdrUse (m : ClassMember) (ctx : UseContext) : Bool :=
  MemberUse.needsObject m && !ctx.unevaluated


/-- `class E { class I1; class I2; class I1 { }; }; class E::I2 { };` -/
def nestE : Class :=
  { id := ⟨1⟩,
    members :=
      [ { name := "I1", kind := .nestedClass, ty := .unqual (.class_ ⟨2⟩) },
        { name := "I2", kind := .nestedClass, ty := .unqual (.class_ ⟨3⟩) } ] }
/-- `class E::I1 { };` is defined inside `E` (after its forward declaration). -/
def nestI1 : Class := { id := ⟨2⟩, enclosing := some ⟨1⟩ }
/-- `class E::I2 { };` is defined at namespace scope. -/
def nestI2 : Class := { id := ⟨3⟩, enclosing := none }
def nestTable : ClassTable := { classes := [nestE, nestI1, nestI2] }

/-- The scopes of the example ([basic.lookup.unqual]), innermost first. -/
inductive Scope where
  /-- The body of `enclose::inner` or one of its members. -/
  | inner
  /-- The body of `enclose`. -/
  | enclose
  /-- The enclosing namespace. -/
  | namespace
  deriving Repr, DecidableEq

/-- The names declared in a scope. -/
def Scope.names : Scope → List String
  | .inner => namesDeclaredIn "inner"
  | .enclose => namesDeclaredIn "enclose"
  | .namespace => globalScope

/-- Whether `outer` encloses `inner` (or they are the same scope). -/
def Scope.encloses (outer : Scope) (inner : Scope) : Bool :=
  match outer, inner with
  | .namespace, _ => true
  | .enclose, .inner | .enclose, .enclose => true
  | .inner, .inner => true
  | _, _ => false

/-- The lookup chain from a scope: the scopes it encloses, innermost first. -/
def Scope.chain : Scope → List Scope
  | .inner => [.inner, .enclose, .namespace]
  | .enclose => [.enclose, .namespace]
  | .namespace => [.namespace]

example : Scope.chain .inner == [.inner, .enclose, .namespace] := by decide
example : Scope.chain .namespace == [.namespace] := by decide

/-- Exactly the scopes enclosing `scope` are on its lookup chain. -/
theorem Scope.mem_chain_iff (scope s : Scope) : s ∈ Scope.chain scope ↔ s.encloses scope := by
  cases scope <;> cases s <;> decide

/-- [class.nest]/1: a nested class is a member and has the same access
rights as other members; unqualified lookup from a scope searches the
enclosing scopes innermost first ([basic.lookup.unqual]). -/
def visibleUnqualified (scope : Scope) (name : String) : Bool :=
  ((Scope.chain scope).find? (fun s => (Scope.names s).contains name)).isSome

/-- `inner* p = 0;` at namespace scope is an error: `inner` is not visible
by unqualified lookup outside `enclose`; it must be qualified as
`enclose::inner`. -/
example : !visibleUnqualified .namespace "inner" := by decide

/-- Inside `enclose`, `inner` is found. -/
example : visibleUnqualified .enclose "inner" := by decide

/-- `x` inside `inner` resolves to `enclose::x`, which hides the global `x`;
`s` names the static member `enclose::s`; `f` is found in `inner` itself;
`y` is not declared in any enclosing class scope, so lookup proceeds to the
global scope. -/
def resolvedScope (scope : Scope) (name : String) : Option Scope :=
  (Scope.chain scope).find? (fun s => (Scope.names s).contains name)

example : resolvedScope .inner "x" == some .enclose := by decide
example : resolvedScope .inner "y" == some .namespace := by decide
example : (resolvedScope .inner "nope").isNone := by decide

/-- Where a nested class is defined ([class.nest]/2, note): inside the
enclosing class or in an enclosing namespace scope. -/
inductive DefinitionContext where
  /-- Defined inside the enclosing class. -/
  | inEnclosingClass
  /-- Defined in an enclosing namespace scope. -/
  | inEnclosingNamespace
  deriving Repr, DecidableEq

/-- The definition context of a class: a class whose `enclosing` is some
class is defined within it; otherwise it is defined at namespace scope. -/
def Class.definitionContext (c : Class) : DefinitionContext :=
  if c.enclosing.isSome then .inEnclosingClass else .inEnclosingNamespace

/-- Both contexts are permitted for the definition of a nested class
([class.nest]/2: "a nested class can be defined ... either in the enclosing
class or in an enclosing namespace scope"). -/
def DefinitionContext.nestedClassAllowed (ctx : DefinitionContext) : Bool :=
  match ctx with
  | .inEnclosingClass | .inEnclosingNamespace => true

/-- `I1` is defined inside `E`, `I2` in the enclosing namespace; both allowed. -/
example : nestI1.definitionContext == .inEnclosingClass := by decide
example : nestI2.definitionContext == .inEnclosingNamespace := by decide
example : nestI1.definitionContext.nestedClassAllowed && nestI2.definitionContext.nestedClassAllowed := by decide

/-- A class is nested in some class of the table iff its definition context is
inside the enclosing class. -/
theorem Class.definitionContext_eq_enclosingClass_iff (c : Class) :
    c.definitionContext = .inEnclosingClass ↔ c.enclosing.isSome = true := by
  simp only [Class.definitionContext]
  cases c.enclosing.isSome <;> simp

/-- Member functions and static data members of a nested class can likewise
be defined in the nested class or in an enclosing namespace scope
([class.nest]/2). `int enclose::inner::x = 1; void enclose::inner::f(int i)
{ }`: the qualified-id names the nested class member. -/
def qualifiedMemberName (outer : String) (nested : String) (member : String) : String :=
  outer ++ "::" ++ nested ++ "::" ++ member

example : qualifiedMemberName "enclose" "inner" "x" = "enclose::inner::x" := by rfl

/-- [class.nest]/2: each nested class of `E` is defined exactly once, either
in the enclosing class or in an enclosing namespace; a nested class first
declared (forward-declared) in `E` may be defined later. -/
def ClassTable.nestedDefinitionsOk (ct : ClassTable) (E : ClassId) : Prop :=
  (ct.membersOf E).all (fun m => m.kind != .nestedClass ||
    (ct.classes.filter (fun c => c.id == m.classTypeId)).length = 1 ∧
      ((ct.find? m.classTypeId).map (fun c => c.enclosing == some E) == some true ||
        (ct.find? m.classTypeId).map (·.enclosing) == some none))

instance instNest1 (ct : ClassTable) (E : ClassId) : Decidable (ct.nestedDefinitionsOk E) := by
  unfold ClassTable.nestedDefinitionsOk; infer_instance

/-- `I1` is defined inside `E` and `I2` outside; each is defined once. -/
example : nestTable.nestedDefinitionsOk ⟨1⟩ := by decide

/-- A nested class defined twice is ill-formed. -/
example : ¬({ nestTable with classes := [nestE, nestI1, nestI2, nestI1] } : ClassTable).nestedDefinitionsOk ⟨1⟩ := by
  decide

/-- [class.nest]/3: a friend function defined within a nested class has no
special access rights to members of an enclosing class: its friendship
grants access only to the nested class. -/
def FriendAccess.grants (friendOf : ClassId) (target : ClassId) : Bool := friendOf == target

/-- A friend defined in `inner` (friend of `inner`) has no access to
`enclose`'s private members. -/
example : !FriendAccess.grants ⟨2⟩ ⟨1⟩ := by decide

/-- It does have access to `inner`'s members. -/
example : FriendAccess.grants ⟨2⟩ ⟨2⟩ := by decide

end CppStd.Classes.Part02
