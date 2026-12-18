import CppStd.Classes.Part02.Model

/-!
# [class.local] Local classes
-/

namespace CppStd.Classes.Part02

/-- [class.local]/1: a class is a *local class* if its declaration inhabits
a block scope or it is a nested class of a local class. -/
def ClassTable.isLocal (ct : ClassTable) (c : Class) : Bool :=
  c.inBlockScope || (c.enclosing.map (fun e => (ct.find? e).map (·.inBlockScope) == some true) == some true)

/-- Kinds of local entities of the enclosing function in the example. -/
structure LocalEntity where
  /-- `static int s;`, `extern int q();`, `::x` are odr-usable. -/
  odrUsable : Bool := false
  deriving Repr, DecidableEq

/-- [class.local]/1 (note): a declaration in a local class cannot odr-use a
local entity from an enclosing scope. -/
def OdrUse.allowed (isOdrUse : Bool) (entity : LocalEntity) : Prop :=
  !isOdrUse ∨ entity.odrUsable

instance instLocal1 (b : Bool) (e : LocalEntity) : Decidable (OdrUse.allowed b e) := by
  unfold OdrUse.allowed; infer_instance

/-- The entities of the example. -/
def localX : LocalEntity := {}  -- `int x;` of the block
def staticS : LocalEntity := { odrUsable := true }
def globalX : LocalEntity := { odrUsable := true }
def externQ : LocalEntity := { odrUsable := true }
def constN : LocalEntity := {}  -- `const int N = 5;`
def bindingY : LocalEntity := {}  -- structured binding `y`

/-- `int g() { return x; }`: error, odr-use of non-odr-usable `x`. -/
example : ¬OdrUse.allowed true localX := by decide

/-- `int h() { return s; }`: OK. -/
example : OdrUse.allowed true staticS := by decide

/-- `int k() { return ::x; }`: OK. -/
example : OdrUse.allowed true globalX := by decide

/-- `int l() { return q(); }`: OK. -/
example : OdrUse.allowed true externQ := by decide

/-- `int m() { return N; }`: OK, not an odr-use (constant). -/
example : OdrUse.allowed false constN := by decide

/-- `int* n() { return &N; }`: error, odr-use of `N`. -/
example : ¬OdrUse.allowed true constN := by decide

/-- `int p() { return y; }`: error, odr-use of the structured binding. -/
example : ¬OdrUse.allowed true bindingY := by decide



/-- `struct local { ... };` in `f`. -/
def localClass : Class := { id := ⟨1⟩, key := .structK, inBlockScope := true }

/-- The table of the example. -/
def localTable : ClassTable := { classes := [localClass] }

example : localTable.isLocal localClass := by decide

/-- A nested class of a local class is also local. -/
def nestedInLocal : Class := { id := ⟨2⟩, key := .structK, enclosing := some ⟨1⟩ }

example : localTable.isLocal nestedInLocal := by decide

/-- The scopes of the example: the body of `f` and the namespace. -/
inductive LocalScope where
  | blockOfF
  | namespace
  deriving Repr, DecidableEq

/-- Unqualified lookup finds a class declared in a scope only from within
that scope or a scope nested in it ([basic.lookup]). -/
def LocalScope.contains (s : LocalScope) (decl : Class) : Bool :=
  (decl.inBlockScope && s == .blockOfF) || (!decl.inBlockScope && s == .namespace)

/-- [class.local]/1: `local* p = 0;` at namespace scope is an error: `local`
is declared in the block scope of `f` and is not found from the namespace. -/
example : !(LocalScope.namespace.contains localClass) := by decide

/-- Inside `f`, after the declaration, `local` is found. -/
example : LocalScope.blockOfF.contains localClass := by decide

/-- A class declared at namespace scope is not visible in `f` if `f` precedes it. -/
def laterClass : Class := { localClass with inBlockScope := false }

example : LocalScope.namespace.contains laterClass := by decide

/-- [class.local]/2: an enclosing function has no special access to members
of the local class; it obeys the usual access rules. -/
def EnclosingFunction.access (memberAccess : Access) : Prop := memberAccess = .pub

instance instLocal2 (a : Access) : Decidable (EnclosingFunction.access a) := by
  unfold EnclosingFunction.access; infer_instance

/-- A private member of a local class is not accessible to the enclosing
function. -/
example : ¬EnclosingFunction.access .priv := by decide

/-- [class.local]/2: member functions of a local class shall be defined
within their class definition, if defined at all. -/
def LocalMemberFunction.definitionOk (definedOutside : Bool) : Prop := ¬definedOutside

instance instLocal3 (b : Bool) : Decidable (LocalMemberFunction.definitionOk b) := by
  unfold LocalMemberFunction.definitionOk; infer_instance

/-- [class.local]/3: a member of a local class `X` shall be declared only in
the definition of `X` or, if the member is an enumeration or a nested
class, in the nearest enclosing block scope of `X`. -/
def LocalMember.declarationOk (kind : MemberKind) (inClass : Bool) (inNearestBlock : Bool) : Prop :=
  inClass ∨ ((kind == .enumeration || kind == .nestedClass) && inNearestBlock)

instance instLocal4 (k : MemberKind) (a b : Bool) : Decidable (LocalMember.declarationOk k a b) := by
  unfold LocalMember.declarationOk; infer_instance

/-- A static data member declared outside the class: not allowed. -/
example : ¬LocalMember.declarationOk .staticData false true := by decide

/-- An enumeration in the nearest enclosing block scope: OK. -/
example : LocalMember.declarationOk .enumeration false true := by decide

/-- A nested class of a local class defined in the block: OK. -/
example : LocalMember.declarationOk .nestedClass false true := by decide

/-- A local class with a static data member is ill-formed. -/
def LocalClass.wellFormed (ct : ClassTable) (c : Class) : Prop :=
  ct.isLocal c → !(c.members.any (·.kind == .staticData))

instance instDecidableLocal1 (ct : ClassTable) (c : Class) : Decidable (LocalClass.wellFormed ct c) := by
  unfold LocalClass.wellFormed; infer_instance

/-- `struct local { ... };` declares no static data member. -/
example : LocalClass.wellFormed localTable localClass := by decide

/-- A static data member in a local class is ill-formed. -/
example : ¬LocalClass.wellFormed localTable { localClass with members := [{ name := "s", kind := .staticData }] } := by
  decide

/-- The rule does not apply to a non-local class. -/
example : LocalClass.wellFormed localTable { localClass with inBlockScope := false, members := [{ name := "s", kind := .staticData }] } := by
  decide

end CppStd.Classes.Part02
