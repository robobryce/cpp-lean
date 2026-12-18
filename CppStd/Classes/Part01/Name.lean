import CppStd.Classes.Part01.Prop
import CppStd.Classes.Part01.Pre

/-!
# [class.name] Class names
-/

namespace CppStd.Classes.Part01

/-! ## [class.name]/1 – a class definition introduces a new type -/

/-- [class.name]/1: "A class definition introduces a new type": two class
definitions introduce the same type only if they define the same class. -/
theorem classType_injective (id₁ id₂ : EntityId) : classType id₁ = classType id₂ ↔ id₁ = id₂ := by
  simp [classType]

/-- [class.name]/1 example: `struct X { int a; }; struct Y { int a; };` have identical member
lists but are different types, so `a1 = a2` and `a1 = a3` are type
mismatches. Assignment between objects of class type requires the same type. -/
def sameClassType (X Y : ClassShape) : Bool := X.id == Y.id

/-- [class.name]/1 example: `struct S { int a; }; struct S { int a; };` defines `S` twice:
ill-formed. A name may be defined by at most one class-specifier. -/
def singleDefinition (name : ClassName) (specs : List ClassSpecifier) : Requirement :=
  ⟨(specs.filter (fun s => s.head.name == some name && isClassDefinition s)).length ≤ 1, Conformance.illFormed⟩

/-- Overloads `int f(X); int f(Y);` are distinct overloads because the
parameter types differ. -/
def distinctOverloads (X Y : ClassShape) : Bool := !sameClassType X Y

/-- [class.name]/1 example checks. -/
private def exX : ClassShape := { id := EntityId.mk 1, members := [{ name := some "a", ty := .scalar (.mk {} (.fundamental .int)) }] }
private def exY : ClassShape := { id := EntityId.mk 2, members := [{ name := some "a", ty := .scalar (.mk {} (.fundamental .int)) }] }

example : exX.members = exY.members := by decide
example : !sameClassType exX exY = true := by decide
example : distinctOverloads exX exY = true := by decide
example : (singleDefinition (ClassName.identifier "S")
    [{ head := { key := ClassKey.struct, name := some (ClassName.identifier "S") } },
     { head := { key := ClassKey.struct, name := some (ClassName.identifier "S") } }]).holds = false := by
  simp [singleDefinition, isClassDefinition]
example : (singleDefinition (ClassName.identifier "S")
    [{ head := { key := ClassKey.struct, name := some (ClassName.identifier "S") } }]).holds = true := by
  simp [singleDefinition, isClassDefinition]

/-- [class.name]/1: a class definition introduces a type that is not any
fundamental type. -/
theorem classType_ne_fundamental (id : EntityId) (f : Fundamental) : classType id ≠ CppType.fundamental f := by
  simp [classType]

/-! ## [class.name]/2 – elaborated-type-specifier -/

/-- How a `class-key identifier` (elaborated-type-specifier or
class-head-name without a body) is processed. -/
inductive ElaboratedResult where
  /-- The identifier already names a class of a matching class-key: refers
  to that class ([basic.lookup.elab]). -/
  | refersTo (id : EntityId)
  /-- The identifier is not yet declared in the scope: it is declared as a
  class-name of the given class-key ([class.name]/2). -/
  | declares (key : ClassKey) (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- [class.name]/2: "An elaborated-type-specifier can also be used to declare
an identifier as a class-name." -/
def resolveElaborated (key : ClassKey) (n : String) (declared : List (String × EntityId)) :
    ElaboratedResult :=
  match declared.find? (·.1 == n) with
  | some (_, id) => .refersTo id
  | none => .declares key n

/-- A later elaborated-type-specifier for a name declared earlier is a
redeclaration that has no effect (it refers to the existing class). -/
example : resolveElaborated .struct "s" [("s", EntityId.mk 3)] = ElaboratedResult.refersTo (EntityId.mk 3) := by
  decide
example : resolveElaborated .struct "s" [] = ElaboratedResult.declares .struct "s" := by decide

/-- [class.name]/2: "Such declarations allow definition of classes that refer
to each other": `class Vector;` declared before `class Matrix` that names
`Vector` in a friend declaration, and vice versa. -/
def mutuallyReferencing (forward : List String) (matrixFriends : List String) (vectorFriends : List String) : Bool :=
  "Vector" ∈ forward && "Vector" ∈ matrixFriends && "Matrix" ∈ vectorFriends

/-- The [class.name]/2 example: `class Vector; class Matrix { friend Vector operator*(const Matrix&, const Vector&); };
class Vector { friend Vector operator*(const Matrix&, const Vector&); };` -/
example : mutuallyReferencing ["Vector"] ["Vector"] ["Matrix"] = true := by decide

/-- [class.name]/3: an elaborated-type-specifier used as a type-specifier
refers to an existing class of the given name, and may hide a non-class
declaration of the same name (`struct s* p = new struct s;` where the
parameter `s` of type `int` is a different entity). -/
def selectsClass (scopeBindings : List (String × ElaboratedResult)) (n : String) : Option EntityId :=
  match scopeBindings.filter (fun b => b.1 == n) with
  | [] => none
  | results =>
      match results.find? (fun r => match r.2 with | ElaboratedResult.refersTo _ => true | _ => false) with
      | some (_, ElaboratedResult.refersTo id) => some id
      | _ => none

/-- [class.name]/3 example: in `void g(int s) { struct s* p = new struct s; p->a = s; }` the
elaborated name `struct s` selects the global class even though `s` also
names the parameter. -/
example : selectsClass [("s", .refersTo (EntityId.mk 7))] "s" = some (EntityId.mk 7) := by decide

/-! ## [class.name]/4 – point of declaration -/

/-- [class.name]/4: "The declaration of a class name takes effect immediately
after the identifier is seen in the class definition or
elaborated-type-specifier": the index of the first token processed after the
declaration takes effect. -/
def pointOfDeclaration (tokens : List String) : Option Nat :=
  match tokens with
  | key :: _ident :: _ => if key ∈ ["class", "struct", "union"] then some 2 else none
  | _ => none

/-- [class.name]/4 example: in `class A * A;` the first `A` is the class name (in effect from
index 2) and the second `A`, at index 3, redefines the name as a variable. -/
example : pointOfDeclaration ["class", "A", "*", "A"] = some 2 := by decide
/-- Whether the identifier at index `i` is processed after the class name
took effect. -/
def afterPointOfDeclaration (tokens : List String) (i : Nat) : Bool :=
  match pointOfDeclaration tokens with
  | some p => p ≤ i
  | none => false

example : afterPointOfDeclaration ["class", "A", "*", "A"] 3 = true := by decide
example : afterPointOfDeclaration ["class", "A", "*", "A"] 1 = false := by decide

/-! ## [class.name]/5 – simple-template-id -/

/-- [class.name]/5: "A simple-template-id is only a class-name if its
template-name names a class template." -/
def isClassName (n : ClassName) (classTemplates : List String) : Bool :=
  match n with
  | .identifier _ => true
  | .simpleTemplateId t _ => t ∈ classTemplates

/-- A template-id whose template-name is not a class template (e.g. a
function template or alias) is not a class-name. -/
example : isClassName (.simpleTemplateId "vector" ["int"]) ["vector"] = true := by decide
example : isClassName (.simpleTemplateId "swap" ["int"]) ["vector"] = false := by decide
example : isClassName (.identifier "S") [] = true := by decide

end CppStd.Classes.Part01
