import CppStd.Intro.Part01.Defs.Types
import CppStd.Intro.Part01.Defs.Behavior

/-!
# Library terms of [intro.defs]
-/

namespace CppStd.Intro.Part01

/-! ## [defns.character], [defns.character.container] -/

/-- [defns.character] *character* (library): an object which, when treated
sequentially, can represent text. A type represents text when there is an
encoding of text into sequences of its values and a decoding back, a round
trip ([strings], [localization], [input.output], [re]). -/
structure CharacterType (α : Type) where
  /-- Encoding of text into a sequence of values. -/
  encode : String → List α
  /-- Decoding of a sequence of values into text. -/
  decode : List α → Option String
  /-- Round trip: encoded text decodes to the same text. -/
  roundTrip : ∀ s, decode (encode s) = some s

/-- `char` objects represent text ([basic.fundamental]); the note to the
definition stresses that the term is not limited to such types. -/
def charCharacterType : CharacterType Char where
  encode := String.toList
  decode := fun cs => some (String.ofList cs)
  roundTrip := fun s => by simp [String.ofList_toList]

/-- A type of strings themselves also represents text. -/
def stringCharacterType : CharacterType String where
  encode := fun s => [s]
  decode := fun cs => cs[0]?
  roundTrip := fun s => by simp

/-- [defns.character.container] *character container type* (library): class or
a type used to represent a character: a type with a `char_traits`-style
description of the character type it represents. -/
structure CharacterTraits (C : Type) (α : Type) where
  /-- The type of characters represented by the container. -/
  charType : CharacterType α
  /-- The container's relation to the character type. -/
  container : List α → C

/-- [defns.character.container] note: it is used for one of the template
parameters of `char_traits` and the class templates that use that (string,
iostream, regular expression class templates). -/
structure CharacterContainerUser where
  /-- Class templates parameterized on a character container type. -/
  users : List String

#guard ({ users := ["basic_string", "basic_ostream", "basic_regex"] } : CharacterContainerUser).users.length == 3

/-- The term does not mean only `char`, `char8_t`, `char16_t`, `char32_t`
and `wchar_t` objects: any type that provides the definitions specified in
[strings], [localization], [input.output], or [re] represents characters. -/
theorem CharacterType.isCharacterType {α : Type} (C : CharacterType α) (s : String) :
    C.decode (C.encode s) = some s := C.roundTrip s

/-! ## [defns.component] component -/

/-- An entity of the \Cpp standard library in the model. -/
structure LibEntity where
  /-- Name of the entity. -/
  name : String
  /-- The class, if any, of which the entity is a member. -/
  memberOf : Option String
  /-- Types named in the entity's parameter-type-list or return type. -/
  relatedTypes : List String
  deriving Repr, DecidableEq, Inhabited

/-- Entities are directly related as members, parameters, or return types. -/
def LibEntity.directlyRelated (a b : LibEntity) : Bool :=
  a.memberOf == some b.name || b.memberOf == some a.name ||
    a.relatedTypes.contains b.name || b.relatedTypes.contains a.name

/-- [defns.component] *component* (library): group of library entities directly
related as members, parameters, or return types. -/
structure Component where
  /-- The group of entities. -/
  entities : List LibEntity
  /-- Every entity of the group is directly related to another one, or is the
  whole component. -/
  related : ∀ a ∈ entities, ∃ b ∈ entities, b ≠ a ∧ a.directlyRelated b

/-- Example of [defns.component]: the string component: the class template
`basic_string` and the non-member function templates that operate on strings. -/
def basicString : LibEntity := { name := "basic_string", memberOf := none, relatedTypes := [] }

def stringOperators : List LibEntity :=
  [ { name := "operator+", memberOf := none, relatedTypes := ["basic_string"] },
    { name := "operator==", memberOf := none, relatedTypes := ["basic_string"] },
    { name := "erase", memberOf := some "basic_string", relatedTypes := [] } ]

def stringComponent : Component :=
  { entities := basicString :: stringOperators, related := by decide }

-- Every entity of the string component is directly related to another
-- entity of the component.
#guard stringComponent.entities.all fun a => stringComponent.entities.any fun b =>
  b != a && a.directlyRelated b

/-! ## [defns.default.behavior.impl] default behavior -/

/-- [defns.default.behavior.impl] *default behavior* (library implementation):
specific behavior provided by the implementation, within the scope of the
required behavior. -/
structure RequiredBehavior where
  /-- Behaviors within the scope of the required behavior. -/
  scope : String → Prop
  /-- The implementation provides one specific behavior. -/
  provided : String → Prop
  /-- The default behavior is within the scope. -/
  withinScope : ∀ b, provided b → scope b

/-- A default behavior of the implementation: a behavior it provides within
the scope of the required behavior. -/
def RequiredBehavior.isDefault (R : RequiredBehavior) (b : String) : Prop := R.provided b

/-- Default behavior is within the scope of the required behavior. -/
theorem RequiredBehavior.scope_of_isDefault {R : RequiredBehavior} {b : String}
    (h : R.isDefault b) : R.scope b := R.withinScope b h

/-! ## [defns.expression.equivalent] expression-equivalent -/

/-- The effects of evaluating an expression of the model: the calls made; a
`throw` and the reads of variables produce no effects of their own. -/
def AExpr.effects : AExpr → List Effect
  | .lit _ => []
  | .var _ => []
  | .add a b => AExpr.effects a ++ AExpr.effects b
  | .call f a => { name := "call " ++ f } :: AExpr.effects a
  | .throwE a => { name := "throw" } :: AExpr.effects a

/-- Whether an expression is potentially-throwing ([expr.pre]). -/
def AExpr.potentiallyThrowing : AExpr → Bool
  | .lit _ => false
  | .var _ => false
  | .add a b => AExpr.potentiallyThrowing a || AExpr.potentiallyThrowing b
  | .call _ _ => true
  | .throwE _ => true

/-- Value of an expression of the model in an environment of variables. -/
def AExpr.value (env : String → Int) : AExpr → Int
  | .lit n => n
  | .var x => env x
  | .add a b => AExpr.value env a + AExpr.value env b
  | .call _ a => AExpr.value env a
  | .throwE _ => 0

/-- [defns.expression.equivalent] *expression-equivalent* (library): expressions
that all have the same effects, either are all potentially-throwing or are all
not potentially-throwing, and either are all constant subexpressions or are all
not constant subexpressions. -/
def ExpressionEquivalent (F : FunctionDecls) (es : List AExpr) : Prop :=
  ∀ e ∈ es, ∀ e' ∈ es, e.effects = e'.effects ∧
    e.potentiallyThrowing = e'.potentiallyThrowing ∧
    ((evalConst F e ≠ none) = (evalConst F e' ≠ none))

/-- Example of [defns.expression.equivalent]: for a value `x` of type `int`
and a function `f` accepting integer arguments, `f(x + 2)`, `f(2 + x)` and
`f(1 + x + 1)` are expression-equivalent: same effects, all potentially
throwing (they call `f`), none constant subexpressions (`x` is not constant). -/
def exampleEquivalent : List AExpr :=
  [.call "f" (.add (.var "x") (.lit 2)), .call "f" (.add (.lit 2) (.var "x")),
    .call "f" (.add (.lit 1) (.add (.var "x") (.lit 1)))]

theorem exampleEquivalent_expressionEquivalent (F : FunctionDecls) :
    ExpressionEquivalent F exampleEquivalent := by
  unfold ExpressionEquivalent
  intro e he e' he'
  simp only [exampleEquivalent, List.mem_cons, List.mem_singleton, List.not_mem_nil, false_or,
    or_false] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
    simp only [AExpr.effects, AExpr.potentiallyThrowing, Effect.mk.injEq, List.append_nil,
      List.cons_append, List.singleton_append, evalConst] <;> decide

/-- The three arguments have the same value in every environment. -/
theorem exampleArgs_value (env : String → Int) :
    ((AExpr.var "x").add (.lit 2)).value env = ((AExpr.lit 2).add (.var "x")).value env ∧
    ((AExpr.var "x").add (.lit 2)).value env =
      ((AExpr.lit 1).add ((AExpr.var "x").add (.lit 1))).value env := by
  simp only [AExpr.value]
  simp [Int.add_comm, Int.add_left_comm, Int.add_assoc]

/-- Two expression-equivalent expressions have the same effects. -/
theorem effects_eq_of_expressionEquivalent {F : FunctionDecls} {e e' : AExpr}
    (h : ExpressionEquivalent F [e, e']) : e.effects = e'.effects :=
  (h e List.mem_cons_self e' (List.mem_cons.2 (Or.inr List.mem_cons_self))).1

/-! ## [defns.handler], [defns.replacement], [defns.reserved.function],
[defns.required.behavior] -/

/-- Who provides the definition of a library function. -/
inductive Provider where
  /-- Defined by the implementation. -/
  | implementation
  /-- Defined by a \Cpp program. -/
  | program
  deriving Repr, DecidableEq, Inhabited

/-- A function specified in the library clauses. -/
structure LibFunction where
  name : String
  /-- Whether the function is specified as part of the \Cpp standard library. -/
  specifiedInLibrary : Bool
  /-- Whether the function is defined by the implementation. -/
  definedByImplementation : Bool
  /-- Whether a \Cpp program provides a definition for the function. -/
  definedByProgram : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [defns.reserved.function] *reserved function* (library): function,
specified as part of the \Cpp standard library, that is defined by the
implementation. -/
def LibFunction.isReserved (f : LibFunction) : Prop :=
  f.specifiedInLibrary = true ∧ f.definedByImplementation = true

/-- [defns.handler] *handler function* (library): non-reserved function whose
definition may be provided by a \Cpp program. -/
def LibFunction.isHandler (f : LibFunction) : Prop :=
  ¬ f.isReserved ∧ f.definedByImplementation = false

/-- [defns.replacement] *replacement function* (library): non-reserved function
whose definition is provided by a \Cpp program. -/
def LibFunction.isReplacement (f : LibFunction) : Prop :=
  ¬ f.isReserved ∧ f.definedByProgram = true

/-- A reserved function is neither a handler nor a replacement function. -/
theorem not_isHandler_of_isReserved {f : LibFunction} (h : f.isReserved) : ¬ f.isHandler :=
  fun hh => hh.1 h

theorem not_isReplacement_of_isReserved {f : LibFunction} (h : f.isReserved) :
    ¬ f.isReplacement := fun hr => hr.1 h

/-- A replacement function is a handler function: it may be provided by a
program and is not reserved. -/
theorem not_isReserved_of_isReplacement {f : LibFunction} (h : f.isReplacement) :
    ¬ f.isReserved := h.1

/-- Note to [defns.replacement]: only one definition for such a function is in
effect for the duration of the program's execution, as the result of creating
the program ([lex.phases]) and resolving the definitions of all translation
units ([basic.link]). -/
structure ProgramDefinitions where
  /-- Definitions provided by the program, per translation unit. -/
  perTranslationUnit : List (List LibFunction)
  /-- Resolving the definitions leaves at most one definition in effect for
  each function. -/
  atMostOneInEffect : ∀ f, (perTranslationUnit.flatten.filter (·.name == f)).length ≤ 1

/-- All definitions in effect come from some translation unit. -/
theorem ProgramDefinitions.mem_of_inEffect {D : ProgramDefinitions} {f : LibFunction}
    (h : f ∈ D.perTranslationUnit.flatten) : ∃ tu ∈ D.perTranslationUnit, f ∈ tu := by
  simp only [List.mem_flatten] at h
  exact h

/-- [defns.required.behavior] *required behavior* (library): description of
replacement function and handler function semantics applicable to both the
behavior provided by the implementation and the behavior of any such function
definition in the program. -/
structure RequiredFunctionBehavior where
  /-- The required semantics, as a predicate on a run of the function. -/
  required : String → Prop
  /-- Applicable to the implementation's version and the program's. -/
  appliesToBoth : Bool
  /-- The description applies to both providers. -/
  both : appliesToBoth = true

/-- Note to [defns.required.behavior]: if such a function defined in a \Cpp
program fails to meet the required behavior when it executes, the behavior is
undefined. -/
def RequiredFunctionBehavior.fails (R : RequiredFunctionBehavior) (f : LibFunction)
    (run : String) : Prop := ¬ R.required run ∧ f.isHandler ∨ f.isReplacement

/-- A run of a handler or replacement function defined by the program that
fails the required behavior exhibits behavior for which this document imposes
no requirements: undefined behavior. -/
def RequiredFunctionBehavior.undefinedOnFailure (R : RequiredFunctionBehavior) (f : LibFunction) :
    Prop := ∀ run, ¬ R.required run → f.definedByProgram →
      ¬ BehaviorDescription.isDefined
        { forWellFormedProgram := true, imposesRequirements := false, dependsOnImplementation := false,
          dependsOnLocale := false, recommendedToDiagnose := false, documentation := .notRequired,
          rangeDelineated := false }

theorem RequiredFunctionBehavior.isDefined_iff {b : BehaviorDescription} :
    b.isDefined ↔ b.imposesRequirements = true := Iff.rfl

/-! ## [defns.modifier], [defns.observer] -/

/-- The kind of a class member function. -/
inductive MemberKind where
  /-- A constructor. -/
  | constructor
  /-- A destructor. -/
  | destructor
  /-- A copy- or move-assignment operator. -/
  | assignmentOp
  /-- Any other member function. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A class member function of the model. -/
structure MemberFunction where
  /-- Kind of the function. -/
  kind : MemberKind
  /-- Whether the function alters the state of an object of the class. -/
  altersState : Bool
  /-- Whether the function is specified as `const`. -/
  isConst : Bool
  /-- Whether the function accesses the state of an object of the class. -/
  accessesState : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [defns.modifier] *modifier function* (library): class member function other
than a constructor, assignment operator, or destructor that alters the state of
an object of the class. -/
def MemberFunction.isModifier (f : MemberFunction) : Prop :=
  f.kind ≠ .constructor ∧ f.kind ≠ .assignmentOp ∧ f.kind ≠ .destructor ∧ f.altersState = true

/-- [defns.observer] *observer function* (library): class member function that
accesses the state of an object of the class but does not alter that state. -/
def MemberFunction.isObserver (f : MemberFunction) : Prop :=
  f.accessesState = true ∧ f.altersState = false

/-- A modifier function is not an observer function, and conversely. -/
theorem not_isObserver_of_isModifier {f : MemberFunction} (h : f.isModifier) :
    ¬ f.isObserver := by
  intro ho
  simp only [MemberFunction.isObserver] at ho
  rw [h.2.2.2] at ho
  exact absurd ho.2 (by decide)

theorem not_isModifier_of_isObserver {f : MemberFunction} (h : f.isObserver) :
    ¬ f.isModifier := by
  intro hm
  simp only [MemberFunction.isModifier] at hm
  rw [h.2] at hm
  exact absurd hm.2.2.2 (by decide)

/-- Note to [defns.observer]: observer functions are specified as `const`
member functions. The library specification satisfies this convention. -/
structure ObserverConvention where
  /-- Every observer function of every library class is specified as `const`. -/
  observersAreConst : ∀ f : MemberFunction, f.isObserver → f.isConst = true

/-- A non-`const` member function is not an observer under the convention. -/
theorem ObserverConvention.not_isObserver_of_not_const {C : ObserverConvention}
    {f : MemberFunction} (h : f.isConst = false) : ¬ f.isObserver :=
  fun ho => by rw [C.observersAreConst f ho] at h; exact absurd h (by decide)

/-- A constructor or destructor that alters state is not a modifier function. -/
theorem not_isModifier_of_kind {f : MemberFunction}
    (h : f.kind = .constructor ∨ f.kind = .destructor ∨ f.kind = .assignmentOp) :
    ¬ f.isModifier := by
  rintro ⟨h₁, h₂, h₃, -⟩
  rcases h with h | h | h <;> rw [h] at h₁ h₂ h₃ <;> simp_all

/-! ## [defns.move.assign], [defns.move.constr] -/

/-- Value category of an operand. -/
inductive OperandCategory where
  /-- A modifiable lvalue. -/
  | modifiableLvalue
  /-- An lvalue that is not modifiable. -/
  | constLvalue
  /-- An rvalue. -/
  | rvalue
  deriving Repr, DecidableEq, Inhabited

/-- An assignment or initialization of the model: left operand, right operand
and whether the initialization is direct. -/
structure Operation2 where
  /-- Category of the left operand (for initialization: the object
  initialized). -/
  lhs : OperandCategory
  /-- Category of the right operand (the initializer). -/
  rhs : OperandCategory
  /-- Type of the left operand. -/
  lhsType : CppType
  /-- Type of the right operand. -/
  rhsType : CppType
  /-- For initialization: whether it is direct-initialization. -/
  direct : Bool
  deriving Inhabited

/-- [defns.move.assign] *move assignment* (library): assignment of an rvalue of
some object type to a modifiable lvalue of the same type. -/
def Operation2.isMoveAssignment (o : Operation2) : Prop :=
  o.rhs = .rvalue ∧ o.rhsType.isObjectType = true ∧ o.lhs = .modifiableLvalue ∧ o.lhsType = o.rhsType

/-- [defns.move.constr] *move construction* (library): direct-initialization of
an object of some type with an rvalue of the same type. -/
def Operation2.isMoveConstruction (o : Operation2) : Prop :=
  o.direct = true ∧ o.rhs = .rvalue ∧ o.rhsType.isObjectType = true ∧ o.lhsType = o.rhsType

/-- A move assignment is an assignment of an rvalue of object type to a
modifiable lvalue of the same type; an rvalue of non-object type cannot be
move-assigned. -/
theorem not_isMoveAssignment_of_not_object {o : Operation2}
    (h : o.rhsType.isObjectType = false) : ¬ o.isMoveAssignment := by
  intro hm
  simp only [Operation2.isMoveAssignment] at hm
  rw [hm.2.1] at h
  exact absurd h (by decide)

/-- Move assignment requires a modifiable lvalue on the left. -/
theorem not_isMoveAssignment_of_constLvalue {o : Operation2} (h : o.lhs = .constLvalue) :
    ¬ o.isMoveAssignment := by
  intro hm
  simp only [Operation2.isMoveAssignment] at hm
  rw [h] at hm
  exact absurd hm.2.2.1 (by decide)

/-- Move construction is direct-initialization; copy-initialization is not
move construction. -/
theorem not_isMoveConstruction_of_not_direct {o : Operation2} (h : o.direct = false) :
    ¬ o.isMoveConstruction := by
  intro hm
  simp only [Operation2.isMoveConstruction] at hm
  rw [h] at hm
  exact absurd hm.1 (by decide)

-- Example: assigning a `D` rvalue to a `D` modifiable lvalue is a move
-- assignment; initializing a `D` directly from a `D` rvalue is a move
-- construction.
example : Operation2.isMoveAssignment {
    lhs := OperandCategory.modifiableLvalue, rhs := OperandCategory.rvalue,
    lhsType := .class_ ⟨1⟩, rhsType := .class_ ⟨1⟩, direct := false } := by
  simp only [Operation2.isMoveAssignment]; decide
example : Operation2.isMoveConstruction {
    lhs := OperandCategory.modifiableLvalue, rhs := OperandCategory.rvalue,
    lhsType := .class_ ⟨1⟩, rhsType := .class_ ⟨1⟩, direct := true } := by
  simp only [Operation2.isMoveConstruction]; decide

/-! ## [defns.prog.def.spec], [defns.prog.def.type] -/

/-- Who defines a library or program entity. -/
inductive Origin where
  /-- Part of the \Cpp standard library. -/
  | standardLibrary
  /-- Defined by the implementation. -/
  | implementation
  /-- Defined by the program. -/
  | program
  deriving Repr, DecidableEq, Inhabited

/-- An explicit or partial template specialization. -/
structure Specialization where
  /-- Whether the specialization is explicit. -/
  isExplicit : Bool
  /-- Who defined it. -/
  origin : Origin
  deriving Repr, DecidableEq, Inhabited

/-- [defns.prog.def.spec] *program-defined specialization* (library): explicit
template specialization or partial specialization that is not part of the \Cpp
standard library and not defined by the implementation. -/
def Specialization.isProgramDefined (s : Specialization) : Prop :=
  s.origin ≠ .standardLibrary ∧ s.origin ≠ .implementation

/-- A specialization is program-defined exactly when the program defines it. -/
theorem Specialization.isProgramDefined_iff (s : Specialization) :
    s.isProgramDefined ↔ s.origin = .program := by
  rcases s with ⟨_, _ | _ | _⟩ <;> simp [isProgramDefined]

/-- The form of a type for [defns.prog.def.type]. -/
inductive TypeForm where
  /-- A non-closure class type or enumeration type, with its origin. -/
  | classOrEnum (isClosure : Bool) (origin : Origin)
  /-- A closure type, with the origin of the lambda expression. -/
  | closure (lambdaOrigin : Origin)
  /-- An instantiation of a template specialization. -/
  | instantiation (spec : Specialization)
  deriving Repr, DecidableEq, Inhabited

/-- [defns.prog.def.type] *program-defined type* (library): non-closure class
type or enumeration type that is not part of the \Cpp standard library and not
defined by the implementation, or a closure type of a non-implementation-provided
lambda expression, or an instantiation of a program-defined specialization. -/
def TypeForm.isProgramDefined : TypeForm → Prop
  | .classOrEnum isClosure origin => isClosure = false ∧ origin ≠ .standardLibrary ∧ origin ≠ .implementation
  | .closure lambdaOrigin => lambdaOrigin ≠ .implementation
  | .instantiation spec => spec.isProgramDefined

/-- Note to [defns.prog.def.type]: types defined by the implementation include
extensions ([intro.compliance]) and internal types used by the library. -/
theorem TypeForm.not_isProgramDefined_of_implementation {t : TypeForm}
    (h : t = .classOrEnum false .implementation) : ¬ t.isProgramDefined := by
  rw [h, TypeForm.isProgramDefined]; decide

/-- A closure type of a program-defined lambda is program-defined. -/
theorem TypeForm.isProgramDefined_closure (h : (Origin.program) ≠ .implementation) :
    (TypeForm.closure .program).isProgramDefined := h

/-- An instantiation of a program-defined specialization is program-defined. -/
theorem TypeForm.isProgramDefined_instantiation (s : Specialization) (h : s.isProgramDefined) :
    (TypeForm.instantiation s).isProgramDefined := h

/-! ## [defns.projection], [defns.stable] -/

/-- [defns.projection] *projection* (library): transformation that an
algorithm applies before inspecting the values of elements. In the model, a
projection is a function from elements to keys. -/
abbrev Projection (α : Type) := α → Nat

/-- Insert `x` into a list sorted by `f`, after all elements whose key is not
greater than `x`'s. -/
def insertBy (f : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f y ≤ f x then y :: insertBy f x ys else x :: y :: ys

/-- Sort by a projection using insertion sort. -/
def sortBy (f : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertBy f x (sortBy f xs)

/-- Sorted by key. -/
def SortedBy (f : α → Nat) : List α → Prop
  | [] => True
  | [_] => True
  | y :: z :: ys => f y ≤ f z ∧ SortedBy f (z :: ys)

theorem insertBy_sorted {f : α → Nat} {x : α} {l : List α} (h : SortedBy f l) :
    SortedBy f (insertBy f x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertBy]
    split
    · rename_i hy
      cases ys with
      | nil => exact ⟨hy, trivial⟩
      | cons z zs =>
        simp only [SortedBy] at h
        rcases h with ⟨hyz, hs⟩
        simp only [insertBy]
        split
        · rename_i hz
          have h' := ih hs
          rw [insertBy, if_pos hz] at h'
          exact ⟨hyz, h'⟩
        · rename_i hz
          exact ⟨hy, by omega, hs⟩
    · rename_i hy
      cases ys with
      | nil => exact ⟨by omega, trivial⟩
      | cons z zs => exact ⟨by omega, h⟩

/-- Insertion sort produces a sorted list. -/
theorem sortBy_sorted (f : α → Nat) (l : List α) : SortedBy f (sortBy f l) := by
  induction l with
  | nil => simp [sortBy, SortedBy]
  | cons x xs ih => rw [sortBy]; exact insertBy_sorted ih

-- Example of [defns.projection]: sorting pairs by their `first` members.
#guard sortBy Prod.fst [(2, "foo"), (1, "bar"), (0, "baz")] = [(0, "baz"), (1, "bar"), (2, "foo")]
#guard (sortBy Prod.fst [(2, "foo"), (1, "bar"), (0, "baz")]).map Prod.fst = [0, 1, 2]

/-- `a` precedes `b` in a list: `a` occurs before `b`. -/
def Precedes (a b : α) (l : List α) : Prop := ∃ p s s', l = p ++ a :: s ++ b :: s'

/-- Elements at increasing indices are in precedence order in the list. -/
theorem precedes_of_get {l : List α} {a b : α} {i j : Nat}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hij : i < j) : Precedes a b l := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      cases j with
      | zero => exact absurd hij (by decide)
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        obtain ⟨p, s, hs⟩ := List.mem_iff_append.1 (List.mem_of_getElem? hj)
        rw [hs]
        exact ⟨[], p, s, by simp⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hi hj
        obtain ⟨p, s, s', hs⟩ := ih hi hj (Nat.succ_lt_succ_iff.1 hij)
        exact ⟨x :: p, s, s', by simp [hs]⟩

/-- [defns.stable] *stable algorithm* (library): algorithm that preserves, as
appropriate to the particular algorithm, the order of elements. For a sorting
algorithm with a projection, the order of elements is preserved among elements
that compare equal. -/
def StableSort (sort : (α → Nat) → List α → List α) : Prop :=
  ∀ (f : α → Nat) (l : List α) (a b : α) (i j : Nat), l[i]? = some a → l[j]? = some b →
    i < j → f a = f b → Precedes a b (sort f l)

/-- Leaving the input unchanged is stable. -/
theorem stableSort_id : StableSort (fun (_ : α → Nat) (l : List α) => l) :=
  fun f l a b i j hi hj hij _ => precedes_of_get hi hj hij

/-- Reversing the input is not stable: it reorders equal elements. -/
theorem not_stableSort_reverse : ¬ StableSort (fun (_ : Nat → Nat) (l : List Nat) => l.reverse) := by
  intro h
  have := h (fun _ => 0) [1, 2] 1 2 0 1 (by decide) (by decide) (by decide) (by decide)
  simp only [Precedes, List.reverse_cons, List.reverse_nil, List.singleton_append] at this
  rcases this with ⟨p, s, s', hs⟩
  cases p with
  | nil => simp at hs
  | cons _ t =>
    cases t with
    | nil => simp at hs
    | cons _ _ => simp at hs

/-- A stable sort is obtained by sorting on the projection paired with the
position: `stableSortBy f l` sorts by `f` and, among equal keys, by the
original index. -/
def stableSortBy (f : α → Nat) (l : List α) : List α :=
  (sortBy (fun (p : α × Nat) => f p.1 * (l.length + 1) + p.2) l.zipIdx).map Prod.fst

#guard stableSortBy Prod.fst [(2, "foo"), (1, "bar"), (0, "baz")] = [(0, "baz"), (1, "bar"), (2, "foo")]
-- among equal keys the original order is kept
#guard stableSortBy Prod.fst [(0, "a"), (1, "b"), (0, "c")] = [(0, "a"), (0, "c"), (1, "b")]
#guard (stableSortBy Prod.fst [(0, "a"), (1, "b"), (0, "c")]).map Prod.fst = [0, 0, 1]

/-- Insertion keeps the set of elements. -/
theorem mem_insertBy {f : α → Nat} {x y : α} {l : List α} :
    y ∈ insertBy f x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons z zs ih =>
    rw [insertBy]
    split <;> simp [ih, or_comm, or_assoc, or_left_comm]

/-- Sorting keeps the set of elements. -/
theorem mem_sortBy {f : α → Nat} {x y : α} {l : List α} : y ∈ sortBy f l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons z zs ih => rw [sortBy, mem_insertBy, ih]; simp

/-- Mapping preserves sortedness by the mapped key. -/
theorem SortedBy.map {f : β → Nat} {m : α → β} {l : List α} (hs : SortedBy (f ∘ m) l) :
    SortedBy f (l.map m) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    cases ys with
    | nil => trivial
    | cons z zs =>
      rcases hs with ⟨h1, h2⟩
      exact ⟨h1, ih h2⟩

/-- Every indexed pair of a list has its index below the length. -/
theorem index_lt_of_mem_zipIdx {α : Type _} {l : List α} {p : α × Nat} (h : p ∈ l.zipIdx) :
    p.2 < l.length := by
  have := List.mem_zipIdx h
  omega

/-- Sorting indexed pairs by `f x * (n + 1) + i`, with every index at most `n`,
sorts them by `f`: among equal keys the smaller index gets the smaller key. -/
theorem sortedBy_fst_of_sortedBy_indexed {f : α → Nat} {L : List (α × Nat)} (n : Nat)
    (hl : ∀ p ∈ L, p.2 ≤ n) (hs : SortedBy (fun p => f p.1 * (n + 1) + p.2) L) :
    SortedBy (fun p => f p.1) L := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    cases ys with
    | nil => trivial
    | cons z zs =>
      rcases hs with ⟨h1, h2⟩
      refine ⟨?_, ih (fun p hp => hl p (List.mem_cons.2 (Or.inr hp))) h2⟩
      by_cases hcon : f y.1 ≤ f z.1
      · exact hcon
      exfalso
      have hz : f z.1 + 1 ≤ f y.1 := by omega
      have hle : (f z.1 + 1) * (n + 1) ≤ f y.1 * (n + 1) := Nat.mul_le_mul_right _ hz
      rw [Nat.add_mul, Nat.one_mul] at hle
      have hy := hl y List.mem_cons_self
      have hz' := hl z (List.mem_cons.2 (Or.inr List.mem_cons_self))
      have h1' : f z.1 * (n + 1) + (n + 1) ≤ f z.1 * (n + 1) + z.2 :=
        Nat.le_trans (Nat.le_trans hle (Nat.le_add_right _ _)) h1
      omega

/-- `stableSortBy` sorts by the projection. -/
theorem stableSortBy_sorted (f : α → Nat) (l : List α) : SortedBy f (stableSortBy f l) := by
  unfold stableSortBy
  refine SortedBy.map (f := f) (m := Prod.fst) ?_
  refine sortedBy_fst_of_sortedBy_indexed (l.length) ?_ (sortBy_sorted _ _)
  intro p hp
  have hp' : p ∈ l.zipIdx := (mem_sortBy (x := p) (y := p) (f := fun p : α × Nat => f p.1 * (l.length + 1) + p.2) (l := l.zipIdx)).1 hp
  exact Nat.le_of_lt (index_lt_of_mem_zipIdx hp')

/-! ## Remaining terms of [intro.defs] -/

/-- [defns.block.stmt] *block*: (statement) compound statement. -/
structure BlockStatement where
  /-- The statements of the block, in order. -/
  statements : List String
  /-- A block is a compound statement: it is enclosed in braces. -/
  isCompound : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The empty block. -/
def emptyBlock : BlockStatement := { statements := [], isCompound := true }

-- the empty block is a compound statement with no statements
#guard emptyBlock.statements.isEmpty == true
#guard emptyBlock.isCompound == true

/-- [defns.ntcts] *NTCTS*: sequence of values that have character type that
are terminated by a null character. -/
def IsNtcts (isNull : α → Bool) (l : List α) : Prop :=
  ∃ a l', l = l' ++ [a] ∧ isNull a = true

/-- A non-empty list ending in a null value is an NTCTS. -/
theorem isNtcts_of_last_null {isNull : α → Bool} {l : List α} {a : α}
    (h : isNull a = true) : IsNtcts isNull (l ++ [a]) := ⟨a, l, rfl, h⟩

/-- An empty sequence is not an NTCTS. -/
theorem not_isNtcts_nil {isNull : α → Bool} : ¬ IsNtcts isNull [] := by
  rintro ⟨a, l', h, -⟩; simp at h

/-- Every NTCTS is non-empty. -/
theorem ne_nil_of_isNtcts {isNull : α → Bool} {l : List α} (h : IsNtcts isNull l) : l ≠ [] := by
  rcases h with ⟨a, l', rfl, -⟩; simp

/-- The last value of an NTCTS is null. -/
theorem isNull_last_of_isNtcts {isNull : α → Bool} {l : List α} (h : IsNtcts isNull l) :
    ∃ a, l.getLast? = some a ∧ isNull a = true := by
  rcases h with ⟨a, l', rfl, h⟩; exact ⟨a, List.getLast?_concat, h⟩

/-- [defns.regex.regular.expression] *regular expression* (library): pattern
that selects specific strings from a set of character strings. -/
structure RegularExpression where
  /-- The pattern, as a sequence of characters. -/
  pattern : List Char
  /-- The characters matched by the pattern. -/
  matchedStrings : List String → List String
  deriving Inhabited

/-- Example: the regular expression `a` selects the strings equal to `a`. -/
def regexA : RegularExpression :=
  { pattern := ['a'], matchedStrings := fun cs => cs.filter (· == "a") }

-- `a` matches `a` and not `b`
#guard regexA.matchedStrings ["a", "b", "a"] == ["a", "a"]

/-- A concrete regular expression selects only among the candidate strings. -/
theorem regexA_matches_subset (cs : List String) : ∀ s ∈ regexA.matchedStrings cs, s ∈ cs :=
  fun s hs => by
    simp only [regexA] at hs
    exact (List.mem_filter.1 hs).1

/-- [defns.regex.collating.element] *collating element* (library): sequence
of one or more characters within the current locale that collate as if they
were a single character. -/
structure CollatingElement where
  /-- The characters of the element. -/
  characters : List Char
  /-- At least one character. -/
  nonempty : characters ≠ []
  deriving Repr, DecidableEq

/-- A single character is a collating element. -/
def CollatingElement.single (c : Char) : CollatingElement :=
  { characters := [c], nonempty := by simp }

-- a single character forms a collating element
#guard (CollatingElement.single 'a').characters == ['a']

/-- [defns.regex.primary.equivalence.class] *primary equivalence class*
(library): set of one or more characters which share the same primary sort key. -/
structure PrimaryEquivalenceClass where
  /-- The characters of the class. -/
  characters : List Char
  /-- The primary sort key shared by all characters of the class. -/
  sortKey : Char → Nat
  /-- All characters share the sort key. -/
  sameKey : ∀ c ∈ characters, sortKey c = sortKey (characters.head!)
  /-- At least one character. -/
  nonempty : characters ≠ []

/-- Two characters of the same primary equivalence class have the same sort key. -/
theorem PrimaryEquivalenceClass.sortKey_eq {P : PrimaryEquivalenceClass} {a b : Char}
    (ha : a ∈ P.characters) (hb : b ∈ P.characters) : P.sortKey a = P.sortKey b := by
  rw [P.sameKey a ha, P.sameKey b hb]

/-- [defns.regex.finite.state.machine] *finite state machine* (library):
unspecified data structure used to represent a regular expression, which
permits efficient matches against the regular expression to be obtained. -/
structure FiniteStateMachine where
  /-- The regular expression represented. -/
  regex : RegularExpression
  /-- The states of the machine. -/
  states : List Nat
  /-- Matching a string returns whether it matches, efficiently. -/
  accepts : String → Bool
  /-- The machine accepts exactly the strings matched by the expression. -/
  accepts_iff : ∀ s, accepts s = true ↔ s ∈ regex.matchedStrings [s]

/-- [defns.regex.format.specifier] *format specifier* (library): sequence of
one or more characters that is expected to be replaced with some part of a
regular expression match. -/
structure FormatSpecifier where
  /-- The characters of the specifier. -/
  characters : List Char
  /-- At least one character. -/
  nonempty : characters ≠ []
  deriving Repr, DecidableEq

/-- [defns.regex.matched] *matched* (library): condition when a sequence of
zero or more characters correspond to a sequence of characters defined by the
pattern. -/
def Matched (r : RegularExpression) (s : String) : Prop := s ∈ r.matchedStrings [s]

-- `a` matches `a` and not `b`
example : Matched regexA "a" := by simp [Matched, regexA]
example : ¬ Matched regexA "b" := by simp [Matched, regexA]

/-- Whether a string is matched by a finite state machine is decidable. -/
theorem matched_iff_accepts {m : FiniteStateMachine} {s : String} :
    Matched m.regex s ↔ m.accepts s = true := (m.accepts_iff s).symm

/-- [defns.regex.subexpression] *sub-expression* (library): subset of a regular
expression that has been marked by parentheses. -/
structure Subexpression where
  /-- The characters of the sub-expression, without the parentheses. -/
  characters : List Char
  /-- Position of the opening parenthesis in the enclosing expression. -/
  openPos : Nat
  /-- Position of the closing parenthesis. -/
  closePos : Nat
  /-- The parentheses are balanced and non-empty. -/
  balanced : openPos < closePos
  deriving Repr, DecidableEq

/-- A sub-expression is a contiguous part of its enclosing expression. -/
theorem Subexpression.open_lt_close {s : Subexpression} : s.openPos < s.closePos := s.balanced

/-- [defns.traits] *traits class* (library): class that encapsulates a set of
types and functions necessary for class templates and function templates to
manipulate objects of types for which they are instantiated. -/
structure TraitsClass where
  /-- The types encapsulated, by name. -/
  types : List String
  /-- The functions encapsulated, by name. -/
  functions : List String
  deriving Repr, DecidableEq, Inhabited

/-- A traits class for a character type `char` provides the character type
and operations on it. -/
def charTraits : TraitsClass :=
  { types := ["char_type", "int_type", "off_type", "pos_type", "state_type"],
    functions := ["eq", "lt", "compare", "length", "find", "move", "copy", "assign"] }

#guard charTraits.types.length == 5
#guard charTraits.functions.length == 8

/-- [defns.valid] *valid but unspecified state* (library): value of an object
that is not specified except that the object's invariants are met and
operations on the object behave as specified for its type. -/
structure ValidButUnspecified (S : Type) where
  /-- The invariant of the type. -/
  invariant : S → Prop
  /-- Operations of the type, as functions on states. -/
  operations : List (S → S)
  /-- The state is not specified further, but invariants are met. -/
  invariantsMet : ∀ s : S, True
  /-- Operations behave as specified for the type. -/
  operationsBehave : ∀ f ∈ operations, ∀ s : S, invariant s → invariant (f s)

/-- Moving from a valid but unspecified state leaves the object in a valid
state: the invariants are preserved. -/
theorem ValidButUnspecified.invariant_of_operations {S : Type} {V : ValidButUnspecified S}
    {f : S → S} (hf : f ∈ V.operations) {s : S} (hs : V.invariant s) : V.invariant (f s) :=
  V.operationsBehave f hf s hs

/-- The identity is an operation that preserves invariants. -/
theorem ValidButUnspecified.invariant_of_id {S : Type} {V : ValidButUnspecified S}
    {s : S} (hs : V.invariant s) : V.invariant s := hs

end CppStd.Intro.Part01
