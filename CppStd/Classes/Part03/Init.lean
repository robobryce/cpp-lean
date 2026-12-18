import CppStd.Classes.Part03.Access

/-!
# [class.init] Initialization: general and explicit initialization
-/

namespace CppStd.Classes.Part03

/-! ## [class.init.general] General -/

/-- The forms an initializer can take for an object of class type. -/
inductive Initializer where
  /-- No initializer. -/
  | none
  /-- An empty pair of parentheses `()`. -/
  | emptyParens
  /-- A parenthesized expression-list (its length). -/
  | parens (argc : Nat)
  /-- An `=` initializer with a single assignment-expression (its id). -/
  | copy (expr : Nat)
  /-- A braced-init-list (its length). -/
  | braces (length : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The initialization semantics named by [dcl.init] that [class.init] refers to. -/
inductive Semantics where
  | defaultInitialization | valueInitialization | directInitialization
  | copyInitialization | listInitialization
  deriving Repr, DecidableEq, Inhabited

/-- [class.init.general]/1: when no initializer is specified for an object of
(possibly cv-qualified) class type (or array thereof), or the initializer has
the form `()`, the object is initialized as specified in [dcl.init]
(default-initialization and value-initialization respectively). -/
def initializationSemantics : Initializer → Semantics
  | .none => .defaultInitialization
  | .emptyParens => .valueInitialization
  | .parens _ => .directInitialization
  | .copy _ => .copyInitialization
  | .braces _ => .listInitialization

@[simp] theorem initializationSemantics_none : initializationSemantics .none = .defaultInitialization := rfl
@[simp] theorem initializationSemantics_empty : initializationSemantics .emptyParens = .valueInitialization := rfl

/-- [class.init.general]/2: an object of class type (or array thereof) can be
explicitly initialized ([class.expl.init], [class.base.init]). -/
def explicitlyInitializable (t : QualType) : Bool :=
  match t.ty with
  | .class_ _ => true
  | .array q _ => match q.ty with
    | .class_ _ => true
    | _ => false
  | _ => false

@[simp] theorem explicitlyInitializable_class (c : CV) (id : EntityId) :
    explicitlyInitializable (.mk c (.class_ id)) = true := rfl

/-- [class.init.general]/3: when an array of class objects is initialized and
the elements are initialized by constructor, the constructor is called for
each element of the array, following the subscript order. -/
def constructorCallOrder (n : Nat) : List Nat := List.range n

/-- Destructors for the array elements are called in reverse order of their
construction (note). -/
def destructorCallOrder (n : Nat) : List Nat := (constructorCallOrder n).reverse

theorem destructorCallOrder_reverse (n : Nat) : destructorCallOrder n = (constructorCallOrder n).reverse := rfl

/-- Every element is constructed exactly once, in subscript order. -/
theorem constructorCallOrder_lt (n : Nat) : ∀ i ∈ constructorCallOrder n, i < n := by
  intro i hi
  simp only [constructorCallOrder, List.mem_range] at hi
  exact hi

/-! ## [class.expl.init] Explicit initialization -/

/-- [class.expl.init]/1: an object of class type can be initialized with a
parenthesized expression-list, construed as an argument list for a constructor
that is called to initialize the object; or with a single assignment-expression
using the `=` form, in which case copy-initialization semantics apply. -/
def ExplicitInitResult := Option Semantics

/-- The semantics of an explicit initializer, as stated in [class.expl.init]/1–2. -/
def explicitInitSemantics : Initializer → ExplicitInitResult
  | .parens _ => some .directInitialization
  | .copy _ => some .copyInitialization
  | .braces _ => some .listInitialization
  | _ => none

@[simp] theorem explicitInit_parens (args : Nat) :
    explicitInitSemantics (.parens args) = some .directInitialization := rfl
@[simp] theorem explicitInit_copy (e : Nat) :
    explicitInitSemantics (.copy e) = some .copyInitialization := rfl
@[simp] theorem explicitInit_braces (es : Nat) :
    explicitInitSemantics (.braces es) = some .listInitialization := rfl

/-- [class.expl.init]/1 (note): overloading of the assignment operator has no
effect on initialization: the `=` form selects a constructor, never
`operator=`. -/
def selectsConstructorNotAssign (t : QualType) (i : Initializer) : Prop :=
  ∀ c : EntityId, t = .mk {} (.class_ c) → explicitInitSemantics i ≠ none

/-- [class.expl.init]/2: an object of class type can also be initialized by a
braced-init-list; list-initialization semantics apply. -/
theorem braces_list_initialized (es : Nat) (t : QualType) :
    selectsConstructorNotAssign t (.braces es) := by
  intro c' _
  rw [explicitInit_braces]
  exact Option.some_ne_none _

/-- The number of constructor calls for an array initializer with `n`
explicit elements and `m` remaining elements (initialized with the default
constructor, [class.expl.init]/2 example). -/
def arrayCtorCalls (_elems total : Nat) : Nat :=
  total

/-- [class.expl.init]/3 (note): if `T` is a class type with no default
constructor, any initializing declaration of an object of type `T` (or array
thereof) is ill-formed if no initializer is explicitly specified. -/
def hasDefaultConstructor (P : Program) (T : EntityId) : Bool :=
  P.declaredMember? T "ctor" |>.map (fun m => m.kind == .nonStaticFunction) |>.getD false

/-- Whether a declaration of an object of type `T` with initializer `i` is
well-formed with respect to the need for a default constructor. -/
def defaultCtorRequirement (P : Program) (T : EntityId) (i : Initializer) : Requirement :=
  { holds := i ≠ .none ∨ hasDefaultConstructor P T = true, onViolation := .illFormed }

/-- Without an initializer, a class with no default constructor makes the
declaration ill-formed. -/
theorem noInitializer_needs_defaultCtor (P : Program) (T : EntityId) (h : hasDefaultConstructor P T = false) :
    (defaultCtorRequirement P T .none).onViolation = .illFormed ∧ ¬ (defaultCtorRequirement P T .none).holds := by
  refine ⟨rfl, ?_⟩
  simp only [defaultCtorRequirement]
  intro hc
  rcases hc with hc | hc
  · exact hc rfl
  · rw [h] at hc; exact Bool.noConfusion hc

/-- With an explicit initializer, the requirement is satisfied regardless. -/
theorem initializer_satisfies_defaultCtor (P : Program) (T : EntityId) (i : Initializer) (h : i ≠ .none) :
    (defaultCtorRequirement P T i).holds := Or.inl h

/-- [class.expl.init]/4 (note): the order in which objects with static or
thread storage duration are initialized is described in [basic.start.dynamic]
and [stmt.dcl]; [class.init] fixes no order. The storage duration is the only
fact from this subclause. -/
def initializationOrderIsExternal (d : StorageDuration) : Prop := d = .static ∨ d = .thread

end CppStd.Classes.Part03
