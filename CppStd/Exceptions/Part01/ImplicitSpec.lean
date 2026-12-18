import CppStd.Core
import CppStd.Exceptions.Part01.Types
import CppStd.Exceptions.Part01.PotentiallyThrowing
import CppStd.Exceptions.Part01.Spec

/-!
# [except.spec]/8–14: implicit exception specifications of special member functions
-/

namespace CppStd.Exceptions.Part01

/-! ## Destructors ([except.spec]/8) -/

/-- A potentially constructed subobject's destructor, as far as [except.spec]/8
is concerned. -/
structure SubobjectDtor where
  /-- Whether the subobject is a virtual base class. -/
  isVirtualBase : Bool
  /-- Whether the subobject is potentially constructed ([class.base.init]). -/
  potentiallyConstructed : Bool
  /-- Whether the subobject's destructor has a potentially-throwing
  exception specification. -/
  isThrowing : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [except.spec]/8: the exception specification for an implicitly-declared
destructor, or a destructor without a `noexcept-specifier`, is
potentially-throwing if and only if any of the destructors for any of its
potentially constructed subobjects has a potentially-throwing exception
specification or the destructor is virtual and the destructor of any virtual
base class has a potentially-throwing exception specification. -/
def SubobjectDtor.contributes (isVirtual : Bool) (s : SubobjectDtor) : Bool :=
  (s.potentiallyConstructed || (isVirtual && s.isVirtualBase)) && s.isThrowing

def destructorSpec (isVirtual : Bool) (subobjects : List SubobjectDtor) : ExceptionSpec :=
  ExceptionSpec.ofBool !(subobjects.any (SubobjectDtor.contributes isVirtual))

theorem ofBool_nonThrowing_iff (b : Bool) : ExceptionSpec.ofBool b = .nonThrowing ↔ b = true := by
  cases b <;> simp [ExceptionSpec.ofBool]

theorem ofBool_potentiallyThrowing_iff (b : Bool) :
    ExceptionSpec.ofBool b = .potentiallyThrowing ↔ b = false := by
  cases b <;> simp [ExceptionSpec.ofBool]

/-- A destructor of a class with no throwing subobject destructors is non-throwing. -/
theorem destructorSpec_nonThrowing_of_all (isVirtual : Bool) (subobjects : List SubobjectDtor)
    (h : ∀ s ∈ subobjects, s.isThrowing = false) : destructorSpec isVirtual subobjects = .nonThrowing := by
  rw [destructorSpec, ofBool_nonThrowing_iff]
  have hany : subobjects.any (SubobjectDtor.contributes isVirtual) = false := by
    by_cases hany : subobjects.any (SubobjectDtor.contributes isVirtual) = true
    · rcases List.any_eq_true.mp hany with ⟨s, hs, ht⟩
      simp only [SubobjectDtor.contributes, Bool.and_eq_true] at ht
      rw [h s hs] at ht
      exact Bool.noConfusion ht.2
    · exact Bool.eq_false_iff.mpr hany
  rw [hany]
  rfl

/-- A potentially-throwing destructor of a potentially constructed subobject
makes the destructor potentially-throwing. -/
theorem destructorSpec_potentiallyThrowing_of_mem (isVirtual : Bool) (subobjects : List SubobjectDtor)
    {s : SubobjectDtor} (hs : s ∈ subobjects) (hc : s.potentiallyConstructed = true)
    (ht : s.isThrowing = true) : destructorSpec isVirtual subobjects = .potentiallyThrowing := by
  rw [destructorSpec, ofBool_potentiallyThrowing_iff]
  have hany : subobjects.any (SubobjectDtor.contributes isVirtual) = true :=
    List.any_eq_true.mpr ⟨s, hs, by simp [SubobjectDtor.contributes, hc, ht]⟩
  rw [hany]
  rfl

/-- A throwing destructor of a virtual base class makes a virtual destructor
potentially-throwing even if the base is not potentially constructed by this
destructor's class. -/
example : destructorSpec true [{ isVirtualBase := true, potentiallyConstructed := false, isThrowing := true }] =
    .potentiallyThrowing := by decide
example : destructorSpec false [{ isVirtualBase := true, potentiallyConstructed := false, isThrowing := true }] =
    .nonThrowing := by decide

/-! ## Assignment operators ([except.spec]/9) -/

/-- [except.spec]/9: the exception specification for an implicitly-declared
assignment operator, or an assignment-operator without a `noexcept-specifier`
that is defaulted on its first declaration, is potentially-throwing if and
only if the invocation of any assignment operator in the implicit definition
is potentially-throwing. -/
def assignmentOperatorSpec (ctx : EvalContext) (invocations : ExprList) : ExceptionSpec :=
  ExceptionSpec.ofBool !(anyPotentiallyThrowing ctx invocations)

/-- Non-throwing member assignment operators give a non-throwing assignment operator. -/
example : assignmentOperatorSpec (⟨fun f => f == "A::operator="⟩)
    (ExprList.cons (Expr.call "B::operator=" ExprList.nil) ExprList.nil) = .nonThrowing := by decide

/-- A potentially-throwing member assignment operator gives a potentially-throwing one. -/
example : assignmentOperatorSpec (⟨fun f => f == "A::operator="⟩)
    (ExprList.cons (Expr.call "A::operator=" ExprList.nil) ExprList.nil) = .potentiallyThrowing := by decide

/-! ## Deallocation functions ([except.spec]/10) -/

/-- [except.spec]/10: a deallocation function ([basic.stc.dynamic.deallocation])
with no explicit `noexcept-specifier` has a non-throwing exception specification. -/
def deallocationFunctionSpec : ExceptionSpec := .nonThrowing

example : deallocationFunctionSpec = .nonThrowing := rfl

/-! ## Defaulted comparison and postfix increment/decrement operators ([except.spec]/11) -/

/-- Defaulted operator functions covered by [except.spec]/11. -/
inductive DefaultedOperatorKind where
  /-- A comparison operator function ([over.binary]). -/
  | comparison
  /-- A postfix increment or decrement operator function ([over.inc.general]). -/
  | postfixIncDec
  deriving Repr, DecidableEq, Inhabited

/-- [except.spec]/11: the exception specification for a comparison operator
function or a postfix increment or decrement operator function without a
`noexcept-specifier` that is defaulted on its first declaration is
potentially-throwing if and only if any expression in the implicit definition
is potentially-throwing. -/
def defaultedOperatorSpec (ctx : EvalContext) (_kind : DefaultedOperatorKind) (definition : ExprList) :
    ExceptionSpec :=
  ExceptionSpec.ofBool !(anyPotentiallyThrowing ctx definition)

/-- `operator==` defaulted over potentially-throwing member comparisons is
potentially-throwing; defaulted over `noexcept` member comparisons it is not. -/
def cmpCtx : EvalContext := ⟨fun f => f == "A::operator=="⟩

example : defaultedOperatorSpec cmpCtx .comparison
    (ExprList.cons (Expr.call "A::operator==" ExprList.nil) ExprList.nil) = .potentiallyThrowing := by decide
example : defaultedOperatorSpec cmpCtx .comparison
    (ExprList.cons (Expr.call "B::operator==" ExprList.nil) ExprList.nil) = .nonThrowing := by decide

/-! ## The example of [except.spec]/12 -/

/-- The example: `struct A { A(int = (A(5), 0)) noexcept; A(const A&) noexcept; A(A&&) noexcept; ~A(); }`.
`~A();` has no `noexcept-specifier`; its implicit specification is non-throwing. -/
def A_dtor : SubobjectDtor := { isVirtualBase := false, potentiallyConstructed := true, isThrowing := false }

/-- `struct B { B() noexcept; B(const B&) = default; B(B&&, int = (throw 42, 0)) noexcept; ~B() noexcept(false); }`. -/
def B_dtor : SubobjectDtor := { isVirtualBase := false, potentiallyConstructed := true, isThrowing := true }

/-- `int *p = new int[n];` has no destructor. -/
def D_subobjects : List SubobjectDtor := [A_dtor, B_dtor]

/-- `D::~D()` is potentially-throwing: `~B()` is `noexcept(false)`. -/
example : destructorSpec false D_subobjects = .potentiallyThrowing := by decide

/-- `D::D()` is potentially-throwing, as the `new` operator may throw
`bad_alloc` or `bad_array_new_length`. -/
def newCtx : EvalContext := ⟨fun f => f == "operator new"⟩

example : isPotentiallyThrowing newCtx (Expr.new "operator new" (Expr.leaf "int[n]")) = true := by decide

/-- `D::D(const D&)` is non-throwing: it calls `A(const A&) noexcept` and the
defaulted `B(const B&)`, whose implicit specification is `noexcept(true)`. -/
example : isPotentiallyThrowing newCtx (Expr.call "A::A(const A&)" ExprList.nil) = false := by decide

/-- `B(const B&)` defaulted: no assignment operator invocations; it copies
`B`'s members, none of which is potentially-throwing here. -/
example : destructorSpec false [] = .nonThrowing := rfl

/-- `B(B&&, int = (throw 42, 0)) noexcept`: the default argument contains a
`throw-expression`, so `D::D(D&&)` is potentially-throwing. -/
example : isPotentiallyThrowing newCtx (Expr.compound
    (ExprList.cons (Expr.throw (Expr.leaf "42")) ExprList.nil)) = true := by decide

/-- If `A::~A()` were virtual, the program would be ill-formed ([except.spec]/6):
`D::~D()` overrides the non-throwing virtual `~A()` while being
potentially-throwing, so the override is ill-formed. -/
example : destructorSpec false [A_dtor] = .nonThrowing := rfl

def D_override : VirtualOverride where
  baseSpec := destructorSpec false [A_dtor]
  derivedSpec := destructorSpec false D_subobjects
  derivedDeleted := false

example : D_override.conformance = .illFormed := by decide

/-! ## When an exception specification is *needed* ([except.spec]/13) -/

/-- The contexts in which an exception specification is needed ([except.spec]/13). -/
inductive ExceptionSpecNeeded where
  /-- In an expression, the function is selected by overload resolution
  ([over.match], [over.over]). -/
  | overloadResolution
  /-- The function is odr-used ([term.odr.use]). -/
  | odrUsed
  /-- The exception specification is compared to that of another declaration
  (an explicit specialization or an overriding virtual function). -/
  | comparedToOtherDeclaration
  /-- The function is defined. -/
  | defined
  /-- The function is represented by a reflection. -/
  | reflection
  /-- The exception specification is needed for a defaulted function that
  calls the function. -/
  | neededByDefaultedFunction
  deriving Repr, DecidableEq, Inhabited

/-- [except.spec]/13: an exception specification is needed exactly in the
listed contexts. -/
def ExceptionSpec.isNeeded (uses : List ExceptionSpecNeeded) : Bool := decide (uses ≠ [])

/-- Every listed context makes the specification needed. -/
theorem isNeeded_of_mem {uses : List ExceptionSpecNeeded} {u : ExceptionSpecNeeded} (h : u ∈ uses) :
    ExceptionSpec.isNeeded uses = true := by
  simp only [ExceptionSpec.isNeeded, decide_eq_true_eq]
  exact List.ne_nil_of_mem h

/-- With no such context the specification is not needed. -/
example : ExceptionSpec.isNeeded [] = false := rfl

/-! ## Lazy evaluation of implicit exception specifications ([except.spec]/13 note, /14) -/

/-- [except.spec]/14: the exception specification of a defaulted function is
evaluated as described above only when needed. A specification is either not
yet evaluated, or has a value. -/
inductive LazyExceptionSpec where
  /-- Not yet needed: nothing has been evaluated. -/
  | unevaluated
  /-- Needed and evaluated. -/
  | value (spec : ExceptionSpec)
  deriving Repr, DecidableEq, Inhabited

/-- A defaulted function whose implicit exception specification is computed from
the exception specification of a base member function. -/
structure DefaultedDerived where
  /-- Whether the derived function's exception specification is needed
  ([except.spec]/13). -/
  specNeeded : Bool
  /-- Whether some declaration of the derived function has an explicit
  `noexcept-specifier`, which needs the implicit specification to compare against. -/
  hasExplicitSpecifier : Bool
  /-- The exception specification of the base member function. -/
  baseMemberSpec : ExceptionSpec
  deriving Repr, DecidableEq, Inhabited

/-- The implicit specification of the derived function is evaluated, from the
base member's specification, only when needed: when the derived function's
specification is needed, or when there is an explicit `noexcept-specifier` to
compare against ([except.spec]/13 note). -/
def DefaultedDerived.implicitSpec (d : DefaultedDerived) : LazyExceptionSpec :=
  if d.specNeeded || d.hasExplicitSpecifier then .value d.baseMemberSpec else .unevaluated

/-- Nothing is evaluated while the specification is not needed. -/
theorem DefaultedDerived.implicitSpec_unevaluated (d : DefaultedDerived)
    (h1 : d.specNeeded = false) (h2 : d.hasExplicitSpecifier = false) :
    d.implicitSpec = .unevaluated := by simp [implicitSpec, h1, h2]

/-- An explicit `noexcept-specifier` needs the implicit specification to compare
against, so it is evaluated. -/
theorem DefaultedDerived.implicitSpec_explicit (d : DefaultedDerived)
    (h : d.hasExplicitSpecifier = true) : d.implicitSpec = .value d.baseMemberSpec := by
  simp [implicitSpec, h]

/-- The exception specification of a defaulted function is evaluated only
when needed. -/
def DefaultedDerived.baseMemberEvaluated (d : DefaultedDerived) : Bool :=
  match d.implicitSpec with
  | .value _ => true
  | .unevaluated => false

example : ({ specNeeded := false, hasExplicitSpecifier := false, baseMemberSpec := .potentiallyThrowing } :
    DefaultedDerived).baseMemberEvaluated = false := by decide
example : ({ specNeeded := true, hasExplicitSpecifier := false, baseMemberSpec := .potentiallyThrowing } :
    DefaultedDerived).baseMemberEvaluated = true := by decide

end CppStd.Exceptions.Part01
