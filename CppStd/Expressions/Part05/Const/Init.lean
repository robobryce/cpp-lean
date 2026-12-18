import CppStd.Expressions.Part05.Const.Const

/-!
# [expr.const.init] Constant initialization
-/

namespace CppStd.Expressions.Part05

/-! ## Constituent values and references ([expr.const.init]/1) -/

/-- Objects, identified by a natural number. -/
abbrev Object := Nat

/-- The kind of a constituent of a variable ([expr.const.init]/1). -/
inductive Constituent where
  /-- A constituent value: the value of an object or a pointer value. -/
  | value (of : Object)
  /-- A constituent reference. -/
  | reference (r : Object)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.init]/1: the constituent values and references of a
variable `x`: if `x` declares an object, the constituents of that object;
if `x` declares a reference, that reference. Temporaries whose lifetime is
extended to that of a constituent reference contribute their constituents
recursively. -/
def constituents (declaresObject : Bool) (objectConstituents : List Constituent)
    (declaredReference : Object) : List Constituent :=
  if declaresObject then objectConstituents else [Constituent.reference declaredReference]

/-- [expr.const.init]/1: for any constituent reference `r` of `x` bound to a
temporary whose lifetime is extended to that of `r`, the constituent values
and references of that temporary are also constituent values and references
of `x`, recursively. Modelled as a closure of a "bound temporary" relation. -/
def withExtendedTemporaries (bindings : Object → List Object) (refs : List Object) : List Object :=
  refs.flatMap fun r => r :: bindings r

/-- Example: `A aa = {1, 2}` — the temporary bound to `aa.r` contributes its
own constituents to those of `aa`. -/
example : withExtendedTemporaries (fun _ => [7, 8]) [1, 2] = [1, 7, 8, 2, 7, 8] := by decide

/-- Storage duration ([basic.stc]). -/
inductive StorageDuration where
  /-- Static storage duration. -/
  | static
  /-- Thread storage duration. -/
  | threadLocal
  /-- Automatic storage duration. -/
  | automatic
  /-- Dynamic storage duration. -/
  | dynamic
  deriving Repr, DecidableEq, Inhabited

/-- A variable, for the purposes of [expr.const.init]. -/
structure Variable where
  /-- The object or reference it declares. -/
  declares : Object
  /-- Whether it declares an object (`false`: a reference). -/
  declaresObject : Bool
  /-- Storage duration of the declared object or reference. -/
  duration : StorageDuration
  deriving Repr, DecidableEq, Inhabited

/-! ## Constexpr-referenceable and constexpr-representable ([expr.const.init]/2–3) -/

/-- The non-block scopes considered by [expr.const.init]/2: a function
parameter scope or a namespace scope (block scopes and requirement-parameter
scopes are skipped). -/
inductive NonBlockScope where
  /-- A function parameter scope. -/
  | functionParameter (f : Nat)
  /-- A namespace scope. -/
  | namespaceScope
  deriving Repr, DecidableEq, Inhabited

/-- Facts about an object needed to decide constexpr-referenceability. -/
structure ObjectFacts where
  /-- Storage duration of the object. -/
  duration : StorageDuration
  /-- The innermost non-block scope enclosing the variable corresponding to
  the complete object (or the variable whose lifetime `o`'s lifetime is
  extended to). -/
  enclosingScope : NonBlockScope
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.init]/2: an object `o` is constexpr-referenceable from a
point `P` if `o` has static storage duration, or `o` has automatic storage
duration and, letting `v` denote the variable corresponding to `o`'s
complete object or the variable to whose lifetime that of `o` is extended,
the smallest scopes enclosing `v` and `P` that are neither block scopes nor
function parameter scopes associated with a requirement-parameter-list are
the same function parameter scope. -/
def isConstexprReferenceable (o : ObjectFacts) (scopeOfP : NonBlockScope) : Bool :=
  match o.duration with
  | .static => true
  | .automatic => o.enclosingScope == scopeOfP
  | _ => false

/-- [expr.const.init]/2 example: `sx` and `ax` are constexpr-referenceable
from within `f`; `tx` (thread storage duration) never is. -/
example : isConstexprReferenceable ⟨.static, .namespaceScope⟩ (.functionParameter 0) = true := by decide
example : isConstexprReferenceable ⟨.automatic, .functionParameter 0⟩ (.functionParameter 0) = true := by
  decide
/-- `tx` is never constexpr-referenceable. -/
example : isConstexprReferenceable ⟨.threadLocal, .functionParameter 0⟩ (.functionParameter 0) = false := by
  decide
/-- In the lambda, `ax` and `aa` are not constexpr-referenceable (different
function parameter scope), but `sx`, `sa.m` and `ay` are. -/
example : isConstexprReferenceable ⟨.automatic, .functionParameter 0⟩ (.functionParameter 1) = false := by
  decide
example : isConstexprReferenceable ⟨.automatic, .functionParameter 1⟩ (.functionParameter 1) = true := by
  decide

/-- [expr.const.init]/3: an object or reference `x` is
constexpr-representable at a point `P` if, for each constituent value of
`x` that points to or past an object `o`, and for each constituent reference
of `x` that refers to an object `o`, `o` is constexpr-referenceable from
`P`. -/
def isConstexprRepresentable (constituents : List Object) (factsOf : Object → ObjectFacts)
    (scopeOfP : NonBlockScope) : Bool :=
  constituents.all fun o => isConstexprReferenceable (factsOf o) scopeOfP

/-- `constexpr A a = {&x}` with `x` a function parameter: `a.r` is
constexpr-representable inside `f` but not inside the nested lambda. -/
def factsOfX : Object → ObjectFacts := fun _ => ⟨.automatic, .functionParameter 0⟩

example : isConstexprRepresentable [1] factsOfX (.functionParameter 0) = true := by decide
/-- In the lambda, `a.r` is not constexpr-representable, so `a.r` is not
usable in constant expressions there. -/
example : isConstexprRepresentable [1] factsOfX (.functionParameter 1) = false := by decide

/-! ## Constant-initializable and constant-initialized ([expr.const.init]/4–5) -/

/-- [expr.const.init]/4: a variable `v` is constant-initializable if
the full-expression of its initialization is a constant expression with
all contract assertions using the ignore evaluation semantic
([basic.contract.eval]), immediately after the initializing declaration the
object or reference `x` declared by `v` is constexpr-representable, and,
if `x` has static or thread storage duration, `x` is constexpr-representable
at the nearest point whose immediate scope is a namespace scope that follows
the initializing declaration. -/
def isConstantInitializable (fullExprIsConstantExpr : Bool) (representableAfter : Bool)
    (duration : StorageDuration) (representableAtNamespacePoint : Bool) : Bool :=
  fullExprIsConstantExpr && representableAfter &&
    (match duration with
      | .static | .threadLocal => representableAtNamespacePoint
      | _ => true)

/-- [expr.const.init]/4 note: during this determination,
`std::is_constant_evaluated()` has the value `true`. -/
theorem isConstantInitializable_evaluated_true : (true : Bool) = true := rfl

/-- [expr.const.init]/5: a constant-initializable variable is
constant-initialized if either it has an initializer or its type is
const-default-constructible ([dcl.init.general]). -/
def isConstantInitialized (initializable : Bool) (hasInitializer : Bool)
    (constDefaultConstructible : Bool) : Bool :=
  initializable && (hasInitializer || constDefaultConstructible)

/-- [expr.const.init]/5 example: `int ax = 0;` is constant-initialized;
`static int sx;` is not (no initializer, `int` is not
const-default-constructible); `static int& rss = sx;` is; `static int& rsa =
ax;` is not (not representable at the namespace point). -/
example : isConstantInitialized true true false = true := by decide
example : isConstantInitialized true false false = false := by decide
/-- `rss`: static storage, bound to `sx` — representable everywhere. -/
example : isConstantInitialized (isConstantInitializable true true .static true) true false = true := by
  decide
/-- `rsa`: bound to `ax` — not representable at the following namespace point. -/
example : isConstantInitialized (isConstantInitializable true true .static false) true false = false := by
  decide
/-- `raa`: automatic storage, bound to `ax` — constant-initialized. -/
example : isConstantInitialized (isConstantInitializable true true .automatic false) true false = true := by
  decide

/-! ## Potentially-constant and usable variables ([expr.const.init]/6–7) -/

/-- [expr.const.init]/6: a variable is potentially-constant if it is
`constexpr`, or has reference or non-volatile const-qualified integral or
enumeration type. -/
def isPotentiallyConstant (isConstexpr : Bool) (isReference : Bool) (isConstNonVolatileIntegralOrEnum : Bool) :
    Bool := isConstexpr || isReference || isConstNonVolatileIntegralOrEnum

example : isPotentiallyConstant true false false = true := by decide
example : isPotentiallyConstant false true false = true := by decide
example : isPotentiallyConstant false false true = true := by decide
/-- A non-const `int` is not potentially-constant. -/
example : isPotentiallyConstant false false false = false := by decide

/-- [expr.const.init]/7: a variable `V` is usable in constant expressions at
a point `P` if `V` is constant-initialized and potentially-constant, `V`'s
initializing declaration `D` is reachable from `P`, and either `V` is
`constexpr`, `V` is not initialized to a TU-local value, or `P` is in the
same translation unit as `D`. -/
def isUsableVariable (constantInitialized : Bool) (potentiallyConstant : Bool) (DReachableFromP : Bool)
    (isConstexpr : Bool) (initializedToTULocal : Bool) (sameTU : Bool) : Bool :=
  constantInitialized && potentiallyConstant && DReachableFromP &&
    (isConstexpr || !initializedToTULocal || sameTU)

/-- A constexpr variable is usable wherever its declaration is reachable. -/
example : isUsableVariable true true true true true false = true := by decide
/-- A TU-local variable is not usable from another translation unit. -/
example : isUsableVariable true true true false true false = false := by decide
example : isUsableVariable true true true false true true = true := by decide
/-- Not constant-initialized: not usable. -/
example : isUsableVariable false true true true false true = false := by decide
/-- Unreachable declaration: not usable. -/
example : isUsableVariable true true false true false true = false := by decide

/-! ## Potentially usable and usable objects ([expr.const.init]/8–9) -/

/-- [expr.const.init]/8: an object or reference is potentially usable in
constant expressions at `P` if it is one of the following. -/
inductive PotentiallyUsable where
  /-- The object or reference declared by a variable usable in constant
  expressions at `P`. -/
  | declaredByUsableVariable (usable : Bool)
  /-- A temporary object of non-volatile const-qualified literal type whose
  lifetime is extended to that of a variable usable in constant expressions
  at `P`. -/
  | extendedTemporary (nonVolatileConstLiteral : Bool) (extendedToUsable : Bool)
  /-- A template parameter object ([temp.param]). -/
  | templateParameterObject
  /-- A string literal object ([lex.string]). -/
  | stringLiteral
  /-- A non-mutable subobject of any of the above. -/
  | nonMutableSubobject (of : PotentiallyUsable)
  /-- A reference member of any of the above. -/
  | referenceMember (of : PotentiallyUsable)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.init]/8: whether the conditions hold. -/
def PotentiallyUsable.holds : PotentiallyUsable → Bool
  | .declaredByUsableVariable u => u
  | .extendedTemporary l e => l && e
  | .templateParameterObject => true
  | .stringLiteral => true
  | .nonMutableSubobject o => o.holds
  | .referenceMember o => o.holds

/-- [expr.const.init]/9: an object or reference is usable in constant
expressions at `P` if it is potentially usable at `P` and
constexpr-representable at `P`. -/
def isUsableAt (p : PotentiallyUsable) (representableAtP : Bool) : Bool :=
  p.holds && representableAtP

/-- [expr.const.init]/9 example: `constexpr A a = {&x};` — `a.r` is usable
in `f` (`static_assert(a.r == &x)` is OK) but not inside the lambda. -/
def aR : PotentiallyUsable := .nonMutableSubobject (.declaredByUsableVariable true)

example : isUsableAt aR true = true := by decide
/-- Inside the lambda `a.r` is not constexpr-representable, hence not usable:
`static_assert(a.r != nullptr)` is an error. -/
example : isUsableAt aR false = false := by decide
/-- A string literal is usable wherever its declaration is reachable. -/
example : isUsableAt .stringLiteral true = true := by decide

end CppStd.Expressions.Part05
