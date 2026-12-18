import CppStd.Ub.Part01.Expr

/-!
# Annex [ub.stmt] and [ub.dcl]: undefined behavior in [stmt] and [dcl]
-/

namespace CppStd.Ub.Part01

/-! ## [ub:stmt.return.flow.off] Flowing off the end of a function -/

/-- [ub:stmt.return.flow.off]/1: flowing off the end of a function other than
`main` or a coroutine is undefined if the return type is not `void`. -/
def flowOffEndUndefined (isMain isCoroutine : Bool) (retTy : QualType) : Bool :=
  !isMain && !isCoroutine && !retTy.ty.isVoid

/-- The example of [ub:stmt.return.flow.off]/2: `int f(int)` falls off the end
when called with `0`. -/
example : flowOffEndUndefined false false (.unqual (.fundamental .int)) = true := by decide

/-- A `void` function may flow off the end ([stmt.return]). -/
example : flowOffEndUndefined false false (.unqual (.fundamental .void)) = false := by decide

def entryFlowOff : UBEntry :=
  ub "stmt.return.flow.off" "ub.stmt" (flowOffEndUndefined false false (.unqual (.fundamental .int)) = true)

/-! ## [ub:stmt.return.coroutine.flow.off] Flowing off the end of a coroutine -/

/-- [ub:stmt.return.coroutine.flow.off]/1: in a coroutine whose promise object
is `p` and for which overload resolution for `p.return_void()` fails, flowing
off the end of the function-body is undefined. -/
def coroutineFlowOffUndefined (returnVoidViable : Bool) (flowsOff : Bool) : Bool :=
  !returnVoidViable && flowsOff

/-- The example of [ub:stmt.return.coroutine.flow.off]/2: the promise has
`return_value` but no `return_void`, and `foo` falls off the end. -/
example : coroutineFlowOffUndefined false true = true := by decide

/-- With a viable `return_void()`, flowing off the end calls it ([dcl.fct.def.coroutine]/7). -/
example : coroutineFlowOffUndefined true true = false := by decide

def entryCoroutineFlowOff : UBEntry :=
  ub "stmt.return.coroutine.flow.off" "ub.stmt" (coroutineFlowOffUndefined false true = true)

/-! ## [ub:stmt.dcl.local.static.init.recursive] Recursive initialization -/

/-- State of the initialization of a block-scope object of static storage
duration ([stmt.dcl]/4). -/
inductive InitState where
  /-- Initialization has not begun. -/
  | notStarted
  /-- Initialization is in progress. -/
  | initializing
  /-- Initialization has completed. -/
  | initialized
  deriving Repr, DecidableEq, Inhabited

/-- [ub:stmt.dcl.local.static.init.recursive]/1: if control re-enters the
declaration recursively while the variable is being initialized, the behavior
is undefined. -/
def recursiveInitUndefined (state : InitState) (reentered : Bool) : Bool :=
  state == .initializing && reentered

/-- The example of [ub:stmt.dcl.local.static.init.recursive]/2:
`static int s = foo(2 * i);` calls `foo` while `s` is being initialized. -/
example : recursiveInitUndefined .initializing true = true := by decide

/-- Re-entry after initialization is defined. -/
example : recursiveInitUndefined .initialized true = false := by decide

def entryRecursiveInit : UBEntry :=
  ub "stmt.dcl.local.static.init.recursive" "ub.stmt" (recursiveInitUndefined .initializing true = true)

/-- The entries of [ub.stmt]. -/
def stmtEntries : List UBEntry := [entryFlowOff, entryCoroutineFlowOff, entryRecursiveInit]

/-! ## [ub:dcl.type.cv.modify.const.obj] and [ub:dcl.type.cv.access.volatile] -/

/-- [ub:dcl.type.cv.modify.const.obj]/1: any attempt to modify a const object
during its lifetime is undefined. -/
def modifyConstUndefined (o : Object) : Bool := o.cv.const && o.lifetime == .within

/-- The example of [ub:dcl.type.cv.modify.const.obj]/2: `*iq = 4` where `iq`
points to a `const int`. -/
example : modifyConstUndefined
    { id := 1, ty := .fundamental .int, cv := .c, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none } = true := by decide

/-- Modifying a non-const object is defined. -/
example : modifyConstUndefined
    { id := 1, ty := .fundamental .int, cv := {}, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none } = false := by decide

/-- [ub:dcl.type.cv.access.volatile]/1: accessing an object defined with a
volatile-qualified type through a non-volatile glvalue is undefined. -/
def accessVolatileThroughNonVolatile (o : Object) (g : Glvalue) : Bool :=
  o.cv.volatile && !(g.ty.cv.volatile)

/-- The example of [ub:dcl.type.cv.access.volatile]/2: `int& y =
const_cast<int&>(x)` for `volatile int x`, then reading `y`. -/
example : accessVolatileThroughNonVolatile
    { id := 1, ty := .fundamental .int, cv := .v, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }
    ⟨1, .unqual (.fundamental .int)⟩ = true := by decide

/-- Access through a volatile glvalue is defined. -/
example : accessVolatileThroughNonVolatile
    { id := 1, ty := .fundamental .int, cv := .v, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }
    ⟨1, .mk .v (.fundamental .int)⟩ = false := by decide

/-! ## [ub:dcl.ref.incompatible.function], [ub:dcl.ref.incompatible.type], [ub:dcl.ref.uninitialized.reference] -/

/-- [ub:dcl.ref.incompatible.function]/1: initializing a reference to a
function with a function that is not call-compatible with the type of the
reference is undefined. -/
def refToFunctionUndefined (refTy funcTy : CppType) : Bool := !CallCompatible refTy funcTy

/-- The example of [ub:dcl.ref.incompatible.function]/2:
`void (&g)(int) = reinterpret_cast<void(&)(int)>(f)` with `void f(float)`. -/
example : refToFunctionUndefined (.function (.unqual (.fundamental .void)) [.unqual (.fundamental .int)] false {} none false)
    (.function (.unqual (.fundamental .void)) [.unqual (.fundamental .float)] false {} none false) = true := by decide

/-- [ub:dcl.ref.incompatible.type]/1: initializing a reference to an object
with a value that is not type-accessible through the type of the reference is
undefined. -/
def refToObjectUndefined (objType : CppType) (refTy : QualType) : Bool :=
  !TypeAccessible objType refTy

/-- The example of [ub:dcl.ref.incompatible.type]/2: `int& i =
reinterpret_cast<int&>(g)` for `float g`. -/
example : refToObjectUndefined (.fundamental .float) (.unqual (.fundamental .int)) = true := by decide

/-- An `int` object is accessible through an `int&`. -/
example : refToObjectUndefined (.fundamental .int) (.unqual (.fundamental .int)) = false := by decide

/-- Initialization state of a reference. -/
inductive RefInitState where
  /-- Not yet initialized. -/
  | uninitialized
  /-- Initialized. -/
  | initialized
  deriving Repr, DecidableEq, Inhabited

/-- [ub:dcl.ref.uninitialized.reference]/1: evaluating a reference prior to
initializing that reference is undefined. -/
def uninitializedRefUndefined (state : RefInitState) (evaluated : Bool) : Bool :=
  state == .uninitialized && evaluated

/-- The example of [ub:dcl.ref.uninitialized.reference]/2: `int i2 = ir1;`
before `ir1` is initialized. -/
example : uninitializedRefUndefined .uninitialized true = true := by decide

/-- After dynamic initialization, evaluating the reference is defined. -/
example : uninitializedRefUndefined .initialized true = false := by decide

/-! ## [ub:dcl.fct.def.coroutine.*] -/

/-- [ub:dcl.fct.def.coroutine.resume.not.suspended]/1: invoking a resumption
member function for a coroutine that is not suspended is undefined. -/
def resumeNotSuspendedUndefined (s : CoroutineState) : Bool := !coroutineOpDefined s

/-- The example of [ub:dcl.fct.def.coroutine.resume.not.suspended]/2:
`self.resume()` while `f` is running. -/
example : resumeNotSuspendedUndefined .running = true := by decide

/-- Resuming a suspended coroutine is defined. -/
example : resumeNotSuspendedUndefined .suspended = false := by decide

/-- [ub:dcl.fct.def.coroutine.destroy.not.suspended]/1: invoking `destroy()`
on a coroutine that is not suspended is undefined. -/
def destroyNotSuspendedUndefined (s : CoroutineState) : Bool := !coroutineOpDefined s

/-- The example of [ub:dcl.fct.def.coroutine.destroy.not.suspended]/2:
`self.destroy()` while `f` is running. -/
example : destroyNotSuspendedUndefined .running = true := by decide

/-- Both rules are instances of the same requirement on coroutine operations. -/
theorem coroutine_ops_same (s : CoroutineState) :
    resumeNotSuspendedUndefined s = destroyNotSuspendedUndefined s := rfl

/-! ## [ub:dcl.attr.assume.false] and [ub:dcl.attr.noreturn.eventually.returns] -/

/-- [ub:dcl.attr.assume.false]/1: if an assumption expression would not evaluate
to `true` at the point where it appears, the behavior is undefined. -/
def assumptionUndefined (evaluatesTrue : Bool) : Bool := !evaluatesTrue

/-- The example of [ub:dcl.attr.assume.false]/2: `[[assume(x >= 0)]]` with
`x = -10`. -/
example : assumptionUndefined (decide ((-10 : Int) ≥ 0)) = true := by decide

/-- [ub:dcl.attr.noreturn.eventually.returns]/1: if a function declared
`[[noreturn]]` eventually returns, the behavior is undefined. -/
def noreturnReturnsUndefined (declaredNoreturn returns : Bool) : Bool :=
  declaredNoreturn && returns

/-- The example of [ub:dcl.attr.noreturn.eventually.returns]/2: `f(0)` returns. -/
example : noreturnReturnsUndefined true true = true := by decide

/-- A `[[noreturn]]` function that throws does not return. -/
example : noreturnReturnsUndefined true false = false := by decide

/-- The entries of [ub.dcl]. -/
def dclEntries : List UBEntry :=
  [ub "dcl.type.cv.modify.const.obj" "ub.dcl" (modifyConstUndefined
      { id := 1, ty := .fundamental .int, cv := .c, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none } = true),
   ub "dcl.type.cv.access.volatile" "ub.dcl" (accessVolatileThroughNonVolatile
      { id := 1, ty := .fundamental .int, cv := .v, storage := { addr := 0, size := 4 }, align := 4, lifetime := .within, nestedIn := none }
      ⟨1, .unqual (.fundamental .int)⟩ = true),
   ub "dcl.ref.incompatible.function" "ub.dcl" (refToFunctionUndefined
      (.function (.unqual (.fundamental .void)) [.unqual (.fundamental .int)] false {} none false)
      (.function (.unqual (.fundamental .void)) [.unqual (.fundamental .float)] false {} none false) = true),
   ub "dcl.ref.incompatible.type" "ub.dcl" (refToObjectUndefined (.fundamental .float) (.unqual (.fundamental .int)) = true),
   ub "dcl.ref.uninitialized.reference" "ub.dcl" (uninitializedRefUndefined .uninitialized true = true),
   ub "dcl.fct.def.coroutine.resume.not.suspended" "ub.dcl" (resumeNotSuspendedUndefined .running = true),
   ub "dcl.fct.def.coroutine.destroy.not.suspended" "ub.dcl" (destroyNotSuspendedUndefined .running = true),
   ub "dcl.attr.assume.false" "ub.dcl" (assumptionUndefined (decide ((-10 : Int) ≥ 0)) = true),
   ub "dcl.attr.noreturn.eventually.returns" "ub.dcl" (noreturnReturnsUndefined true true = true)]

theorem stmtEntries_section : ∀ e ∈ stmtEntries, e.annexSection = "ub.stmt" := by
  intro e he
  simp only [stmtEntries, List.mem_cons] at he
  repeat' (rcases he with rfl | he)
  all_goals first | rfl | simp_all

theorem dclEntries_section : ∀ e ∈ dclEntries, e.annexSection = "ub.dcl" := by
  intro e he
  simp only [dclEntries, List.mem_cons] at he
  repeat' (rcases he with rfl | he)
  all_goals first | rfl | simp_all

end CppStd.Ub.Part01
