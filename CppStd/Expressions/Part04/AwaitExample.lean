import CppStd.Expressions.Part04.Await

/-!
# Example for [expr.await]/6

The example following the evaluation rules: `my_future<T>` with
`bool await_ready()`, `void await_suspend(std::coroutine_handle<>)` and
`T await_resume()`, a `operator co_await` for `std::chrono::duration`, the
coroutine `g()` that awaits `10ms` and `h()`, and the two ill-formed uses of
`co_await` outside a suspension context. The example is expressed as checks
over `AwaitAux`, `suspendAction` and `awaitStep`.
-/

namespace CppStd.Expressions.Part04

/-- [expr.await]/6 (example): `std::coroutine_handle<>` is
`std::coroutine_handle<void>`, so the `await_suspend` of the example's
awaiters has result type `std::coroutine_handle<Z>` with `Z` = `void`. -/
def coroutineHandleVoid : AwaitSuspendResult := .handle (.unqual (.fundamental .void))

/-- Identifies the class template `std::coroutine_handle` in the example. -/
def coroutineHandleClass : EntityId := ⟨0x6368616E⟩

/-- [expr.await]/3: the type `std::coroutine_handle<P>` of the object `h`. -/
def coroutineHandleType (_P : QualType) : QualType :=
  .mk {} (.class_ coroutineHandleClass)

/-- [expr.await]/6 (example): the awaiter interface of `my_future<T>`: the
value of `bool await_ready()`, the `void await_suspend(std::coroutine_handle<>)`
member and the `T await_resume()` member, which yields a prvalue of type `T`. -/
structure MyFutureAwaiter where
  /-- The type parameter `T`. -/
  T : QualType
  /-- Value of `e.await_ready()`. -/
  ready : Bool
  /-- Value of `e.await_resume()`, a prvalue of type `T`. -/
  resume : Value

/-- [expr.await]/6 (example): `co_await h()`, where `h()` is a prvalue of
class type `my_future<T>`. `my_future<T>` declares neither `await_transform`
nor `operator co_await`, so `a` and `o` are the operand itself and `e` is the
lvalue referring to the result of evaluating `o` (the materialized temporary). -/
def myFutureAwait (P : QualType) (w : MyFutureAwaiter) : AwaitAux P :=
  { a := ⟨.unqual (.class_ ⟨0x6D796675⟩), .prvalue⟩
    hasOperatorCoAwait := false
    o := ⟨.unqual (.class_ ⟨0x6D796675⟩), .prvalue⟩
    e := ⟨.unqual (.class_ ⟨0x6D796675⟩), .lvalue⟩
    h := coroutineHandleType P
    awaitReady := w.ready
    awaitSuspend := coroutineHandleVoid
    awaitResume := ⟨w.T, .prvalue⟩
    e_isLvalue := rfl }

theorem myFutureAwait_ready (P : QualType) (w : MyFutureAwaiter) :
    (myFutureAwait P w).awaitReady = w.ready := rfl

/-- [expr.await]/6 (example): for `co_await h()`, the type of `await-suspend`
is `std::coroutine_handle<Z>`, so when the coroutine is suspended,
`await-suspend.resume()` is evaluated ([expr.await]/5). -/
theorem myFutureAwait_resumesHandle (P : QualType) (w : MyFutureAwaiter) :
    suspendAction (myFutureAwait P w).awaitSuspend = .resumeHandle := rfl

/-- [expr.await]/6 (example): `co_await h()` has type `int` and is a prvalue,
because `T await_resume()` returns `T` for `T` = `int`. -/
theorem myFutureAwait_result (P : QualType) (w : MyFutureAwaiter) (hT : w.T = .unqual (.fundamental .int)) :
    (awaitResult (P := P) (myFutureAwait P w)).ty = .unqual (.fundamental .int)
      ∧ (awaitResult (P := P) (myFutureAwait P w)).isPrvalue = true := by
  simp only [awaitResult, myFutureAwait, hT, TypedExpr.isPrvalue]; constructor <;> trivial

/-- [expr.await]/6 (example): evaluating `co_await h()` with `await-ready`
false suspends the coroutine (the resumer is resumed through the handle). -/
theorem myFutureAwait_notReady_suspends (P : QualType) (w : MyFutureAwaiter)
    (resume : Bool → Option Value) :
    awaitStep false (suspendAction (myFutureAwait P w).awaitSuspend) (some ⟨true, false⟩) resume
      = .suspended := by
  rw [myFutureAwait_resumesHandle]; rfl

/-- [expr.await]/6 (example): evaluating `co_await h()` with `await-ready`
true yields the value of `await-resume`, i.e. of `h`'s result. -/
theorem myFutureAwait_ready_resumes (P : QualType) (w : MyFutureAwaiter)
    (resume : Bool → Option Value) (v : Value) (h : resume true = some v) :
    awaitStep true (suspendAction (myFutureAwait P w).awaitSuspend) none resume = .resumed v := by
  simp [awaitStep, h]

/-! ### `co_await 10ms` -/

/-- [expr.await]/6 (example): the awaiter returned by
`operator co_await(std::chrono::duration<Rep, Period> d)`; `await_ready()` is
`duration.count() <= 0`. -/
def durationReady (count : Int) : Bool := count ≤ 0

theorem durationReady_zero : durationReady 0 = true := rfl
theorem durationReady_positive (n : Nat) (h : 0 < n) : durationReady n = false := by
  simp [durationReady]; omega

/-- [expr.await]/3 (example): the `operator co_await` for a duration is found,
so `o` is a call to it with argument `a`, and `e` is the lvalue referring to
the result of `o`. Its `await_suspend` takes a `std::coroutine_handle<>` and
returns `void`, and `await_resume()` returns `void`. -/
def durationAwait (P : QualType) (duration : TypedExpr) (count : Int) : AwaitAux P :=
  { a := duration
    hasOperatorCoAwait := true
    o := ⟨.unqual (.class_ ⟨0x61776169⟩), .prvalue⟩
    e := ⟨.unqual (.class_ ⟨0x61776169⟩), .lvalue⟩
    h := coroutineHandleType P
    awaitReady := durationReady count
    awaitSuspend := .void
    awaitResume := ⟨.unqual (.fundamental .void), .prvalue⟩
    e_isLvalue := rfl }

theorem durationAwait_notReady (P : QualType) (d : TypedExpr) :
    (durationAwait P d 10).awaitReady = false := durationReady_positive 10 (by decide)

theorem durationAwait_action (P : QualType) (d : TypedExpr) (n : Int) :
    suspendAction (durationAwait P d n).awaitSuspend = .evaluate := rfl

/-- [expr.await]/6 (example): `co_await 10ms` is not ready; `await-suspend`
returns `void`, so it is evaluated and control returns to the caller: the
coroutine `g` is suspended at its first `co_await`. -/
theorem durationAwait_10ms_suspends (P : QualType) (d : TypedExpr)
    (resume : Bool → Option Value) :
    awaitStep (durationAwait P d 10).awaitReady
      (suspendAction (durationAwait P d 10).awaitSuspend) (some ⟨false, false⟩) resume
      = .suspended := by
  rw [durationAwait_notReady, durationAwait_action]; rfl

/-- [expr.await]/6 (example): the result of `co_await 10ms` has type `void`. -/
theorem durationAwait_result_type (P : QualType) (d : TypedExpr) (n : Int) :
    (awaitResult (P := P) (durationAwait P d n)).ty = .unqual (.fundamental .void) := rfl

/-! ### The coroutine `g()` -/

/-- [expr.await]/6 (example): the body of `g()`:
`std::cout << "just about to go to sleep..."; co_await 10ms;
std::cout << "resumed\n"; co_await h();`.
Given the number of times the coroutine has been resumed by its caller and
whether `h()` is ready, this is the output produced so far and whether the
body has run to completion. -/
def gEval (resumes : Nat) (hReady : Bool) : List String × Bool :=
  if resumes = 0 then
    (["just about to go to sleep..."], false)
  else
    let finished := hReady || 1 < resumes
    (["just about to go to sleep...", "resumed"], finished)

/-- The first `co_await` in `g()` always suspends: before any resumption only
the first line is printed and the body has not completed. -/
theorem gEval_initial (hReady : Bool) :
    gEval 0 hReady = (["just about to go to sleep..."], false) := by
  simp [gEval]

/-- [expr.await]/6 (example): after one resumption `g()` prints
"resumed" and suspends again at `co_await h()` unless `h()` is ready. -/
theorem gEval_oneResume (hReady : Bool) :
    (gEval 1 hReady).1 = ["just about to go to sleep...", "resumed"]
      ∧ (gEval 1 hReady).2 = hReady := by
  simp [gEval]

/-- [expr.await]/6 (example): after a second resumption `g()` has run to
completion, whatever `h()` did. -/
theorem gEval_twoResumes (hReady : Bool) : (gEval 2 hReady).2 = true := by
  simp [gEval]

/-! ### Uses outside a suspension context -/

/-- [expr.await]/6 (example): `auto f(int x = co_await h());` — the
`await-expression` is in a default argument, which is not a suspension
context. -/
theorem await_not_in_default_argument_example :
    ¬ AwaitContext.defaultArgument.isSuspensionContext := by decide

/-- [expr.await]/6 (example): `int a[] = { co_await h() };` — the
`await-expression` is outside any function, which is not a suspension
context. -/
theorem await_not_outside_function : ¬ AwaitContext.outside.isSuspensionContext := by decide

/-- [expr.await]/2, /6 (example): an `await-expression` is well-placed only in
a suspension context. -/
def awaitWellPlaced (c : AwaitContext) : Bool := c.isSuspensionContext

theorem awaitWellPlaced_defaultArgument : awaitWellPlaced .defaultArgument = false := by decide
theorem awaitWellPlaced_outside : awaitWellPlaced .outside = false := by decide
theorem awaitWellPlaced_inCompoundStatement : awaitWellPlaced .suspension = true := rfl

end CppStd.Expressions.Part04
