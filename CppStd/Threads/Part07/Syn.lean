import CppStd.Threads.Part07.Prelude

/-!
# [future.syn]: Header `<future>` synopsis, [futures.overview]: overview
-/

namespace CppStd.Threads.Part07

/-! ## [futures.overview]: Overview -/

/-- [futures.overview]/1: the components of this clause retrieve, in one
thread, the result of a function that has run in the same thread or another
thread. The result is a value or an exception, so a retrieval is a function
from the shared state of the function to an `Outcome`. -/
def Retrieve (R : Type) := ThreadId → Outcome R

/-- [futures.overview]/1: the components of [futures] whose members retrieve a
result (`get`, `wait`, ...) or provide one (`set_value`, ...). -/
def futuresComponents : List String :=
  ["promise", "future", "shared_future", "packaged_task", "async", "future_error",
   "future_errc", "launch", "future_status", "future_category"]

/-- [futures.overview]/1 (note): the components are not restricted to
multi-threaded programs; the thread of retrieval may be the thread that ran
the function. Modelled: a `Retrieve` function is parametric in the retrieving
thread, which may equal the producing thread. -/
theorem retrieve_sameThread (R : Type) (f : Retrieve R) (t : ThreadId) (o : Outcome R)
    (h : f t = o) : ∃ t' : ThreadId, t' = t ∧ f t' = o := ⟨t, rfl, h⟩

/-! ## [future.syn]: `future_errc` -/

/-- `enum class future_errc` ([future.syn]/1): the error conditions of
[futures.errors]. -/
inductive FutureErrc where
  /-- `future_errc::broken_promise`. -/
  | broken_promise
  /-- `future_errc::future_already_retrieved`. -/
  | future_already_retrieved
  /-- `future_errc::promise_already_satisfied`. -/
  | promise_already_satisfied
  /-- `future_errc::no_state`. -/
  | no_state
  deriving Repr, DecidableEq, Inhabited

instance : BEq FutureErrc := inferInstanceAs (BEq FutureErrc)

/-! ## [future.syn]: `launch` (a bitmask type, [bitmask.types]) -/

/-- The elements of the bitmask type `launch` ([bitmask.types]/1): the two
specified elements and the implementation-provided ones (identified by
number). -/
inductive LaunchElem where
  /-- `launch::async`. -/
  | async
  /-- `launch::deferred`. -/
  | deferred
  /-- An implementation-provided element. -/
  | impl (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A bitmask ([bitmask.types]/1): a value of a bitmask type is a set of
elements. Modelled as a duplicate-free list. -/
abbrev Bitmask (E : Type) := List E

/-- The implementation choices of the synopsis ([future.syn]): the
enumerator values of `future_errc`, the extra elements and values of
`launch`, and the `future_category()` object. -/
class FuturesImpl where
  /-- Enumerator values of `future_errc` (implementation-defined). -/
  errcValue : FutureErrc → Int
  /-- [future.syn]/3: the enumerator values are distinct. -/
  errcValue_injective : Function.Injective errcValue
  /-- [future.syn]/3: the enumerator values are not zero. -/
  errcValue_nonzero : ∀ e, errcValue e ≠ 0
  /-- Implementation-provided elements of `launch` ([bitmask.types]/2). -/
  launchExtra : List Nat
  /-- Value of each element of `launch`; unspecified for `async` and
  `deferred`, implementation-defined for the extra elements. -/
  launchValue : LaunchElem → Int
  /-- The `future_category()` object ([futures.errors]). -/
  category : ErrorCategory
  /-- `future_category()`'s `name()` returns a pointer to `"future"`. -/
  category_name : category.name = "future"
  /-- Its `default_error_condition` and `equivalent` behave as specified for
  `error_category`. -/
  category_behaves : category.BehavesAsBase

namespace FuturesImpl

/-- `launch::async` ([bitmask.types]/2: a single element as a bitmask). -/
def launchAsync : Bitmask LaunchElem := [LaunchElem.async]

/-- `launch::deferred`. -/
def launchDeferred : Bitmask LaunchElem := [LaunchElem.deferred]

/-- All elements of `launch` provided by the implementation: the specified
two and the extra ones. -/
def launchElements (impl : FuturesImpl) : List LaunchElem :=
  [LaunchElem.async, LaunchElem.deferred] ++ impl.launchExtra.map LaunchElem.impl

/-- "last enumerator of `launch`" (implementation-defined): the largest value
among the elements' values. -/
def launchLast (impl : FuturesImpl) : Int :=
  (impl.launchElements.map impl.launchValue).foldr max 0

theorem list_foldr_max_ge (l : List Int) (x : Int) (h : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Int.le_max_left x (List.foldr max 0 ys)
    · exact Int.le_trans (ih h) (Int.le_max_right y (List.foldr max 0 ys))

theorem launchLast_ge (impl : FuturesImpl) (e : LaunchElem)
    (h : e ∈ impl.launchElements) : impl.launchValue e ≤ impl.launchLast :=
  list_foldr_max_ge _ _ (List.mem_map_of_mem h)

end FuturesImpl

/-! ## [future.syn]: `future_status` -/

/-- `enum class future_status` ([future.syn]/1): the result of a timed
waiting function. -/
inductive FutureStatus where
  /-- `future_status::ready`. -/
  | ready
  /-- `future_status::timeout`. -/
  | timeout
  /-- `future_status::deferred`. -/
  | deferred
  deriving Repr, DecidableEq, Inhabited

theorem futureStatus_distinct : FutureStatus.ready ≠ FutureStatus.timeout ∧
    FutureStatus.ready ≠ FutureStatus.deferred ∧ FutureStatus.timeout ≠ FutureStatus.deferred := by
  decide

/-! ## [future.syn]: the `is_error_code_enum<future_errc>` specialization -/

/-- `template<> struct is_error_code_enum<future_errc> : public true_type`
([future.syn]/1): the trait is specialized, so `future_errc` values convert
to `error_code` through `make_error_code`. -/
instance [impl : FuturesImpl] : IsErrorCodeEnum FutureErrc where
  makeErrorCode e := ⟨impl.errcValue e, impl.category.id⟩

/-- The `error_code` of a `future_errc` enumerator: value `static_cast<int>(e)`
  and category `future_category()`. -/
def FuturesImpl.errcToErrorCode (impl : FuturesImpl) (e : FutureErrc) : ErrorCode :=
  ⟨impl.errcValue e, impl.category.id⟩

/-- [future.syn]/3: distinct enumerators give distinct `error_code`s. -/
theorem futureErrc_toErrorCode_injective (impl : FuturesImpl) (a b : FutureErrc)
    (h : a ≠ b) : impl.errcToErrorCode a ≠ impl.errcToErrorCode b := by
  intro he
  exact h (impl.errcValue_injective (congrArg ErrorCode.value he))

/-- [future.syn]/3: the `error_code` values are not zero. -/
theorem futureErrc_toErrorCode_nonzero (impl : FuturesImpl) (e : FutureErrc) :
    (impl.errcToErrorCode e).value ≠ 0 := impl.errcValue_nonzero e

/-! ## [future.syn]/1: the synopsis as data -/

/-- A declaration of the header `<future>` synopsis. -/
structure SynopsisEntry where
  /-- Kind of declaration. -/
  kind : String
  /-- Name of the entity (template arguments abbreviated). -/
  name : String
  /-- The subclause that describes it. -/
  label : String
  deriving Repr, DecidableEq

/-- The entities declared in the synopsis ([future.syn]/1), in order, with the
subclause that specifies each. -/
def futureSynopsis : List SynopsisEntry :=
  [.mk "enum class" "future_errc" "futures.errors",
   .mk "enum class" "launch" "futures.async",
   .mk "enum class" "future_status" "futures.unique.future",
   .mk "trait" "is_error_code_enum<future_errc>" "future.syn",
   .mk "function" "make_error_code(future_errc)" "futures.errors",
   .mk "function" "make_error_condition(future_errc)" "futures.errors",
   .mk "function" "future_category()" "futures.errors",
   .mk "class" "future_error" "futures.future.error",
   .mk "class template" "promise<R>" "futures.promise",
   .mk "function template" "swap(promise<R>&, promise<R>&)" "futures.promise",
   .mk "class template" "future<R>" "futures.unique.future",
   .mk "class template" "shared_future<R>" "futures.shared.future",
   .mk "class template" "packaged_task<R(ArgTypes...)>" "futures.task",
   .mk "function template" "swap(packaged_task<R(ArgTypes...)>&, ...)" "futures.task.nonmembers",
   .mk "function template" "async(F&&, Args&&...)" "futures.async",
   .mk "function template" "async(launch, F&&, Args&&...)" "futures.async"]

/-- The error-handling entities of [futures.errors] named in the synopsis. -/
def errorsEntities : List String :=
  (futureSynopsis.filter (·.label = "futures.errors")).map (·.name)

theorem errorsEntities_spec : errorsEntities =
    ["future_errc", "make_error_code(future_errc)", "make_error_condition(future_errc)",
      "future_category()"] := by
  decide

/-- The three specializations of `promise`, `future` and `shared_future`
([futures.promise]/2, [futures.unique.future]/5, [futures.shared.future]/4):
the primary template, the `R&` specialization and the `void` one. -/
inductive TemplateSpecialization where
  /-- `X<R>` for an object type `R`. -/
  | primary
  /-- `X<R&>`. -/
  | reference
  /-- `X<void>`. -/
  | void
  deriving Repr, DecidableEq, Inhabited

end CppStd.Threads.Part07
