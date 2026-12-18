import CppStd.Threads.Part07.Sync

/-!
# [futures.errors]: Error handling; [futures.future.error]: class `future_error`
-/

namespace CppStd.Threads.Part07

/-! ## [futures.errors] -/

namespace FuturesImpl

/-- `const error_category& future_category() noexcept;` ([futures.errors]/1–2):
returns a reference to an object of a type derived from `error_category`
(the implementation's category object), whose `name()` returns a pointer to
the string `"future"` and whose `default_error_condition` and `equivalent`
virtual functions behave as specified for `error_category`. -/
def futureCategory (impl : FuturesImpl) : ErrorCategory := impl.category

/-- [futures.errors]/2: the object's `name()` returns a pointer to
the string `"future"`. -/
theorem futureCategory_name (impl : FuturesImpl) : (impl.futureCategory).name = "future" :=
  impl.category_name

/-- [futures.errors]/2: the object's `default_error_condition` and
`equivalent` virtual functions behave as specified for the class
`error_category`. -/
theorem futureCategory_behavesAsBase (impl : FuturesImpl) :
    (impl.futureCategory).BehavesAsBase := impl.category_behaves

/-- `error_code make_error_code(future_errc e) noexcept;`
([futures.errors]/3): returns `error_code(static_cast<int>(e),
future_category())`. -/
def makeErrorCode (impl : FuturesImpl) (e : FutureErrc) : ErrorCode :=
  ⟨impl.errcValue e, (impl.futureCategory).id⟩

/-- `error_condition make_error_condition(future_errc e) noexcept;`
([futures.errors]/4): returns `error_condition(static_cast<int>(e),
future_category())`. -/
def makeErrorCondition (impl : FuturesImpl) (e : FutureErrc) : ErrorCondition :=
  ⟨impl.errcValue e, (impl.futureCategory).id⟩

/-- [futures.errors]/3: the value is `static_cast<int>(e)` and the category is
`future_category()`. -/
theorem makeErrorCode_spec (impl : FuturesImpl) (e : FutureErrc) :
    (impl.makeErrorCode e).value = impl.errcValue e ∧
      (impl.makeErrorCode e).category = (impl.futureCategory).id := ⟨rfl, rfl⟩

/-- [futures.errors]/4. -/
theorem makeErrorCondition_spec (impl : FuturesImpl) (e : FutureErrc) :
    (impl.makeErrorCondition e).value = impl.errcValue e ∧
      (impl.makeErrorCondition e).category = (impl.futureCategory).id := ⟨rfl, rfl⟩

/-- `make_error_code(e)` is the conversion enabled by the
`is_error_code_enum<future_errc>` specialization ([future.syn]/1). -/
theorem makeErrorCode_via_trait (impl : FuturesImpl) (e : FutureErrc) :
    impl.makeErrorCode e = IsErrorCodeEnum.makeErrorCode e := rfl

/-- [futures.errors]/2: `default_error_condition(ev)` of the future category
is `error_condition(ev, future_category())`, hence
`make_error_condition(e) = future_category().default_error_condition(int(e))`. -/
theorem makeErrorCondition_default (impl : FuturesImpl) (e : FutureErrc) :
    (impl.futureCategory).default_error_condition (impl.errcValue e) =
      impl.makeErrorCondition e := by
  have h := impl.category_behaves
  exact congrArg (fun f => f (impl.errcValue e)) h.1

/-- The `error_code` of a `future_errc` enumerator is `is_error_code_enum`'s
`make_error_code` output and distinct for distinct enumerators
([future.syn]/3). -/
theorem makeErrorCode_injective (impl : FuturesImpl) (a b : FutureErrc) (h : a ≠ b) :
    impl.makeErrorCode a ≠ impl.makeErrorCode b := by
  intro he
  exact h (impl.errcValue_injective (congrArg ErrorCode.value he))

end FuturesImpl

/-! ## [futures.future.error]: class `future_error` -/

/-- The state of a `future_error` object ([futures.future.error]/1): the
exposition-only member `error_code ec_`. The class derives from
`logic_error` ([std.exceptions]/1). -/
structure FutureError where
  /-- Exposition-only member `ec_`. -/
  ec_ : ErrorCode
  deriving Repr, DecidableEq, Inhabited

/-- The dynamic type of a `future_error` object; `future_error` derives from
`std::logic_error`. -/
def FutureError.typeName : String := "future_error"

/-- [std.exceptions]/1: the standard exception types derived from
`logic_error`, which include `future_error`. -/
def logicErrorTypes : List String :=
  ["invalid_argument", "out_of_range", "length_error", "domain_error", "future_error"]

theorem futureError_isLogicError : FutureError.typeName ∈ logicErrorTypes := by decide

/-- `explicit future_error(future_errc e);` ([futures.future.error]/2):
initializes `ec_` with `make_error_code(e)`. -/
def FutureError.construct (impl : FuturesImpl) (e : FutureErrc) : FutureError :=
  ⟨impl.makeErrorCode e⟩

/-- [futures.future.error]/2: `ec_` is initialized with `make_error_code(e)`. -/
theorem FutureError.construct_ec_ (impl : FuturesImpl) (e : FutureErrc) :
    (FutureError.construct impl e).ec_ = impl.makeErrorCode e := rfl

/-- `const error_code& code() const noexcept;` ([futures.future.error]/3):
returns `ec_`. -/
def FutureError.code (x : FutureError) : ErrorCode := x.ec_

theorem FutureError.code_eq (x : FutureError) : x.code = x.ec_ := rfl

/-- The message of `code()`: `category().message(value())`
([system.error.errcode]/14). -/
def FutureError.message (x : FutureError) (impl : FuturesImpl) : String :=
  impl.futureCategory.message x.ec_.value

/-- `const char* what() const noexcept;` ([futures.future.error]/4): returns
an ntbs incorporating `code().message()`. -/
def FutureError.whatOk (x : FutureError) (impl : FuturesImpl) (w : String) : Prop :=
  incorporates w (x.message impl)

/-- Every `what()` result of a `future_error` incorporates `code().message()`:
the message itself is such an ntbs. -/
theorem FutureError.whatDefault_ok (impl : FuturesImpl) (x : FutureError) :
    x.whatOk impl (x.message impl) := by
  simp only [whatOk]
  exact incorporates_refl _

/-- The exception object of type `future_error` with error condition `e`
as thrown by the functions of [futures]. -/
def futureErrorException (impl : FuturesImpl) (e : FutureErrc) : Exception where
  type := "future_error"
  what := impl.futureCategory.message (impl.errcValue e)

theorem futureErrorException_what (impl : FuturesImpl) (e : FutureErrc) :
    (futureErrorException impl e).what =
      (FutureError.construct impl e).message impl := rfl

end CppStd.Threads.Part07
