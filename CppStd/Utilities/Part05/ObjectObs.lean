import CppStd.Utilities.Part05.ObjectAssign

/-!
# [expected.object.obs], [expected.object.monadic], [expected.object.eq]
-/

namespace CppStd.Utilities.Part05
open CppStd

/-- [structure.specifications]/3.2 (*Mandates*): the conditions which, if not
met, render the program ill-formed. -/
def mandates (cond : Bool) : Conformance := if cond then .wellFormed else .illFormed

/-- [structure.specifications]/3.2: a *Mandates* element is satisfied
exactly when the program is not thereby ill-formed. -/
theorem mandates_wellFormed (c : Bool) : mandates c = .wellFormed ↔ c = true := by
  cases c <;> simp [mandates]

namespace Expected
variable {T E : Type}

/-! ## [expected.object.obs] -/

/-- [expected.object.obs]/7 (*Returns*): `has_value()` returns *has_val*. -/
def hasValueObs (x : Expected T E) : Bool := x.toRep.hasVal

/-- [expected.object.obs]/7 (*Returns*): `explicit operator bool()` returns
*has_val*. -/
def operatorBool (x : Expected T E) : Bool := x.toRep.hasVal

/-- [expected.object.obs]/8 (*Effects*): `has_error()` is equivalent to
`return !has_value();`. -/
def hasError (x : Expected T E) : Bool := !x.hasValueObs

/-- [expected.object.obs]/7: the observer agrees with the abstract state. -/
theorem hasValueObs_eq (x : Expected T E) : x.hasValueObs = x.hasValue := toRep_hasVal x

/-- [expected.object.obs]/7: `operator bool` and `has_value` agree. -/
theorem operatorBool_eq (x : Expected T E) : x.operatorBool = x.hasValueObs := rfl

/-- [expected.object.obs]/8: `has_error()` holds exactly when the object
holds an error. -/
theorem hasError_iff (x : Expected T E) : x.hasError = true ↔ ∃ e, x = .unex e := by
  cases x <;> simp [hasError, hasValueObs, toRep]

/-- [expected.object.obs]/3–/6 (*Hardened preconditions*: `has_value()` is
`true`; *Returns*: *val*, resp. `std::move(val)`): `operator*`. All four
overloads denote the same subobject; they differ in the type and value
category of the result (`Object.starType`). -/
def star (hardened : Bool) (x : Expected T E) : HardenedResult T :=
  hardenedCall hardened x.hasValueObs fun _ =>
    match x with
    | .val v => v
    | .unex _ => by simp [hasValueObs, toRep] at *

/-- [expected.object.obs]/1, /2 (*Hardened preconditions*: `has_value()` is
`true`; *Returns*: `addressof(val)`): `operator->`. The pointer is modelled
by the object it points to. -/
def arrow (hardened : Bool) (x : Expected T E) : HardenedResult T := star hardened x

/-- [expected.object.obs]/15–/18 (*Hardened preconditions*: `has_value()` is
`false`; *Returns*: *unex*, resp. `std::move(unex)`): `error()`. -/
def error (hardened : Bool) (x : Expected T E) : HardenedResult E :=
  hardenedCall hardened (!x.hasValueObs) fun _ =>
    match x with
    | .unex e => e
    | .val _ => by simp [hasValueObs, toRep] at *

/-- [expected.object.obs]/4, /6: `*x` on an object holding `v` returns `v`. -/
@[simp] theorem star_val (h : Bool) (v : T) : star h (.val v : Expected T E) = .returns v := rfl

/-- [expected.object.obs]/3, /5: `*x` on an object holding an error violates
the hardened precondition: a contract violation in a hardened implementation,
undefined behavior otherwise. -/
@[simp] theorem star_unex (h : Bool) (e : E) :
    star h (.unex e : Expected T E) = if h then .contractViolation else .undefinedBehavior := rfl

/-- [expected.object.obs]/16, /18: `error()` on an object holding `e`
returns `e`. -/
@[simp] theorem error_unex (h : Bool) (e : E) : error h (.unex e : Expected T E) = .returns e :=
  rfl

/-- [expected.object.obs]/15, /17: `error()` on an object holding a value
violates the hardened precondition. -/
@[simp] theorem error_val (h : Bool) (v : T) :
    error h (.val v : Expected T E) = if h then .contractViolation else .undefinedBehavior := rfl

/-- [expected.object.obs]/3, /15: exactly one of `*x` and `x.error()` has
its hardened precondition satisfied. -/
theorem star_or_error (h : Bool) (x : Expected T E) :
    (∃ v, star h x = .returns v) ≠ (∃ e, error h x = .returns e) := by
  cases x <;> cases h <;> simp

/-- [expected.object.obs]/10, /11, /13, /14: `value()` returns *val* (resp.
`std::move(val)`) if `has_value()` is `true`, and otherwise throws
`bad_expected_access` constructed from `as_const(error())` (lvalue overloads)
resp. `std::move(error())` (rvalue overloads); `transfer` is that copy or
move of the error. -/
def value (transfer : E → E) (x : Expected T E) : Except (BadExpectedAccess E) T :=
  match x with
  | .val v => .ok v
  | .unex e => .error ⟨transfer e⟩

/-- [expected.object.obs]/10, /11: `value()` and the hardened `operator*`
agree whenever `value()` returns, and `value()` throws exactly when
`has_value()` is `false`. -/
theorem value_spec (transfer : E → E) (x : Expected T E) :
    (∀ v, value transfer x = .ok v ↔ x = .val v) ∧
    (∀ b, value transfer x = .error b ↔ ∃ e, x = .unex e ∧ b.error = transfer e) := by
  cases x with
  | val v => simp [value]
  | unex e =>
    refine ⟨fun v => by simp [value], fun b => ?_⟩
    cases b with
    | mk be =>
      simp only [value, Except.error.injEq, BadExpectedAccess.mk.injEq, unex.injEq,
        exists_eq_left']
      exact eq_comm

/-- [expected.object.obs]/20, /22 (*Returns*):
`has_value() ? **this : static_cast<T>(std::forward<U>(v))`
(with `std::move(**this)` for the rvalue overload); `conv` is the conversion
`static_cast<T>`. -/
def valueOr {U : Type} (conv : U → T) (x : Expected T E) (v : U) : T :=
  if x.hasValue then
    match x with
    | .val t => t
    | .unex _ => conv v
  else conv v

/-- [expected.object.obs]/24, /26 (*Returns*): `std::forward<G>(e)` if
`has_value()` is `true`, `error()` (resp. `std::move(error())`) otherwise;
`conv` is the implicit conversion of the argument to the return type `E`. -/
def errorOr {G : Type} (conv : G → E) (x : Expected T E) (e : G) : E :=
  match x with
  | .val _ => conv e
  | .unex u => u

/-- [expected.object.obs]/20: `value_or` on an object holding a value. -/
@[simp] theorem valueOr_val {U : Type} (conv : U → T) (t : T) (v : U) :
    valueOr conv (.val t : Expected T E) v = t := rfl

/-- [expected.object.obs]/20: `value_or` on an object holding an error. -/
@[simp] theorem valueOr_unex {U : Type} (conv : U → T) (e : E) (v : U) :
    valueOr conv (.unex e : Expected T E) v = conv v := rfl

/-- [expected.object.obs]/20, /24: `value_or` and `error_or` are dual under
exchanging the roles of value and error. -/
theorem errorOr_eq_valueOr_swap {G : Type} (conv : G → E) (x : Expected T E) (g : G) :
    errorOr conv x g =
      valueOr conv (match x with | .val t => (.unex t : Expected E T) | .unex e => .val e) g := by
  cases x <;> rfl

end Expected

namespace Object
variable (env : TypeEnv) (T E : QualType)

/-- [expected.object.obs] (declarations before /1): return type of
`operator->`: `const T*` for the `const` overload, `T*` otherwise. -/
def arrowType (const : Bool) : QualType :=
  .unqual (.pointer (if const then addConst T else T))

/-- [expected.object.obs] (declarations before /3 and /5): return type of
`operator*` for each ref-qualifier: `T&`, `const T&`, `T&&`, `const T&&`. -/
def starType (r : ObjectRef) : QualType := r.apply T

/-- [expected.object.obs] (declarations before /9 and /12): return type of
`value()` for each ref-qualifier. -/
def valueType' (r : ObjectRef) : QualType := r.apply T

/-- [expected.object.obs] (declarations before /15 and /17): return type of
`error()` for each ref-qualifier: `E&`, `const E&`, `E&&`, `const E&&`. -/
def errorRetType (r : ObjectRef) : QualType := r.apply E

/-- [expected.object.obs]/9, /12 (*Mandates*) of `value()`:
`is_copy_constructible_v<E>`, and for the rvalue overloads additionally
`is_constructible_v<E, decltype(std::move(error()))>`. -/
def valueMandates (r : ObjectRef) : Conformance :=
  mandates (env.copyConstructible E && (!r.isRvalue || env.constructible E [r.apply E]))

/-- [expected.object.obs]/19, /21 (*Mandates*) of `value_or(U&&)`:
`is_copy_constructible_v<T>` (`const&` overload) resp.
`is_move_constructible_v<T>` (`&&` overload), and `is_convertible_v<U, T>`. -/
def valueOrMandates (rvalue : Bool) (U : QualType) : Conformance :=
  mandates ((if rvalue then env.moveConstructible T else env.copyConstructible T) &&
    env.convertible U T)

/-- [expected.object.obs]/23, /25 (*Mandates*) of `error_or(G&&)`:
`is_copy_constructible_v<E>` (`const&` overload) resp.
`is_move_constructible_v<E>` (`&&` overload), and `is_convertible_v<G, E>`. -/
def errorOrMandates (rvalue : Bool) (G : QualType) : Conformance :=
  mandates ((if rvalue then env.moveConstructible E else env.copyConstructible E) &&
    env.convertible G E)

#guard starType Toy.int .constRref == addRRef Toy.constInt
#guard valueMandates Toy.env Toy.long .lref == .wellFormed
#guard valueMandates Toy.env Toy.long .rref == .wellFormed
#guard valueOrMandates Toy.env Toy.int false Toy.long == .wellFormed
#guard valueOrMandates Toy.env Toy.int true (Toy.env.unexpectedTy Toy.long) == .illFormed
#guard errorOrMandates Toy.env Toy.long true Toy.int == .wellFormed

#guard (Expected.val 3 : Expected Nat String).hasValueObs
#guard (Expected.unex "e" : Expected Nat String).hasError
#guard (Expected.val 3 : Expected Nat String).star true == .returns 3
#guard (Expected.unex "e" : Expected Nat String).star true == .contractViolation
#guard ((Expected.unex "e" : Expected Nat String).star false).behavior == .undefined
#guard (Expected.unex "e" : Expected Nat String).error false == .returns "e"
#guard (Expected.val 3 : Expected Nat String).value id == .ok 3
#guard (Expected.unex "e" : Expected Nat String).value id == .error ⟨"e"⟩
#guard (Expected.val 3 : Expected Nat String).valueOr id 5 == 3
#guard (Expected.unex "e" : Expected Nat String).valueOr id 5 == 5
#guard (Expected.val 3 : Expected Nat String).errorOr id "d" == "d"
#guard (Expected.unex "e" : Expected Nat String).errorOr id "d" == "e"

end Object

/-! ## [expected.object.monadic] -/

namespace Expected
variable {T E : Type}

/-- [expected.object.monadic]/4, /8 (*Effects*): `and_then`: if
`has_value()`, `invoke(f, val)`; otherwise `U(unexpect, error())`, where `U`
(the result type of `f`) is a specialization of `expected` with the same
`error_type` (/3, /7). -/
def andThen {X T' : Type} [ExpectedSpec X T' E] (x : Expected T E) (f : T → X) : X :=
  match x with
  | .val v => f v
  | .unex e => ExpectedSpec.ofUnex e

/-- [expected.object.monadic]/12, /16 (*Effects*): `or_else`: if
`has_value()`, `G(in_place, val)`; otherwise `invoke(f, error())`, where `G`
is a specialization of `expected` with the same `value_type` (/11, /15). -/
def orElse {X E' : Type} [ExpectedSpec X T E'] (x : Expected T E) (f : E → X) : X :=
  match x with
  | .val v => ExpectedSpec.ofVal v
  | .unex e => f e

/-- [expected.object.monadic]/20, /24 (*Effects*), case `is_void_v<U>` is
`false`: `transform` returns `expected<U, E>(unexpect, error())` if
`has_value()` is `false`, otherwise an object whose *has_val* is `true` and
whose *val* is direct-non-list-initialized with `invoke(f, val)`. -/
def transform {U : Type} (x : Expected T E) (f : T → U) : Expected U E :=
  match x with
  | .val v => .val (f v)
  | .unex e => .unex e

/-- [expected.object.monadic]/20, /24 (*Effects*), case `is_void_v<U>` is
`true`: `transform` evaluates `invoke(f, val)` and then returns
`expected<U, E>()`; `f` is not evaluated when `has_value()` is `false`. The
monad `m` carries the side effects of the evaluation. -/
def transformVoid {m : Type → Type} [Monad m] (x : Expected T E) (f : T → m Unit) :
    m (VoidExpected E) :=
  match x with
  | .val v => do f v; return .val
  | .unex e => return .unex e

/-- [expected.object.monadic]/28, /32 (*Returns*): `transform_error`: if
`has_value()`, `expected<T, G>(in_place, val)`; otherwise an object whose
*has_val* is `false` and whose *unex* is direct-non-list-initialized with
`invoke(f, error())`. -/
def transformError {G : Type} (x : Expected T E) (f : E → G) : Expected T G :=
  match x with
  | .val v => .val v
  | .unex e => .unex (f e)

/-- [expected.object.monadic]/4: `and_then` with the in-place constructor is
the identity. -/
theorem andThen_val (x : Expected T E) : x.andThen (fun v => (.val v : Expected T E)) = x := by
  cases x <;> rfl

/-- [expected.object.monadic]/4: `and_then` is associative. -/
theorem andThen_assoc {U V : Type} (x : Expected T E) (f : T → Expected U E)
    (g : U → Expected V E) :
    (x.andThen f).andThen g = x.andThen fun v => (f v).andThen g := by
  cases x <;> rfl

/-- [expected.object.monadic]/4: an error short-circuits `and_then`: `f` is
not invoked and the error is carried over. -/
theorem andThen_unex {U : Type} (e : E) (f : T → Expected U E) :
    (Expected.unex e : Expected T E).andThen f = .unex e := rfl

/-- [expected.object.monadic]/12: a value short-circuits `or_else`. -/
theorem orElse_val {G : Type} (v : T) (f : E → Expected T G) :
    (Expected.val v : Expected T E).orElse f = .val v := rfl

/-- [expected.object.monadic]/12: `or_else` is associative. -/
theorem orElse_assoc {G H : Type} (x : Expected T E) (f : E → Expected T G)
    (g : G → Expected T H) :
    (x.orElse f).orElse g = x.orElse fun e => (f e).orElse g := by
  cases x <;> rfl

/-- [expected.object.monadic]/20: `transform` preserves `has_value()`. -/
theorem transform_hasValue {U : Type} (x : Expected T E) (f : T → U) :
    (x.transform f).hasValue = x.hasValue := by cases x <;> rfl

/-- [expected.object.monadic]/20: `transform` is `and_then` followed by the
in-place constructor. -/
theorem transform_eq_andThen {U : Type} (x : Expected T E) (f : T → U) :
    x.transform f = x.andThen fun v => (.val (f v) : Expected U E) := by cases x <;> rfl

/-- [expected.object.monadic]/20: `transform` respects composition. -/
theorem transform_comp {U V : Type} (x : Expected T E) (f : T → U) (g : U → V) :
    (x.transform f).transform g = x.transform (g ∘ f) := by cases x <;> rfl

/-- [expected.object.monadic]/20: `transform` with the identity. -/
theorem transform_id (x : Expected T E) : x.transform id = x := by cases x <;> rfl

/-- [expected.object.monadic]/28: `transform_error` preserves
`has_value()`. -/
theorem transformError_hasValue {G : Type} (x : Expected T E) (f : E → G) :
    (x.transformError f).hasValue = x.hasValue := by cases x <;> rfl

/-- [expected.object.monadic]/28: `transform_error` respects composition. -/
theorem transformError_comp {G H : Type} (x : Expected T E) (f : E → G) (g : G → H) :
    (x.transformError f).transformError g = x.transformError (g ∘ f) := by cases x <;> rfl

/-- [expected.object.monadic]/28: `transform_error` is `or_else` followed by
the `unexpect` constructor. -/
theorem transformError_eq_orElse {G : Type} (x : Expected T E) (f : E → G) :
    x.transformError f = x.orElse fun e => (.unex (f e) : Expected T G) := by cases x <;> rfl

/-- [expected.object.monadic]/20, /28: `transform` and `transform_error`
act on different members and commute. -/
theorem transform_transformError {U G : Type} (x : Expected T E) (f : T → U) (g : E → G) :
    (x.transform f).transformError g = (x.transformError g).transform f := by cases x <;> rfl

/-- [expected.object.monadic]/20: in the `void` case the result has a value
iff the source has (no exceptions, no effects: `m = Id`). -/
theorem transformVoid_hasValue (x : Expected T E) (f : T → Id Unit) :
    (x.transformVoid f : VoidExpected E).hasValue = x.hasValue := by cases x <;> rfl

end Expected

namespace Object
variable (env : TypeEnv) (T E : QualType)

/-- [expected.object.monadic]: Which member of the object a monadic operation passes to the callable. -/
inductive Member where
  | val | unex
  deriving Repr, DecidableEq

/-- [expected.object.monadic]/1, /5, /9, /13: `remove_cvref_t<invoke_result_t<
F, A>>` where `A` is `decltype((val))` / `decltype(std::move(val))` (for
`and_then`) or `decltype(error())` / `decltype(std::move(error()))` (for
`or_else`), depending on the ref-qualifier `r`. `none` if `F` is not
invocable. -/
def bindResult (r : ObjectRef) (M : QualType) (F : QualType) : Option QualType :=
  (env.invokeResult F [r.apply M]).map removeCVRef

/-- [expected.object.monadic]/17, /21, /25, /29:
`remove_cv_t<invoke_result_t<F, A>>` for `transform` and
`transform_error`. -/
def mapResult (r : ObjectRef) (M : QualType) (F : QualType) : Option QualType :=
  (env.invokeResult F [r.apply M]).map removeCV

/-- [expected.object.monadic]/2, /6, /18, /22 (*Constraints*) of `and_then`
and `transform`: `is_constructible_v<E, decltype(error())>` (lvalue
overloads) resp. `is_constructible_v<E, decltype(std::move(error()))>`. -/
def valPathConstraints (r : ObjectRef) : Bool := env.constructible E [r.apply E]

/-- [expected.object.monadic]/10, /14, /26, /30 (*Constraints*) of `or_else`
and `transform_error`: `is_constructible_v<T, decltype((val))>` resp.
`is_constructible_v<T, decltype(std::move(val))>`. -/
def unexPathConstraints (r : ObjectRef) : Bool := env.constructible T [r.apply T]

/-- [expected.object.monadic]/3, /7 (*Mandates*) of `and_then`: `U` is a
specialization of `expected` and `is_same_v<typename U::error_type, E>`. -/
def andThenMandates (r : ObjectRef) (F : QualType) : Conformance :=
  mandates <|
    match (bindResult env r T F).bind env.asExpected with
    | some (_, E') => E' == E
    | none => false

/-- [expected.object.monadic]/11, /15 (*Mandates*) of `or_else`: `G` is a
specialization of `expected` and `is_same_v<typename G::value_type, T>`. -/
def orElseMandates (r : ObjectRef) (F : QualType) : Conformance :=
  mandates <|
    match (bindResult env r E F).bind env.asExpected with
    | some (T', _) => T' == T
    | none => false

/-- [expected.object.monadic]/4, /8, /12, /16: the return type (`auto`) of
`and_then` (`m = .val`) and `or_else` (`m = .unex`) is `U`, resp. `G`. -/
def bindReturnType (m : Member) (r : ObjectRef) (F : QualType) : Option QualType :=
  match m with
  | .val => bindResult env r T F
  | .unex => bindResult env r E F

/-- [expected.object.monadic]/19, /23 (*Mandates*) of `transform`: `U` is a
valid value type for `expected`, and if `is_void_v<U>` is `false` the
declaration `U u(invoke(std::forward<F>(f), val));` is well-formed. -/
def transformMandates (r : ObjectRef) (F : QualType) : Conformance :=
  mandates <|
    match mapResult env r T F with
    | some U => env.validValueType U && (isVoid U || env.initFromInvoke U F [r.apply T])
    | none => false

/-- [expected.object.monadic]/20, /24: the return type of `transform` is
`expected<U, E>`. -/
def transformReturnType (r : ObjectRef) (F : QualType) : Option QualType :=
  (mapResult env r T F).map fun U => env.expectedTy U E

/-- [expected.object.monadic]/27, /31 (*Mandates*) of `transform_error`: `G`
is a valid template argument for `unexpected` and the declaration
`G g(invoke(std::forward<F>(f), error()));` is well-formed. -/
def transformErrorMandates (r : ObjectRef) (F : QualType) : Conformance :=
  mandates <|
    match mapResult env r E F with
    | some G => env.validUnexpectedArg G && env.initFromInvoke G F [r.apply E]
    | none => false

/-- [expected.object.monadic]/28, /32: the return type of `transform_error`
is `expected<T, G>`. -/
def transformErrorReturnType (r : ObjectRef) (F : QualType) : Option QualType :=
  (mapResult env r E F).map fun G => env.expectedTy T G

/-- [expected.object.monadic]/19 with [expected.object.general]/2: if the
*Mandates* of `transform` hold, the returned `expected<U, E>` has a valid
value type, so its instantiation is well-formed whenever `E` is a valid
argument for `unexpected`. -/
theorem transform_instantiation (r : ObjectRef) (F : QualType)
    (hE : env.validUnexpectedArg E = true)
    (h : transformMandates env T r F = .wellFormed) :
    ∃ U, mapResult env r T F = some U ∧ instantiation env U E = .wellFormed := by
  rw [transformMandates, mandates_wellFormed] at h
  cases hm : mapResult env r T F with
  | none => simp [hm] at h
  | some U =>
    simp only [hm, Bool.and_eq_true] at h
    exact ⟨U, rfl, by simp [instantiation, h.1, hE]⟩

/-- [expected.object.monadic]/27 with [expected.object.general]/2: likewise
for `transform_error` and `expected<T, G>`. -/
theorem transformError_instantiation (r : ObjectRef) (F : QualType)
    (hT : env.validValueType T = true)
    (h : transformErrorMandates env E r F = .wellFormed) :
    ∃ G, mapResult env r E F = some G ∧ instantiation env T G = .wellFormed := by
  rw [transformErrorMandates, mandates_wellFormed] at h
  cases hm : mapResult env r E F with
  | none => simp [hm] at h
  | some G =>
    simp only [hm, Bool.and_eq_true] at h
    exact ⟨G, rfl, by simp [instantiation, h.1, hT]⟩

/-! ### Checks -/

/-- [expected.object.monadic]: a toy environment with two callables:
class 10 maps `int&` to `expected<long, long>`, class 11 maps `int&` to
`const long` and `long&` to `int`. -/
def monadicEnv : TypeEnv :=
  { Toy.env with
    invokeResult := fun F args =>
      if F == .unqual (.class_ ⟨10⟩) && args == [addLRef Toy.int] then
        some (Toy.env.expectedTy Toy.long Toy.long)
      else if F == .unqual (.class_ ⟨11⟩) && args == [addLRef Toy.int] then
        some (addConst Toy.long)
      else if F == .unqual (.class_ ⟨11⟩) && args == [addLRef Toy.long] then
        some Toy.int
      else none
    initFromInvoke := fun _ F _ => F == .unqual (.class_ ⟨11⟩) }

#guard valPathConstraints monadicEnv Toy.long .lref
#guard unexPathConstraints monadicEnv Toy.int .constRref
#guard andThenMandates monadicEnv Toy.int Toy.long .lref (.unqual (.class_ ⟨10⟩)) == .wellFormed
-- error types differ
#guard andThenMandates monadicEnv Toy.int Toy.int .lref (.unqual (.class_ ⟨10⟩)) == .illFormed
-- result is not a specialization of `expected`
#guard andThenMandates monadicEnv Toy.int Toy.long .lref (.unqual (.class_ ⟨11⟩)) == .illFormed
#guard orElseMandates monadicEnv Toy.int Toy.long .lref (.unqual (.class_ ⟨11⟩)) == .illFormed
#guard transformMandates monadicEnv Toy.int .lref (.unqual (.class_ ⟨11⟩)) == .wellFormed
-- `remove_cv_t` is applied to the result: `expected<long, long>`
#guard transformReturnType monadicEnv Toy.int Toy.long .lref (.unqual (.class_ ⟨11⟩))
  == some (Toy.env.expectedTy Toy.long Toy.long)
#guard transformErrorMandates monadicEnv Toy.long .lref (.unqual (.class_ ⟨11⟩)) == .wellFormed
#guard transformErrorReturnType monadicEnv Toy.int Toy.long .lref (.unqual (.class_ ⟨11⟩))
  == some (Toy.env.expectedTy Toy.int Toy.int)

/-- [expected.object.monadic]: a callable for the checks: halve even
numbers, fail on odd ones. -/
def halve (n : Nat) : Expected Nat String := if n % 2 == 0 then .val (n / 2) else .unex "odd"

#guard (Expected.val 8 : Expected Nat String).andThen halve == .val 4
#guard ((Expected.val 6 : Expected Nat String).andThen halve).andThen halve == .unex "odd"
#guard (Expected.unex "e" : Expected Nat String).andThen halve == .unex "e"
#guard (Expected.unex "e" : Expected Nat String).orElse
  (fun s => (.val s.length : Expected Nat Nat)) == .val 1
#guard (Expected.val 2 : Expected Nat String).orElse
  (fun s => (.unex s.length : Expected Nat Nat)) == .val 2
#guard (Expected.val 2 : Expected Nat String).transform (· + 1) == .val 3
#guard (Expected.unex "e" : Expected Nat String).transform (· + 1) == .unex "e"
#guard (Expected.unex "e" : Expected Nat String).transformError String.length == .unex 1
#guard (Expected.val 2 : Expected Nat String).transformError String.length == .val 2
-- `transform` to `void`: the callable is evaluated (here: logged) only for a value
#guard (((Expected.val 2 : Expected Nat String).transformVoid
  (fun n => modify (· ++ [n]) : Nat → StateM (List Nat) Unit)).run [] |>.run) == (.val, [2])
#guard (((Expected.unex "e" : Expected Nat String).transformVoid
  (fun n => modify (· ++ [n]) : Nat → StateM (List Nat) Unit)).run [] |>.run) == (.unex "e", [])

end Object

/-! ## [expected.object.eq] -/

namespace Expected
variable {T E T2 E2 : Type}

/-- [expected.object.eq]/2 (*Returns*): `operator==(const expected& x,
const expected<T2, E2>& y)`: `false` if `x.has_value()` does not equal
`y.has_value()`; otherwise `*x == *y` if `x.has_value()`; otherwise
`x.error() == y.error()`. `eqT`, `eqE` are those two expressions. -/
def eq (eqT : T → T2 → Bool) (eqE : E → E2 → Bool) (x : Expected T E) (y : Expected T2 E2) :
    Bool :=
  if x.hasValue != y.hasValue then false
  else
    match x, y with
    | .val a, .val b => eqT a b
    | .unex a, .unex b => eqE a b
    | _, _ => false

/-- [expected.object.eq]/4 (*Returns*): `operator==(const expected& x,
const T2& v)`: `*x == v` if `x.has_value()`, otherwise `false`. -/
def eqValue (eqT : T → T2 → Bool) (x : Expected T E) (v : T2) : Bool :=
  match x with
  | .val a => eqT a v
  | .unex _ => false

/-- [expected.object.eq]/6 (*Returns*): `operator==(const expected& x,
const unexpected<E2>& e)`: `x.error() == e.error()` if `!x.has_value()`,
otherwise `false`. -/
def eqUnexpected (eqE : E → E2 → Bool) (x : Expected T E) (e : E2) : Bool :=
  match x with
  | .val _ => false
  | .unex a => eqE a e

/-- [expected.object.eq]/2: objects in different states are unequal. -/
theorem eq_false_of_hasValue_ne (eqT : T → T2 → Bool) (eqE : E → E2 → Bool) (x : Expected T E)
    (y : Expected T2 E2) (h : x.hasValue ≠ y.hasValue) : eq eqT eqE x y = false := by
  cases x <;> cases y <;> simp_all [eq, hasValue]

/-- [expected.object.eq]/2: when the member comparisons decide equality, so
does `operator==`. -/
theorem eq_iff [DecidableEq T] [DecidableEq E] (x y : Expected T E) :
    eq (fun a b => decide (a = b)) (fun a b => decide (a = b)) x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [eq, hasValue]

/-- [expected.object.eq]/2, /4: comparing with a value is comparing with an
`expected` holding that value. -/
theorem eqValue_eq (eqT : T → T2 → Bool) (eqE : E → E2 → Bool) (x : Expected T E) (v : T2) :
    eqValue eqT x v = eq eqT eqE x (.val v) := by cases x <;> rfl

/-- [expected.object.eq]/2, /6: comparing with an `unexpected` is comparing
with an `expected` holding that error. -/
theorem eqUnexpected_eq (eqT : T → T2 → Bool) (eqE : E → E2 → Bool) (x : Expected T E)
    (e : E2) : eqUnexpected eqE x e = eq eqT eqE x (.unex e) := by cases x <;> rfl

/-- [expected.object.eq]/2: `operator==` is symmetric when the member
comparisons are (with the argument types exchanged). -/
theorem eq_symm (eqT : T → T2 → Bool) (eqE : E → E2 → Bool) (eqT' : T2 → T → Bool)
    (eqE' : E2 → E → Bool) (hT : ∀ a b, eqT a b = eqT' b a) (hE : ∀ a b, eqE a b = eqE' b a)
    (x : Expected T E) (y : Expected T2 E2) : eq eqT eqE x y = eq eqT' eqE' y x := by
  cases x <;> cases y <;> simp [eq, hasValue, hT, hE]

end Expected

namespace Object
variable (env : TypeEnv) (T E : QualType)

/-- [expected.object.eq]/1 (*Constraints*, with the *requires-clause*
`!is_void_v<T2>` of the declaration): `*x == *y` and
`x.error() == y.error()` are well-formed and their results are convertible to
`bool`. -/
def eqConstraints (T2 E2 : QualType) : Bool :=
  !isVoid T2 &&
  env.eqComparable (constLRef T) (constLRef T2) &&
  env.eqComparable (constLRef E) (constLRef E2)

/-- [expected.object.eq]/3 (*Constraints*): `T2` is not a specialization of
`expected`, and `*x == v` is well-formed with a result convertible to
`bool`. -/
def eqValueConstraints (T2 : QualType) : Bool :=
  !env.isExpectedSpec T2 && env.eqComparable (constLRef T) (constLRef T2)

/-- [expected.object.eq]/5 (*Constraints*): `x.error() == e.error()` is
well-formed and its result is convertible to `bool`. -/
def eqUnexpectedConstraints (E2 : QualType) : Bool :=
  env.eqComparable (constLRef E) (constLRef E2)

#guard eqConstraints Toy.env Toy.int Toy.long Toy.long Toy.int
#guard !eqConstraints Toy.env Toy.int Toy.long Toy.void Toy.int
#guard eqValueConstraints Toy.env Toy.int Toy.long
#guard !eqValueConstraints Toy.env Toy.int (Toy.env.expectedTy Toy.int Toy.long)
#guard eqUnexpectedConstraints Toy.env Toy.long Toy.int

#guard Expected.eq (· == ·) (· == ·) (.val 1 : Expected Nat String) (.val 1 : Expected Nat String)
#guard !Expected.eq (· == ·) (· == ·) (.val 1 : Expected Nat String) (.val 2 : Expected Nat String)
#guard !Expected.eq (· == ·) (· == ·) (.val 1 : Expected Nat String) (.unex "1" : Expected Nat String)
#guard Expected.eq (· == ·) (· == ·) (.unex "a" : Expected Nat String) (.unex "a" : Expected Nat String)
-- heterogeneous: `expected<Nat, String> == expected<Int, String>`
#guard Expected.eq (fun (a : Nat) (b : Int) => (a : Int) == b) (· == ·)
  (.val 1 : Expected Nat String) (.val 1 : Expected Int String)
#guard Expected.eqValue (· == ·) (.val 1 : Expected Nat String) 1
#guard !Expected.eqValue (· == ·) (.unex "e" : Expected Nat String) 1
#guard Expected.eqUnexpected (· == ·) (.unex "e" : Expected Nat String) "e"
#guard !Expected.eqUnexpected (· == ·) (.val 1 : Expected Nat String) "e"

end Object

end CppStd.Utilities.Part05
