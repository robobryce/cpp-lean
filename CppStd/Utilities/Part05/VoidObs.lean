import CppStd.Utilities.Part05.Void

/-!
# [expected.void.obs], [expected.void.monadic], [expected.void.eq]
-/

namespace CppStd.Utilities.Part05
open CppStd

namespace VoidExpected
variable {E : Type}

/-! ## [expected.void.obs] -/

/-- [expected.void.obs]/1 (*Returns*): `has_value()` returns *has_val*. -/
def hasValueObs (x : VoidExpected E) : Bool := x.toRep.hasVal

/-- [expected.void.obs]/1 (*Returns*): `explicit operator bool()` returns
*has_val*. -/
def operatorBool (x : VoidExpected E) : Bool := x.toRep.hasVal

/-- [expected.void.obs]/2 (*Effects*): `has_error()` is equivalent to
`return !has_value();`. -/
def hasError (x : VoidExpected E) : Bool := !x.hasValueObs

/-- [expected.void.obs]/1: the observer agrees with the abstract state. -/
theorem hasValueObs_eq (x : VoidExpected E) : x.hasValueObs = x.hasValue := toRep_hasVal x

/-- [expected.void.obs]/2: `has_error()` holds exactly when the object
holds an error. -/
theorem hasError_iff (x : VoidExpected E) : x.hasError = true ↔ ∃ e, x = .unex e := by
  cases x <;> simp [hasError, hasValueObs, toRep]

/-- [expected.void.obs]/3 (*Hardened preconditions*: `has_value()` is
`true`): `operator*`, which returns `void`. -/
def star (hardened : Bool) (x : VoidExpected E) : HardenedResult Unit :=
  hardenedCall hardened x.hasValueObs fun _ => ()

/-- [expected.void.obs]/8–/11 (*Hardened preconditions*: `has_value()` is
`false`; *Returns*: *unex*, resp. `std::move(unex)`): `error()`. -/
def error (hardened : Bool) (x : VoidExpected E) : HardenedResult E :=
  hardenedCall hardened (!x.hasValueObs) fun _ =>
    match x with
    | .unex e => e
    | .val => by simp [hasValueObs, toRep] at *

/-- [expected.void.obs]/3: `*x` returns iff the object has a value. -/
theorem star_returns (h : Bool) (x : VoidExpected E) :
    star h x = .returns () ↔ x.hasValue = true := by
  cases x <;> cases h <;> simp [star, hardenedCall, hasValueObs, toRep, hasValue]

/-- [expected.void.obs]/9, /11: `error()` on an object holding `e` returns
`e`. -/
@[simp] theorem error_unex (h : Bool) (e : E) : error h (.unex e) = .returns e := rfl

/-- [expected.void.obs]/8, /10: `error()` on an object with a value violates
the hardened precondition. -/
@[simp] theorem error_val (h : Bool) :
    error h (.val : VoidExpected E) = if h then .contractViolation else .undefinedBehavior := rfl

/-- [expected.void.obs]/5, /7 (*Throws*): `value()` throws
`bad_expected_access(error())` (`const&` overload) resp.
`bad_expected_access(std::move(error()))` (`&&` overload) if `has_value()`
is `false`; otherwise it returns (`void`). `transfer` is the copy or move of
the error. -/
def value (transfer : E → E) (x : VoidExpected E) : Except (BadExpectedAccess E) Unit :=
  match x with
  | .val => .ok ()
  | .unex e => .error ⟨transfer e⟩

/-- [expected.void.obs]/5, /7: `value()` throws exactly when `has_value()`
is `false`, and the exception carries the error. -/
theorem value_throws (transfer : E → E) (x : VoidExpected E) (b : BadExpectedAccess E) :
    value transfer x = .error b ↔ ∃ e, x = .unex e ∧ b.error = transfer e := by
  cases x with
  | val => simp [value]
  | unex e =>
    cases b with
    | mk be =>
      simp only [value, Except.error.injEq, BadExpectedAccess.mk.injEq, unex.injEq,
        exists_eq_left']
      exact eq_comm

/-- [expected.void.obs]/13, /15 (*Returns*): `error_or`: `std::forward<G>(e)`
if `has_value()` is `true`, `error()` (resp. `std::move(error())`)
otherwise. -/
def errorOr {G : Type} (conv : G → E) (x : VoidExpected E) (e : G) : E :=
  match x with
  | .val => conv e
  | .unex u => u

/-- [expected.void.obs]/13 and [expected.object.obs]/24: `error_or` of the
specialization agrees with that of the primary template under the embedding
of `expected<void, E>` as a sum. -/
theorem errorOr_toExpected {G : Type} (conv : G → E) (x : VoidExpected E) (g : G) :
    errorOr conv x g = x.toExpected.errorOr conv g := by cases x <;> rfl

/-! ## [expected.void.monadic] -/

/-- [expected.void.monadic]/4, /8 (*Effects*): `and_then`: if `has_value()`,
`invoke(f)`; otherwise `U(unexpect, error())`. -/
def andThen {X T' : Type} [ExpectedSpec X T' E] (x : VoidExpected E) (f : Unit → X) : X :=
  match x with
  | .val => f ()
  | .unex e => ExpectedSpec.ofUnex e

/-- [expected.void.monadic]/11, /14 (*Effects*): `or_else`: if `has_value()`,
`G()`; otherwise `invoke(f, error())`. `G` is a specialization of `expected`
whose `value_type` is `T` (*cv* `void`), so `G()` holds a value. -/
def orElse {X E' : Type} [ExpectedSpec X Unit E'] (x : VoidExpected E) (f : E → X) : X :=
  match x with
  | .val => ExpectedSpec.ofVal ()
  | .unex e => f e

/-- [expected.void.monadic]/18, /22 (*Effects*), case `is_void_v<U>` is
`false`: `expected<U, E>(unexpect, error())` if `has_value()` is `false`,
otherwise an object whose *val* is direct-non-list-initialized with
`invoke(f)`. -/
def transform {U : Type} (x : VoidExpected E) (f : Unit → U) : Expected U E :=
  match x with
  | .val => .val (f ())
  | .unex e => .unex e

/-- [expected.void.monadic]/18, /22 (*Effects*), case `is_void_v<U>` is
`true`: evaluates `invoke(f)` and then returns `expected<U, E>()`; `f` is not
evaluated if `has_value()` is `false`. -/
def transformVoid {m : Type → Type} [Monad m] (x : VoidExpected E) (f : Unit → m Unit) :
    m (VoidExpected E) :=
  match x with
  | .val => do f (); return .val
  | .unex e => return .unex e

/-- [expected.void.monadic]/25, /28 (*Returns*): `transform_error`:
`expected<T, G>()` if `has_value()`; otherwise an object whose *has_val* is
`false` and whose *unex* is direct-non-list-initialized with
`invoke(f, error())`. -/
def transformError {G : Type} (x : VoidExpected E) (f : E → G) : VoidExpected G :=
  match x with
  | .val => .val
  | .unex e => .unex (f e)

/-- [expected.void.monadic]/4 and [expected.object.monadic]/4: `and_then`
agrees with the primary template's under the embedding. -/
theorem andThen_toExpected {X T' : Type} [ExpectedSpec X T' E] (x : VoidExpected E)
    (f : Unit → X) : x.andThen f = x.toExpected.andThen f := by cases x <;> rfl

/-- [expected.void.monadic]/11: `or_else` with a value yields a value. -/
theorem orElse_val {G : Type} (f : E → VoidExpected G) :
    (VoidExpected.val : VoidExpected E).orElse f = .val := rfl

/-- [expected.void.monadic]/4: an error short-circuits `and_then`. -/
theorem andThen_unex (e : E) (f : Unit → VoidExpected E) : (unex e).andThen f = .unex e := rfl

/-- [expected.void.monadic]/4: `and_then` is associative. -/
theorem andThen_assoc (x : VoidExpected E) (f g : Unit → VoidExpected E) :
    (x.andThen f).andThen g = x.andThen fun _ => (f ()).andThen g := by cases x <;> rfl

/-- [expected.void.monadic]/18: `transform` preserves `has_value()`. -/
theorem transform_hasValue {U : Type} (x : VoidExpected E) (f : Unit → U) :
    (x.transform f).hasValue = x.hasValue := by cases x <;> rfl

/-- [expected.void.monadic]/25: `transform_error` preserves `has_value()`. -/
theorem transformError_hasValue {G : Type} (x : VoidExpected E) (f : E → G) :
    (x.transformError f).hasValue = x.hasValue := by cases x <;> rfl

/-- [expected.void.monadic]/25: `transform_error` respects composition. -/
theorem transformError_comp {G H : Type} (x : VoidExpected E) (f : E → G) (g : G → H) :
    (x.transformError f).transformError g = x.transformError (g ∘ f) := by cases x <;> rfl

/-- [expected.void.monadic]/25 and [expected.object.monadic]/28:
`transform_error` agrees with the primary template's under the embedding. -/
theorem transformError_toExpected {G : Type} (x : VoidExpected E) (f : E → G) :
    (x.transformError f).toExpected = x.toExpected.transformError f := by cases x <;> rfl

/-! ## [expected.void.eq] -/

/-- [expected.void.eq]/2 (*Returns*): `operator==(const expected& x,
const expected<T2, E2>& y)` with `is_void_v<T2>`: `false` if `x.has_value()`
does not equal `y.has_value()`; otherwise `true` if `x.has_value()`;
otherwise `x.error() == y.error()`. -/
def eq {E2 : Type} (eqE : E → E2 → Bool) (x : VoidExpected E) (y : VoidExpected E2) : Bool :=
  if x.hasValue != y.hasValue then false
  else
    match x, y with
    | .unex a, .unex b => eqE a b
    | _, _ => x.hasValue

/-- [expected.void.eq]/4 (*Returns*): `operator==(const expected& x,
const unexpected<E2>& e)`: `x.error() == e.error()` if `!x.has_value()`,
otherwise `false`. -/
def eqUnexpected {E2 : Type} (eqE : E → E2 → Bool) (x : VoidExpected E) (e : E2) : Bool :=
  match x with
  | .val => false
  | .unex a => eqE a e

/-- [expected.void.eq]/2: when the error comparison decides equality, so
does `operator==`. -/
theorem eq_iff [DecidableEq E] (x y : VoidExpected E) :
    eq (fun a b => decide (a = b)) x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [eq, hasValue]

/-- [expected.void.eq]/2 and [expected.object.eq]/2: `operator==` agrees with
the primary template's under the embedding, where two `void` values compare
equal. -/
theorem eq_toExpected {E2 : Type} (eqE : E → E2 → Bool) (x : VoidExpected E)
    (y : VoidExpected E2) :
    eq eqE x y = Expected.eq (fun _ _ => true) eqE x.toExpected y.toExpected := by
  cases x <;> cases y <;> rfl

/-- [expected.void.eq]/2, /4: comparing with an `unexpected` is comparing
with an `expected` holding that error. -/
theorem eqUnexpected_eq {E2 : Type} (eqE : E → E2 → Bool) (x : VoidExpected E) (e : E2) :
    eqUnexpected eqE x e = eq eqE x (.unex e) := by cases x <;> rfl

end VoidExpected

namespace Void
variable (env : TypeEnv) (T E : QualType)

/-- [expected.void.obs] (declarations before /8 and /10): return type of
`error()` for each ref-qualifier. -/
def errorRetType (r : ObjectRef) : QualType := r.apply E

/-- [expected.void.obs]/4, /6 (*Mandates*) of `value()`:
`is_copy_constructible_v<E>`, and for the `&&` overload additionally
`is_move_constructible_v<E>`. -/
def valueMandates (rvalue : Bool) : Conformance :=
  mandates (env.copyConstructible E && (!rvalue || env.moveConstructible E))

/-- [expected.void.obs]/12, /14 (*Mandates*) of `error_or(G&&)`:
`is_copy_constructible_v<E>` (`const&`) resp. `is_move_constructible_v<E>`
(`&&`), and `is_convertible_v<G, E>`. -/
def errorOrMandates (rvalue : Bool) (G : QualType) : Conformance :=
  mandates ((if rvalue then env.moveConstructible E else env.copyConstructible E) &&
    env.convertible G E)

/-- [expected.void.obs]/12 and [expected.object.obs]/23: the *Mandates* of
`error_or` coincide with the primary template's. -/
theorem errorOrMandates_eq (rvalue : Bool) (G : QualType) :
    errorOrMandates env E rvalue G = Object.errorOrMandates env E rvalue G := rfl

/-- [expected.void.monadic]/1, /5: `U` is
`remove_cvref_t<invoke_result_t<F>>` (`and_then`). -/
def andThenResult (F : QualType) : Option QualType :=
  (env.invokeResult F []).map removeCVRef

/-- [expected.void.monadic]/9, /12: `G` is `remove_cvref_t<invoke_result_t<F,
decltype(error())>>` resp. with `decltype(std::move(error()))`
(`or_else`). -/
def orElseResult (r : ObjectRef) (F : QualType) : Option QualType :=
  Object.bindResult env r E F

/-- [expected.void.monadic]/2, /6, /16, /20 (*Constraints*) of `and_then`
and `transform`: `is_constructible_v<E, decltype(error())>` resp.
`is_constructible_v<E, decltype(std::move(error()))>`. (`or_else` and
`transform_error` have no *Constraints* in the specialization.) -/
def valPathConstraints (r : ObjectRef) : Bool := env.constructible E [r.apply E]

/-- [expected.void.monadic]/3, /7 (*Mandates*) of `and_then`: `U` is a
specialization of `expected` and `is_same_v<typename U::error_type, E>`. -/
def andThenMandates (F : QualType) : Conformance :=
  mandates <|
    match (andThenResult env F).bind env.asExpected with
    | some (_, E') => E' == E
    | none => false

/-- [expected.void.monadic]/10, /13 (*Mandates*) of `or_else`: `G` is a
specialization of `expected` and `is_same_v<typename G::value_type, T>`. -/
def orElseMandates (r : ObjectRef) (F : QualType) : Conformance :=
  mandates <|
    match (orElseResult env E r F).bind env.asExpected with
    | some (T', _) => T' == T
    | none => false

/-- [expected.void.monadic]/15, /19: `U` is
`remove_cv_t<invoke_result_t<F>>` (`transform`). -/
def transformResult (F : QualType) : Option QualType :=
  (env.invokeResult F []).map removeCV

/-- [expected.void.monadic]/17, /21 (*Mandates*) of `transform`: `U` is a
valid value type for `expected`, and if `is_void_v<U>` is `false` the
declaration `U u(invoke(std::forward<F>(f)));` is well-formed. -/
def transformMandates (F : QualType) : Conformance :=
  mandates <|
    match transformResult env F with
    | some U => env.validValueType U && (isVoid U || env.initFromInvoke U F [])
    | none => false

/-- [expected.void.monadic]/18, /22: the return type of `transform` is
`expected<U, E>`. -/
def transformReturnType (F : QualType) : Option QualType :=
  (transformResult env F).map fun U => env.expectedTy U E

/-- [expected.void.monadic]/23, /26: `G` is `remove_cv_t<invoke_result_t<F,
decltype(error())>>` resp. with `decltype(std::move(error()))`
(`transform_error`). -/
def transformErrorResult (r : ObjectRef) (F : QualType) : Option QualType :=
  Object.mapResult env r E F

/-- [expected.void.monadic]/24, /27 (*Mandates*) of `transform_error`: `G`
is a valid template argument for `unexpected` and the declaration
`G g(invoke(std::forward<F>(f), error()));` is well-formed. -/
def transformErrorMandates (r : ObjectRef) (F : QualType) : Conformance :=
  mandates <|
    match transformErrorResult env E r F with
    | some G => env.validUnexpectedArg G && env.initFromInvoke G F [r.apply E]
    | none => false

/-- [expected.void.monadic]/25, /28: the return type of `transform_error` is
`expected<T, G>`. -/
def transformErrorReturnType (r : ObjectRef) (F : QualType) : Option QualType :=
  (transformErrorResult env E r F).map fun G => env.expectedTy T G

/-- [expected.void.monadic]/24 with [expected.void.general]/2: if the
*Mandates* of `transform_error` hold, instantiating the returned
`expected<T, G>` is well-formed. -/
theorem transformError_instantiation (r : ObjectRef) (F : QualType)
    (h : transformErrorMandates env E r F = .wellFormed) :
    ∃ G, transformErrorResult env E r F = some G ∧ instantiation env G = .wellFormed := by
  rw [transformErrorMandates, mandates_wellFormed] at h
  cases hm : transformErrorResult env E r F with
  | none => simp [hm] at h
  | some G =>
    simp only [hm, Bool.and_eq_true] at h
    exact ⟨G, rfl, by simp [instantiation, h.1]⟩

/-- [expected.void.eq]/1 (*Constraints*, with the *requires-clause*
`is_void_v<T2>` of the declaration): `x.error() == y.error()` is well-formed
and its result is convertible to `bool`. -/
def eqConstraints (T2 E2 : QualType) : Bool :=
  isVoid T2 && env.eqComparable (constLRef E) (constLRef E2)

/-- [expected.void.eq]/3 (*Constraints*): `x.error() == e.error()` is
well-formed and its result is convertible to `bool`. -/
def eqUnexpectedConstraints (E2 : QualType) : Bool :=
  env.eqComparable (constLRef E) (constLRef E2)

/-- [expected.void.eq]/1 and [expected.object.eq]/1: for given `T2` at most
one of the two `operator==(const expected&, const expected<T2, E2>&)`
templates (primary: `!is_void_v<T2>`; specialization: `is_void_v<T2>`) is
viable. -/
theorem eqConstraints_exclusive (T' T2 E2 : QualType) :
    ¬(eqConstraints env E T2 E2 = true ∧ Object.eqConstraints env T' E T2 E2 = true) := by
  simp only [eqConstraints, Object.eqConstraints, Bool.and_eq_true]
  rintro ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩
  simp [h1] at h2

/-! ### Checks -/

/-- [expected.void.monadic]: a toy environment with two callables: class 10
maps `()` to `expected<void, long>`, class 11 maps `()` to `int` and `long&`
to `int`. -/
def monadicEnv : TypeEnv :=
  { Toy.env with
    invokeResult := fun F args =>
      if F == .unqual (.class_ ⟨10⟩) && args == [] then
        some (Toy.env.expectedTy Toy.void Toy.long)
      else if F == .unqual (.class_ ⟨11⟩) && (args == [] || args == [addLRef Toy.long]) then
        some Toy.int
      else none
    initFromInvoke := fun _ F _ => F == .unqual (.class_ ⟨11⟩) }

#guard valueMandates Toy.env Toy.long false == .wellFormed
#guard valueMandates Toy.env Toy.long true == .wellFormed
#guard errorOrMandates Toy.env Toy.long false Toy.int == .wellFormed
#guard valPathConstraints monadicEnv Toy.long .rref
#guard andThenMandates monadicEnv Toy.long (.unqual (.class_ ⟨10⟩)) == .wellFormed
#guard andThenMandates monadicEnv Toy.int (.unqual (.class_ ⟨10⟩)) == .illFormed
#guard andThenMandates monadicEnv Toy.long (.unqual (.class_ ⟨11⟩)) == .illFormed
#guard orElseMandates monadicEnv Toy.void Toy.long .lref (.unqual (.class_ ⟨11⟩)) == .illFormed
#guard transformMandates monadicEnv (.unqual (.class_ ⟨11⟩)) == .wellFormed
#guard transformReturnType monadicEnv Toy.long (.unqual (.class_ ⟨11⟩))
  == some (Toy.env.expectedTy Toy.int Toy.long)
#guard transformErrorMandates monadicEnv Toy.long .lref (.unqual (.class_ ⟨11⟩)) == .wellFormed
#guard transformErrorReturnType monadicEnv Toy.void Toy.long .lref (.unqual (.class_ ⟨11⟩))
  == some (Toy.env.expectedTy Toy.void Toy.int)
#guard eqConstraints Toy.env Toy.long Toy.void Toy.int
#guard !eqConstraints Toy.env Toy.long Toy.int Toy.int
#guard eqUnexpectedConstraints Toy.env Toy.long Toy.int

#guard (VoidExpected.val : VoidExpected String).hasValueObs
#guard (VoidExpected.unex "e").hasError
#guard (VoidExpected.val : VoidExpected String).star true == .returns ()
#guard (VoidExpected.unex "e").star true == .contractViolation
#guard ((VoidExpected.unex "e").star false).behavior == .undefined
#guard (VoidExpected.unex "e").error true == .returns "e"
#guard (VoidExpected.val : VoidExpected String).value id == .ok ()
#guard (VoidExpected.unex "e").value id == .error ⟨"e"⟩
#guard (VoidExpected.val : VoidExpected String).errorOr id "d" == "d"
#guard (VoidExpected.unex "e").errorOr id "d" == "e"
#guard (VoidExpected.val : VoidExpected String).andThen
  (fun _ => (.val 1 : Expected Nat String)) == .val 1
#guard (VoidExpected.unex "e").andThen (fun _ => (.val 1 : Expected Nat String)) == .unex "e"
#guard (VoidExpected.unex "e").orElse (fun s => (.unex s.length : VoidExpected Nat)) == .unex 1
#guard (VoidExpected.val : VoidExpected String).orElse
  (fun s => (.unex s.length : VoidExpected Nat)) == .val
#guard (VoidExpected.val : VoidExpected String).transform (fun _ => 7) == .val 7
#guard (VoidExpected.unex "e").transform (fun _ => 7) == .unex "e"
#guard (VoidExpected.unex "e").transformError String.length == .unex 1
#guard (((VoidExpected.val : VoidExpected String).transformVoid
  (fun _ => modify (· + 1) : Unit → StateM Nat Unit)).run 0 |>.run) == (.val, 1)
#guard (((VoidExpected.unex "e").transformVoid
  (fun _ => modify (· + 1) : Unit → StateM Nat Unit)).run 0 |>.run) == (.unex "e", 0)
#guard VoidExpected.eq (· == ·) (.val : VoidExpected String) (.val : VoidExpected String)
#guard !VoidExpected.eq (· == ·) (.val : VoidExpected String) (.unex "e")
#guard VoidExpected.eq (· == ·) (.unex "e") (.unex "e")
#guard !VoidExpected.eq (· == ·) (.unex "e") (.unex "f")
#guard VoidExpected.eqUnexpected (· == ·) (.unex "e") "e"
#guard !VoidExpected.eqUnexpected (· == ·) (.val : VoidExpected String) "e"

end Void

end CppStd.Utilities.Part05
