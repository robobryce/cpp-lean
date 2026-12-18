import CppStd.Utilities.Part03.Assign

/-!
# [optional.iterators], [optional.observe], [optional.monadic]

Iterator support, observers and monadic operations of the primary template
`optional<T>`. (`reset`, [optional.mod], is in `Assign.lean`.)
-/

namespace CppStd.Utilities.Part03

variable {ε α β : Type}

/-- Decidable equality of evaluation results, used by the checks of this unit. -/
instance instDecEqExcept [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

/-! ## [optional.iterators] -/

/-- Iterator categories/concepts relevant to [optional.iterators]/1
([iterator.concepts], [iterator.cpp17]). -/
inductive IterStrength where
  | input | forward | bidirectional | randomAccess | contiguous
  deriving Repr, DecidableEq

/-- [optional.iterators]/1–2: the implementation-defined types
`optional<T>::iterator` and `optional<T>::const_iterator`, described by the
properties the draft constrains. -/
structure IteratorType where
  /-- The implementation-defined type itself. -/
  type : QualType
  /-- `iter_value_t`. -/
  valueType : QualType
  /-- `iter_reference_t`. -/
  referenceType : QualType
  /-- The strongest iterator concept modeled ([iterator.concepts]). -/
  concept : IterStrength
  /-- The strongest *Cpp17* iterator requirements met ([iterator.cpp17]). -/
  cpp17Category : IterStrength
  /-- Meets the requirements for constexpr iterators
  ([iterator.requirements.general]). -/
  constexprIterator : Bool
  /-- Meets all requirements on container iterators ([container.reqmts]). -/
  containerIteratorReqs : Bool

/-- [optional.iterators]/1–2: the constraints the draft places on the
implementation-defined `iterator` (`isConst = false`) and `const_iterator`
(`isConst = true`) of `optional<T>`: they model `contiguous_iterator`, meet
the *Cpp17RandomAccessIterator* requirements and the requirements for
constexpr iterators, have value type `remove_cv_t<T>` and reference type
`T&` / `const T&`, and all requirements on container iterators apply. -/
def IteratorType.Valid (T : QualType) (isConst : Bool) (I : IteratorType) : Prop :=
  I.concept = .contiguous ∧
  I.cpp17Category = .randomAccess ∧
  I.constexprIterator = true ∧
  sameQual I.valueType (removeCV T) = true ∧
  sameQual I.referenceType (lref (if isConst then addConst T else T)) = true ∧
  I.containerIteratorReqs = true

/-- The implementation's choice of the two iterator types of `optional<T>`
([optional.iterators], "implementation-defined"), with the draft's
constraints as fields. -/
structure IteratorImpl (T : QualType) where
  iterator : IteratorType
  constIterator : IteratorType
  iterator_valid : iterator.Valid T false
  constIterator_valid : constIterator.Valid T true

/-- The classification of the choice of iterator types. -/
def iteratorTypeBehavior : BehaviorClass := .implementationDefined

/-- An iterator value into an optional object: a position in the range of
its contained values, which has `has_value()` (0 or 1) elements
([optional.iterators]/4–5). -/
structure Iter where
  pos : Nat
  deriving Repr, DecidableEq

/-- [optional.iterators]/4: `begin()`. *Returns*: if `has_value()`, an
iterator referring to the contained value; otherwise a past-the-end
iterator value. -/
def begin_ (_ : Optional α) : Iter := ⟨0⟩

/-- [optional.iterators]/5: `end()`. *Returns*: `begin() + has_value()`. -/
def end_ (o : Optional α) : Iter := ⟨(begin_ o).pos + (hasValue o).toNat⟩

/-- The element an iterator refers to, if it is dereferenceable. -/
def Iter.deref (o : Optional α) (i : Iter) : Option α := o.toList[i.pos]?

/-- An iterator is past-the-end if it equals `end()`. -/
def Iter.isPastTheEnd (o : Optional α) (i : Iter) : Bool := i == end_ o

/-- The sequence of values denoted by the range `[begin(), end())`. -/
def rangeValues (o : Optional α) : List α :=
  (List.range ((end_ o).pos - (begin_ o).pos)).filterMap fun k => Iter.deref o ⟨(begin_ o).pos + k⟩

/-- [optional.iterators]/4: if `has_value()` is true, `begin()` refers to the
contained value. -/
theorem begin_deref (a : α) : (begin_ (some a)).deref (some a) = some a := rfl

/-- [optional.iterators]/4: otherwise `begin()` is a past-the-end iterator
value. -/
theorem begin_pastTheEnd (o : Optional α) :
    (begin_ o).isPastTheEnd o = !hasValue o := by
  cases o <;> rfl

/-- [optional.iterators]/5: `end() - begin() == has_value()`. -/
theorem end_sub_begin (o : Optional α) : (end_ o).pos - (begin_ o).pos = (hasValue o).toNat := by
  cases o <;> rfl

/-- [optional.iterators]/5: `end()` is never dereferenceable. -/
theorem end_deref (o : Optional α) : (end_ o).deref o = none := by
  cases o <;> rfl

/-- [optional.iterators]/4–5: an optional object is a range of exactly its
contained value, if any. -/
theorem rangeValues_eq (o : Optional α) : rangeValues o = o.toList := by
  cases o <;> rfl

/-- [optional.iterators]/3: "Any operation that initializes or destroys the
contained value of an optional object invalidates all iterators into that
object" — decided on the trace of operations a member performed on the
contained value of `target`. -/
def invalidatesIterators (target : Obj) (calls : List Call) : Bool :=
  calls.any fun c => c.target == target && (c.op == .construct || c.op == .destroy)

/-- [optional.iterators]/3: `emplace` always invalidates iterators into
`*this`. -/
theorem emplace_invalidates (init : Except ε α) (self : Optional α) :
    invalidatesIterators .self (emplace init self).calls = true := by
  cases init <;> simp [emplace, invalidatesIterators]

/-- [optional.iterators]/3: `reset()` invalidates iterators exactly when
there was a contained value to destroy. -/
theorem reset_invalidates (self : Optional α) :
    invalidatesIterators .self (reset (ε := ε) self).calls = hasValue self := by
  cases self <;> rfl

/-- [optional.iterators]/3: assignment from an optional invalidates
iterators into `*this` exactly when the initialization states differ
(the "initialize" and "destroy" table cells); assigning to an existing
contained value does not. -/
theorem assignFrom_invalidates (init : β → Except ε α × β) (assign : α → β → Option ε × α × β)
    (self : Optional α) (rhs : Optional β) :
    invalidatesIterators .self (assignFrom init assign self rhs).calls =
      (hasValue self != hasValue rhs) := by
  rw [assignFrom_calls]
  cases self <;> cases rhs <;> rfl

/-- [optional.iterators]/4–5: `begin`/`end` are `noexcept` and constexpr. -/
def beginEndDecl : Decl := { noexcept := true, constexpr := true }

#guard rangeValues (some 5) = [5]
#guard rangeValues (none : Optional Nat) = []
#guard (begin_ (none : Optional Nat)) = end_ (none : Optional Nat)
#guard (begin_ (some 1)) ≠ end_ (some 1)
#guard invalidatesIterators .self [⟨.assign, .self⟩] = false
#guard invalidatesIterators .self [⟨.construct, .rhs⟩, ⟨.destroy, .self⟩] = true
#guard invalidatesIterators .rhs [⟨.swap, .self⟩] = false

/-! ## [optional.observe] -/

/-- The result of evaluating a function with a *hardened precondition*
([structure.specifications], [basic.contract]): the specified result when the
precondition holds; otherwise a contract violation in a hardened
implementation and undefined behavior in a non-hardened one. -/
inductive Hardened (α : Type) where
  | value (a : α)
  | contractViolation
  | undefined
  deriving Repr, DecidableEq

/-- The behavior class of a `Hardened` result. -/
def Hardened.behavior : Hardened α → BehaviorClass
  | .undefined => .undefined
  | _ => .defined

/-- [optional.observe]/1, /4, /7 *Hardened preconditions*: `has_value()` is
true. -/
def observePrecondition (o : Optional α) : Prop := hasValue o = true

/-- [optional.observe]/1: the hardened precondition is decidable. -/
instance (o : Optional α) : Decidable (observePrecondition o) := by
  unfold observePrecondition; infer_instance

/-- [optional.observe]/1–8: `operator->` (*Returns*: `addressof(val)`) and
`operator*` (*Returns*: `val`, or `std::move(val)` for rvalue `*this`): the
contained object is designated, under the hardened precondition. The
address / reference is identified with the contained object. -/
def deref (hardened : Bool) (o : Optional α) : Hardened α :=
  match o with
  | some a => .value a
  | none => if hardened then .contractViolation else .undefined

/-- [optional.observe]/2, /5, /8: when the precondition holds the result is
the contained value. -/
theorem deref_value (hardened : Bool) (o : Optional α) (h : observePrecondition o) :
    ∃ a, o = some a ∧ deref hardened o = .value a := by
  cases o with
  | none => simp [observePrecondition] at h
  | some a => exact ⟨a, rfl, rfl⟩

/-- [optional.observe]/1, /4, /7: violating the hardened precondition is a
contract violation in a hardened implementation, undefined behavior
otherwise. -/
theorem deref_violation (hardened : Bool) (o : Optional α) (h : ¬ observePrecondition o) :
    deref hardened o = if hardened then .contractViolation else .undefined := by
  cases o with
  | none => rfl
  | some a => exact absurd rfl h

/-- [optional.observe]/1–3: `operator->`: `const T*` for const `*this`, `T*`
otherwise. -/
def arrowType (T : QualType) (isConst : Bool) : QualType :=
  .unqual (.pointer (if isConst then addConst T else T))

/-- [optional.observe]/4–8: the type of `operator*` for each
ref-qualification: `T&`, `const T&`, `T&&`, `const T&&`. -/
def starType (T : QualType) (q : ObjQual) : QualType := valExprType T q

/-- [optional.observe]/8: `operator*() &&` is equivalent to
`return std::move(val);` — an xvalue; the lvalue overloads return an
lvalue. -/
def starCategory (q : ObjQual) : ValueCategory := valExprCategory q

/-- [optional.observe]/3, /6: `operator->` and `operator*` are constexpr
functions; they are declared `noexcept`. -/
def derefDecl : Decl := { noexcept := true, constexpr := true }

/-- [optional.observe]/9, /11: `explicit operator bool()` and `has_value()`
return true iff `*this` contains a value. -/
def toBool (o : Optional α) : Bool := hasValue o

/-- [optional.observe]/9, /11 *Returns*: "`true` if and only if `*this`
contains a value". -/
theorem toBool_iff (o : Optional α) : toBool o = true ↔ ∃ a, o = some a := by
  cases o <;> simp [toBool]

/-- [optional.observe]/9–10: `constexpr explicit operator bool() const
noexcept`. -/
def operatorBoolDecl : Decl := { explicit := true, noexcept := true, constexpr := true }

/-- [optional.observe]/11–12: `constexpr bool has_value() const noexcept`. -/
def hasValueDecl : Decl := { noexcept := true, constexpr := true }

/-- [optional.bad.access]: an exception object of type `bad_optional_access`
(it carries no state; see `BadOptionalAccessSpec`). -/
inductive BadOptionalAccess where
  | mk
  deriving Repr, DecidableEq

/-- [optional.observe]/13–14: `value()`. *Effects*: equivalent to
`return has_value() ? val : throw bad_optional_access();` (with
`std::move(val)` for rvalue `*this`). -/
def value (o : Optional α) : Except BadOptionalAccess α :=
  if h : hasValue o then .ok (o.get h) else .error .mk

/-- [optional.observe]/13: `value()` returns the contained value when there
is one. -/
theorem value_some (a : α) : value (some a) = .ok a := rfl

/-- [optional.observe]/13: `value()` throws `bad_optional_access` exactly
when `*this` does not contain a value. -/
theorem value_throws_iff (o : Optional α) : value o = .error .mk ↔ hasValue o = false := by
  cases o <;> simp [value]

/-- [optional.observe]/13–14: the return type of `value()` for each
ref-qualification. -/
def valueType (T : QualType) (q : ObjQual) : QualType := valExprType T q

/-- [optional.observe]/13–14: `value()` is not `noexcept`. -/
def valueDecl : Decl := { noexcept := false, constexpr := true }

/-- [optional.observe]/15–18: `value_or(U&& v)`. *Effects*: equivalent to
`return has_value() ? val : static_cast<T>(std::forward<U>(v));` (`const&`)
or with `std::move(val)` (`&&`). `fromVal` copy- or move-constructs the result
from the contained value; `conv` is the conversion of `v`; exactly one of the
two is evaluated. -/
def valueOr (fromVal : α → Except ε α) (conv : β → Except ε α) (o : Optional α) (v : β) :
    Except ε α :=
  match o with
  | some a => fromVal a
  | none => conv v

/-- [optional.observe]/16, /18: with non-throwing copy and conversion,
`value_or` is `Option.getD`. -/
theorem valueOr_pure (f : β → α) (o : Optional α) (v : β) :
    valueOr (ε := ε) .ok (fun b => .ok (f b)) o v = .ok (o.getD (f v)) := by
  cases o <;> rfl

/-- [optional.observe]/16, /18: the conversion of `v` is not evaluated when
`*this` contains a value. -/
theorem valueOr_some (fromVal : α → Except ε α) (conv conv' : β → Except ε α) (a : α) (v : β) :
    valueOr fromVal conv (some a) v = valueOr fromVal conv' (some a) v := rfl

/-- [optional.observe]/15, /17: `template<class U = remove_cv_t<T>> constexpr
T value_or(U&& v) const&` / `&&`. *Mandates*:
`is_copy_constructible_v<T> && is_convertible_v<U&&, T>` (`const&`);
`is_move_constructible_v<T> && is_convertible_v<U&&, T>` (`&&`). -/
def valueOrDecl (E : Env) (T U : QualType) (rvalueThis : Bool) : Decl :=
  { mandates :=
      (if rvalueThis then E.isMoveConstructible T else E.isCopyConstructible T) &&
      E.isConvertible (rref U) T }

/-- [optional.observe]/15: the default template argument of `value_or`:
`U = remove_cv_t<T>`. -/
def valueOrDefaultArg (T : QualType) : QualType := removeCV T

#guard deref true (some 3) = .value 3
#guard deref true (none : Optional Nat) = .contractViolation
#guard (deref false (none : Optional Nat)).behavior = .undefined
#guard value (some 3) = .ok 3
#guard value (none : Optional Nat) = .error .mk
#guard valueOr (ε := String) .ok .ok (some 3) 7 = .ok 3
#guard valueOr (ε := String) .ok .ok none 7 = .ok 7
#guard valueOr (ε := String) .ok (fun _ => .error "conv") (some 3) 7 = .ok 3

/-! ## [optional.monadic] -/

/-- [optional.monadic]/1, /4: `U` for `and_then`:
`invoke_result_t<F, decltype((val))>` for lvalue `*this`,
`invoke_result_t<F, decltype(std::move(val))>` for rvalue `*this`
(`none` if the invocation is ill-formed). -/
def andThenU (E : Env) (T F : QualType) (q : ObjQual) : Option QualType :=
  E.invokeResult F [valExprType T q]

/-- [optional.monadic]/2, /5 *Mandates*: `remove_cvref_t<U>` is a
specialization of `optional`. -/
def andThenDecl (E : Env) (T F : QualType) (q : ObjQual) : Decl :=
  { mandates :=
      match andThenU E T F q with
      | some U => E.isOptionalSpec (removeCVRef U)
      | none => false }

/-- [optional.monadic]/3, /6: the type of the disengaged result,
`remove_cvref_t<U>`. -/
def andThenEmptyType (E : Env) (T F : QualType) (q : ObjQual) : Option QualType :=
  (andThenU E T F q).map removeCVRef

/-- [optional.monadic]/3, /6 *Effects*: `and_then(f)` is equivalent to
`if (*this) return invoke(std::forward<F>(f), val); else return
remove_cvref_t<U>();` (with `std::move(val)` for rvalue `*this`). -/
def andThen (f : α → Except ε (Optional β)) (o : Optional α) : Except ε (Optional β) :=
  match o with
  | some a => f a
  | none => .ok none

/-- [optional.monadic]/3: `and_then` with a non-throwing `f` is monadic
bind. -/
theorem andThen_pure (f : α → Optional β) (o : Optional α) :
    andThen (ε := ε) (fun a => .ok (f a)) o = .ok (o.bind f) := by
  cases o <;> rfl

/-- [optional.monadic]/3: `f` is not invoked on a disengaged optional. -/
theorem andThen_none (f : α → Except ε (Optional β)) : andThen f none = .ok none := rfl

/-- [optional.monadic]/3: left identity — `optional(a).and_then(f)` is
`f(a)`. -/
theorem andThen_some (f : α → Except ε (Optional β)) (a : α) : andThen f (some a) = f a := rfl

/-- [optional.monadic]/7, /10: `U` for `transform`:
`remove_cv_t<invoke_result_t<F, decltype((val))>>` (resp.
`decltype(std::move(val))`). -/
def transformU (E : Env) (T F : QualType) (q : ObjQual) : Option QualType :=
  (E.invokeResult F [valExprType T q]).map removeCV

/-- [optional.monadic]/8, /11 *Mandates*: `U` is a valid contained type for
`optional`, and the declaration `U u(invoke(std::forward<F>(f), val));` is
well-formed for some invented variable `u`. -/
def transformDecl (E : Env) (T F : QualType) (q : ObjQual) : Decl :=
  { mandates :=
      match E.invokeResult F [valExprType T q] with
      | some R => E.validContainedType (removeCV R) && E.declInitWellFormed (removeCV R) R
      | none => false }

/-- [optional.monadic]/9, /12: the return type of `transform`,
`optional<U>`. -/
def transformResultType (E : Env) (T F : QualType) (q : ObjQual) : Option QualType :=
  (transformU E T F q).map E.optionalOf

/-- [optional.monadic]/9, /12 *Returns*: if `*this` contains a value, an
`optional<U>` whose contained value is direct-non-list-initialized with
`invoke(std::forward<F>(f), val)`; otherwise `optional<U>()`. `f` yields the
initialized `U` or the exception thrown by the invocation/initialization. -/
def transform (f : α → Except ε β) (o : Optional α) : Except ε (Optional β) :=
  match o with
  | some a => (f a).map some
  | none => .ok none

/-- [optional.monadic]/9: `transform` with a non-throwing `f` is the functor
map. -/
theorem transform_pure (f : α → β) (o : Optional α) :
    transform (ε := ε) (fun a => .ok (f a)) o = .ok (o.map f) := by
  cases o <;> rfl

/-- [optional.monadic]/9, /12: on normal return, the result contains a value
iff `*this` does. -/
theorem transform_hasValue (f : α → Except ε β) (o : Optional α) (r : Optional β)
    (h : transform f o = .ok r) : hasValue r = hasValue o := by
  cases o with
  | none => simp [transform] at h; subst h; rfl
  | some a =>
    simp only [transform] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok b => rw [hf] at h; cases h; rfl

/-- [optional.monadic]/9: `transform` is `and_then` followed by wrapping. -/
theorem transform_eq_andThen (f : α → Except ε β) (o : Optional α) :
    transform f o = andThen (fun a => (f a).map some) o := by
  cases o <;> rfl

/-- [optional.monadic]/13–14, /16–17: `or_else`. *Constraints*: `F` models
`invocable` and `T` models `copy_constructible` (`const&`) or
`move_constructible` (`&&`). *Mandates*:
`is_same_v<remove_cvref_t<invoke_result_t<F>>, optional>`. -/
def orElseDecl (E : Env) (T F : QualType) (rvalueThis : Bool) : Decl :=
  { participates :=
      E.modelsInvocable F [] &&
      (if rvalueThis then E.modelsMoveConstructible T else E.modelsCopyConstructible T)
    mandates :=
      match E.invokeResult F [] with
      | some R => sameQual (removeCVRef R) (E.optionalOf T)
      | none => false }

/-- [optional.monadic]/15, /18 *Effects*: `or_else(f)` is equivalent to
`if (*this) return *this; else return std::forward<F>(f)();` (returning
`std::move(*this)` for rvalue `*this`). `self` is the copy/move construction
of the result from `*this`. -/
def orElse (self : Optional α → Except ε (Optional α)) (f : Unit → Except ε (Optional α))
    (o : Optional α) : Except ε (Optional α) :=
  if hasValue o then self o else f ()

/-- [optional.monadic]/15: with non-throwing operations, `or_else` is
`Option.orElse`. -/
theorem orElse_pure (f : Unit → Optional α) (o : Optional α) :
    orElse (ε := ε) .ok (fun u => .ok (f u)) o = .ok (o.orElse f) := by
  cases o <;> rfl

/-- [optional.monadic]/15, /18: `f` is not invoked when `*this` contains a
value. -/
theorem orElse_some (self : Optional α → Except ε (Optional α))
    (f g : Unit → Except ε (Optional α)) (a : α) :
    orElse self f (some a) = orElse self g (some a) := rfl

#guard andThen (ε := String) (fun n => .ok (if n > 2 then some (n * 2) else none)) (some 3)
  = .ok (some 6)
#guard andThen (ε := String) (fun n => .ok (if n > 2 then some (n * 2) else none)) (some 1)
  = .ok none
#guard andThen (ε := String) (fun (_ : Nat) => (.error "f" : Except String (Optional Nat))) none
  = .ok none
#guard transform (ε := String) (fun n => .ok (n + 1)) (some 3) = .ok (some 4)
#guard transform (ε := String) (fun (n : Nat) => .ok (n + 1)) none = .ok none
#guard orElse (ε := String) .ok (fun _ => .ok (some 9)) (none : Optional Nat) = .ok (some 9)
#guard orElse (ε := String) .ok (fun _ => .ok (some 9)) (some 1) = .ok (some 1)

end CppStd.Utilities.Part03
