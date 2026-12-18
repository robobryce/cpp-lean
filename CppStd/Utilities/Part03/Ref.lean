import CppStd.Utilities.Part03.Observe

/-!
# [optional.optional.ref] Partial specialization of `optional` for reference types

`optional<T&>` holds the exposition-only pointer `T* val = nullptr`. A
pointer value is modeled as `Option Addr`, where `Addr` is the type of
identities of objects or functions of type `T` and `none` is the null
pointer value.
-/

namespace CppStd.Utilities.Part03

variable {ε Addr β γ : Type}

/-! ## [optional.optional.ref.general] -/

/-- [optional.optional.ref.general] (class synopsis): the abstract state of
an `optional<T&>` object is the exposition-only member `T* val = nullptr`. -/
structure OptionalRef (Addr : Type) where
  /-- `T* val`; `none` is `nullptr`. -/
  val : Option Addr := none
  deriving Repr, DecidableEq

namespace OptionalRef

/-- [optional.optional.ref.general]/1: an object of type `optional<T&>`
*contains a value* iff `val != nullptr` is true. -/
def hasValue (o : OptionalRef Addr) : Bool := o.val.isSome

/-- [optional.optional.ref.general]/1: when it contains a value, the
*contained value* is a reference to `*val` — identified by the object
`val` points to. -/
def contained (o : OptionalRef Addr) : Option Addr := o.val

/-- [optional.optional.ref.general]/1. -/
theorem hasValue_iff (o : OptionalRef Addr) : o.hasValue = true ↔ ∃ a, o.contained = some a := by
  cases o with
  | mk v => cases v <;> simp [hasValue, contained]

/-- [optional.optional.ref.general]/3: two values `x`, `y` of type
`optional<T&>` are template-argument-equivalent iff both `has_value()` are
false, or both are true and `*x` and `*y` refer to the same object or
function. -/
def templateArgumentEquivalent (x y : OptionalRef Addr) : Prop :=
  (x.hasValue = false ∧ y.hasValue = false) ∨
  (x.hasValue = true ∧ y.hasValue = true ∧ x.val = y.val)

/-- [optional.optional.ref.general]/3: template-argument-equivalence of
`optional<T&>` values is equality of the stored pointers. -/
theorem templateArgumentEquivalent_iff (x y : OptionalRef Addr) :
    templateArgumentEquivalent x y ↔ x = y := by
  cases x with
  | mk a =>
    cases y with
    | mk b => cases a <;> cases b <;> simp [templateArgumentEquivalent, hasValue]

/-- [optional.optional.ref.general]/3: it is an equivalence relation. -/
theorem templateArgumentEquivalent_equivalence :
    Equivalence (templateArgumentEquivalent (Addr := Addr)) := by
  constructor
  · intro x; exact (templateArgumentEquivalent_iff x x).2 rfl
  · intro x y h; exact (templateArgumentEquivalent_iff y x).2
      ((templateArgumentEquivalent_iff x y).1 h).symm
  · intro x y z h h'; exact (templateArgumentEquivalent_iff x z).2
      (((templateArgumentEquivalent_iff x y).1 h).trans ((templateArgumentEquivalent_iff y z).1 h'))

end OptionalRef

/-- [optional.optional.ref.general]/2–3: each type `optional<T&>` is a
trivially copyable class and is designated a structural type —
unconditionally, in contrast to the primary template
(`Env.optionalIsTriviallyCopyable`, `Env.optionalIsStructural`). -/
structure RefClassProperties where
  triviallyCopyable : Bool
  structural : Bool
  deriving Repr, DecidableEq

/-- [optional.optional.ref.general]/2–3. -/
def refClassProperties : RefClassProperties := { triviallyCopyable := true, structural := true }

/-- [optional.optional.ref.general]/3 agrees with the classification of
`optional<T&>` by `Env.optionalIsStructural`. -/
theorem refClassProperties_structural (E : Env) (T : QualType)
    (h : isLvalueRef (lref T) = true) :
    E.optionalIsStructural (lref T) = refClassProperties.structural := by
  simp [Env.optionalIsStructural, h, refClassProperties]

/-- [optional.optional.ref.general] (synopsis): `using value_type = T;`. -/
def refValueType (T : QualType) : QualType := T

/-! ## [optional.ref.expos] -/

/-- [optional.ref.expos]/1: *convert-ref-init-val*`(U&& u)`. *Effects*:
creates a variable `r` as if by `T& r(std::forward<U>(u));` and then
initializes `val` with `addressof(r)`. `bind u` is the reference binding:
the object `r` refers to, or the exception thrown by a conversion function
used in the binding. -/
def convertRefInitVal (bind : β → Except ε Addr) (u : β) : Except ε (OptionalRef Addr) :=
  (bind u).map fun r => ⟨some r⟩

/-- [optional.ref.expos]/1: afterwards `val` is `addressof(r)`; in
particular the object contains a value. -/
theorem convertRefInitVal_ok (bind : β → Except ε Addr) (u : β) (o : OptionalRef Addr)
    (h : convertRefInitVal bind u = .ok o) : ∃ r, bind u = .ok r ∧ o.val = some r := by
  unfold convertRefInitVal at h
  cases hb : bind u with
  | error e => rw [hb] at h; cases h
  | ok r => rw [hb] at h; cases h; exact ⟨r, rfl, rfl⟩

/-! ## [optional.ref.ctor] -/

/-- [optional.optional.ref.general] (synopsis): `constexpr optional()
noexcept = default;` and `optional(nullopt_t) noexcept : optional() {}`:
`val` takes its default member initializer `nullptr`. -/
def refDefaultCtor : OptionalRef Addr := {}

/-- The default-constructed `optional<T&>` does not contain a value. -/
theorem refDefaultCtor_hasValue : (refDefaultCtor : OptionalRef Addr).hasValue = false := rfl

/-- [optional.optional.ref.general] (synopsis): `optional(const optional&
rhs) noexcept = default;` copies the pointer. -/
def refCopyCtor (rhs : OptionalRef Addr) : OptionalRef Addr := ⟨rhs.val⟩

/-- The defaulted copy rebinds to the same object ("shallow"). -/
theorem refCopyCtor_eq (rhs : OptionalRef Addr) : refCopyCtor rhs = rhs := rfl

/-- [optional.ref.ctor]/2, /5: `optional(in_place_t, Arg&& arg)` and
`optional(U&& u)`. *Effects*: equivalent to
*convert-ref-init-val*`(std::forward<U>(u))`. -/
def refCtorValue (bind : β → Except ε Addr) (u : β) : Except ε (OptionalRef Addr) :=
  convertRefInitVal bind u

/-- [optional.ref.ctor]/3, /6 *Postconditions*: `*this` contains a value. -/
theorem refCtorValue_ensures (bind : β → Except ε Addr) (u : β) (o : OptionalRef Addr)
    (h : refCtorValue bind u = .ok o) : o.hasValue = true := by
  obtain ⟨r, _, hr⟩ := convertRefInitVal_ok bind u o h
  simp [OptionalRef.hasValue, hr]

/-- [optional.ref.ctor]/9, /12, /15, /18: the four converting constructors
from `optional<U>`. *Effects*: equivalent to
`if (rhs.has_value()) convert-ref-init-val(rhs.operator*());` (with
`std::move(rhs).operator*()` for the rvalue overloads); otherwise `val`
keeps its default member initializer. `γ` is what `rhs.operator*()`
denotes. -/
def refCtorFromOptional (bind : γ → Except ε Addr) (rhs : Optional γ) :
    Except ε (OptionalRef Addr) :=
  match rhs with
  | some u => convertRefInitVal bind u
  | none => .ok {}

/-- [optional.ref.ctor]/9, /12, /15, /18: on normal return the new object
contains a value iff `rhs` does. -/
theorem refCtorFromOptional_hasValue (bind : γ → Except ε Addr) (rhs : Optional γ)
    (o : OptionalRef Addr) (h : refCtorFromOptional bind rhs = .ok o) :
    o.hasValue = Utilities.Part03.hasValue rhs := by
  cases rhs with
  | none => simp [refCtorFromOptional] at h; subst h; rfl
  | some u =>
    obtain ⟨r, _, hr⟩ := convertRefInitVal_ok bind u o h
    simp [OptionalRef.hasValue, hr]

/-- [optional.ref.ctor]/1: `template<class Arg> constexpr explicit
optional(in_place_t, Arg&& arg)`. *Constraints*:
`is_constructible_v<T&, Arg>` and
`!reference_constructs_from_temporary_v<T&, Arg>`. -/
def refInPlaceCtorDecl (E : Env) (T Arg : QualType) : Decl :=
  { participates :=
      E.isConstructible (lref T) [Arg] && !E.refConstructsFromTemporary (lref T) Arg
    explicit := true }

/-- [optional.ref.ctor]/4, /7: `template<class U> constexpr
explicit(!is_convertible_v<U, T&>) optional(U&& u)
noexcept(is_nothrow_constructible_v<T&, U>)`. *Constraints*:
`remove_cvref_t<U>` is neither `optional` nor `in_place_t`, and
`is_constructible_v<T&, U>`. *Remarks*: defined as deleted if
`reference_constructs_from_temporary_v<T&, U>`. -/
def refValueCtorDecl (E : Env) (T U : QualType) : Decl :=
  { participates :=
      !sameQual (removeCVRef U) (E.optionalOf (lref T)) &&
      !E.isInPlaceT (removeCVRef U) &&
      E.isConstructible (lref T) [U]
    deleted := E.refConstructsFromTemporary (lref T) U
    explicit := !E.isConvertible U (lref T)
    noexcept := E.isNothrowConstructible (lref T) [U] }

/-- The four converting constructors of `optional<T&>` from `optional<U>`
([optional.ref.ctor]/8–19). -/
inductive RefConvCtor where
  /-- `optional(optional<U>& rhs)`. -/
  | lvalue
  /-- `optional(const optional<U>& rhs)`. -/
  | constLvalue
  /-- `optional(optional<U>&& rhs)`. -/
  | rvalue
  /-- `optional(const optional<U>&& rhs)`. -/
  | constRvalue
  deriving Repr, DecidableEq

/-- [optional.ref.ctor]/8–19: the type `V` of the source expression used in
each converting constructor's specification: `U&`, `const U&`, `U`,
`const U`. -/
def RefConvCtor.sourceType (U : QualType) : RefConvCtor → QualType
  | .lvalue => lref U
  | .constLvalue => lref (addConst U)
  | .rvalue => U
  | .constRvalue => addConst U

/-- [optional.ref.ctor]/9, /12, /15, /18: the argument of
*convert-ref-init-val* is `rhs.operator*()` for the lvalue overloads and
`std::move(rhs).operator*()` for the rvalue overloads. -/
def RefConvCtor.sourceExpr : RefConvCtor → SourceExpr
  | .lvalue | .constLvalue => .rhsStar
  | .rvalue | .constRvalue => .movedRhsStar

/-- [optional.ref.ctor]/8, /10, /11, /13, /14, /16, /17, /19: with `V` the
source type, `template<class U> constexpr explicit(!is_convertible_v<V, T&>)
optional(cv optional<U> ref rhs) noexcept(is_nothrow_constructible_v<T&, V>)`.
*Constraints*: `is_same_v<remove_cv_t<T>, optional<U>>` is false,
`is_same_v<T&, U>` is false, `is_constructible_v<T&, V>` is true.
*Remarks*: defined as deleted if
`reference_constructs_from_temporary_v<T&, V>`. -/
def refConvCtorDecl (E : Env) (T U : QualType) (k : RefConvCtor) : Decl :=
  let V := k.sourceType U
  { participates :=
      !sameQual (removeCV T) (E.optionalOf U) &&
      !sameQual (lref T) U &&
      E.isConstructible (lref T) [V]
    deleted := E.refConstructsFromTemporary (lref T) V
    explicit := !E.isConvertible V (lref T)
    noexcept := E.isNothrowConstructible (lref T) [V] }

/-- [optional.ref.ctor]/7, /10, /13, /16, /19: selecting a constructor that
would bind the reference to a temporary makes the program ill-formed
(the constructor is deleted), provided it participates. -/
theorem refConvCtorDecl_dangling (E : Env) (T U : QualType) (k : RefConvCtor)
    (hp : (refConvCtorDecl E T U k).participates = true)
    (h : E.refConstructsFromTemporary (lref T) (k.sourceType U) = true) :
    (refConvCtorDecl E T U k).use = some .illFormed := by
  unfold Decl.use
  rw [hp]
  simp [refConvCtorDecl, h]

/-- [optional.ref.ctor]/1 vs /7: the `in_place_t` constructor is constrained
out, rather than deleted, for a dangling binding. -/
theorem refInPlaceCtorDecl_dangling (E : Env) (T Arg : QualType)
    (h : E.refConstructsFromTemporary (lref T) Arg = true) :
    (refInPlaceCtorDecl E T Arg).use = none := by
  rw [Decl.use_none_iff]
  simp [refInPlaceCtorDecl, h]

/-- [optional.optional.ref.general] (synopsis): `constexpr optional()
noexcept = default;`, `optional(nullopt_t) noexcept`, `optional(const
optional&) noexcept = default;`, `constexpr ~optional() = default;`. -/
def refTrivialMemberDecl : Decl := { noexcept := true, trivial := true }

/-! ## [optional.ref.assign], [optional.ref.swap], [optional.ref.mod] -/

/-- [optional.ref.assign]/1–3: `operator=(nullopt_t) noexcept`, and
[optional.ref.mod]/1–2: `reset() noexcept`. *Effects*: assigns `nullptr` to
`val`. (*Returns* `*this` for the operator.) -/
def OptionalRef.reset (_ : OptionalRef Addr) : OptionalRef Addr := ⟨none⟩

/-- [optional.ref.assign]/2, [optional.ref.mod]/2 *Postconditions*: `*this`
does not contain a value. -/
theorem OptionalRef.reset_ensures (o : OptionalRef Addr) : o.reset.hasValue = false := rfl

/-- [optional.optional.ref.general] (synopsis): `operator=(const optional&
rhs) noexcept = default;` — assignment rebinds: it copies the pointer and
does not assign through the reference. -/
def OptionalRef.copyAssign (_ rhs : OptionalRef Addr) : OptionalRef Addr := ⟨rhs.val⟩

/-- Copy assignment makes `*this` refer to what `rhs` refers to. -/
theorem OptionalRef.copyAssign_eq (o rhs : OptionalRef Addr) : o.copyAssign rhs = rhs := rfl

/-- [optional.ref.assign]/5–6: `emplace(U&& u)`. *Effects*: equivalent to
*convert-ref-init-val*`(std::forward<U>(u))`. *Returns*: `*val`. The result
is the new state together with the returned reference; if the binding
throws, `val` has not been assigned. -/
def OptionalRef.emplace (bind : β → Except ε Addr) (o : OptionalRef Addr) (u : β) :
    OptionalRef Addr × Except ε Addr :=
  match bind u with
  | .ok r => (⟨some r⟩, .ok r)
  | .error e => (o, .error e)

/-- [optional.ref.assign]/6 *Returns*: `*val` — the returned reference is the
new contained value. -/
theorem OptionalRef.emplace_returns (bind : β → Except ε Addr) (o : OptionalRef Addr) (u : β)
    (r : Addr) (h : (o.emplace bind u).2 = .ok r) : (o.emplace bind u).1.contained = some r := by
  unfold OptionalRef.emplace at h ⊢
  cases hb : bind u with
  | error e => rw [hb] at h; cases h
  | ok r' => rw [hb] at h; cases h; rfl

/-- [optional.ref.assign]/5: on success `emplace` has the effect of
*convert-ref-init-val*. -/
theorem OptionalRef.emplace_eq_convert (bind : β → Except ε Addr) (o o' : OptionalRef Addr) (u : β)
    (h : convertRefInitVal bind u = .ok o') : (o.emplace bind u).1 = o' := by
  obtain ⟨r, hb, hr⟩ := convertRefInitVal_ok bind u o' h
  cases o' with
  | mk v => simp at hr; subst hr; simp [OptionalRef.emplace, hb]

/-- [optional.ref.assign]/4: `template<class U> constexpr T& emplace(U&& u)
noexcept(is_nothrow_constructible_v<T&, U>)`. *Constraints*:
`is_constructible_v<T&, U>` and
`!reference_constructs_from_temporary_v<T&, U>`. -/
def refEmplaceDecl (E : Env) (T U : QualType) : Decl :=
  { participates := E.isConstructible (lref T) [U] && !E.refConstructsFromTemporary (lref T) U
    noexcept := E.isNothrowConstructible (lref T) [U] }

/-- [optional.ref.swap]/1: `swap(optional& rhs) noexcept`. *Effects*:
equivalent to `std::swap(val, rhs.val)`. The result is `(*this, rhs)`. -/
def OptionalRef.swap (o rhs : OptionalRef Addr) : OptionalRef Addr × OptionalRef Addr :=
  (⟨rhs.val⟩, ⟨o.val⟩)

/-- [optional.ref.swap]/1: swapping exchanges the two objects. -/
theorem OptionalRef.swap_eq (o rhs : OptionalRef Addr) : o.swap rhs = (rhs, o) := rfl

/-- [optional.ref.swap]/1: swapping twice restores both objects. -/
theorem OptionalRef.swap_swap (o rhs : OptionalRef Addr) :
    (o.swap rhs).1.swap (o.swap rhs).2 = (o, rhs) := rfl

/-- [optional.ref.assign]/1, [optional.ref.swap]/1, [optional.ref.mod]/1:
`operator=(nullopt_t)`, `swap` and `reset` are `noexcept`. -/
def refNoexceptMemberDecl : Decl := { noexcept := true }

/-! ## [optional.ref.iterators] -/

/-- [optional.ref.iterators] (itemdecl), /3, /5: `iterator`, `begin()` and
`end()` are present only if `T` is an object type other than an array of
unknown bound. -/
def refIteratorPresent (T : QualType) : Bool := isObjectNotUnboundedArray T

/-- [optional.ref.iterators]/1–2: the implementation-defined
`optional<T&>::iterator`: models `contiguous_iterator`, meets
*Cpp17RandomAccessIterator* and the constexpr iterator requirements, value
type `remove_cv_t<T>`, reference type `T&`; all container iterator
requirements apply. -/
structure RefIteratorImpl (T : QualType) where
  iterator : IteratorType
  iterator_valid : iterator.Valid T false

/-- [optional.ref.iterators]/3, /5: `constexpr auto begin() const noexcept`,
`end()`. *Constraints*: `T` is an object type other than an array of
unknown bound. -/
def refBeginEndDecl (T : QualType) : Decl :=
  { participates := refIteratorPresent T, noexcept := true }

/-- [optional.ref.iterators]/4: `begin()`. *Returns*: an iterator referring
to `*val` if `has_value()`, a past-the-end iterator value otherwise. -/
def OptionalRef.begin_ (_ : OptionalRef Addr) : Iter := ⟨0⟩

/-- [optional.ref.iterators]/6: `end()`. *Returns*:
`begin() + has_value()`. -/
def OptionalRef.end_ (o : OptionalRef Addr) : Iter := ⟨o.begin_.pos + o.hasValue.toNat⟩

/-- The object an iterator into an `optional<T&>` refers to. -/
def OptionalRef.iterDeref (o : OptionalRef Addr) (i : Iter) : Option Addr := o.val.toList[i.pos]?

/-- [optional.ref.iterators]/4: `begin()` refers to `*val` when
`has_value()`. -/
theorem OptionalRef.begin_deref (a : Addr) :
    (OptionalRef.mk (some a)).iterDeref (OptionalRef.mk (some a)).begin_ = some a := rfl

/-- [optional.ref.iterators]/4: `begin()` is past-the-end iff there is no
value. -/
theorem OptionalRef.begin_eq_end_iff (o : OptionalRef Addr) :
    o.begin_ = o.end_ ↔ o.hasValue = false := by
  cases o with
  | mk v => cases v <;> simp [OptionalRef.begin_, OptionalRef.end_, OptionalRef.hasValue]

/-- [optional.ref.iterators]/6: `end()` is not dereferenceable. -/
theorem OptionalRef.end_deref (o : OptionalRef Addr) : o.iterDeref o.end_ = none := by
  cases o with
  | mk v => cases v <;> rfl

/-- [optional.ref.iterators]/3: no iterator support for function types and
arrays of unknown bound. -/
theorem refIterator_absent_unbounded (el : QualType) :
    refIteratorPresent (.unqual (.array el none)) = false := by
  simp [refIteratorPresent, isObjectNotUnboundedArray, QualType.unqual, QualType.ty]

/-! ## [optional.ref.observe] -/

/-- [optional.ref.observe]/1–4: `operator->` (*Returns*: `val`) and
`operator*` (*Returns*: `*val`). *Hardened preconditions*: `has_value()`
is true. -/
def OptionalRef.deref (hardened : Bool) (o : OptionalRef Addr) : Hardened Addr :=
  match o.val with
  | some a => .value a
  | none => if hardened then .contractViolation else .undefined

/-- [optional.ref.observe]/2, /4: under the precondition the result is the
referenced object. -/
theorem OptionalRef.deref_value (hardened : Bool) (o : OptionalRef Addr) (h : o.hasValue = true) :
    ∃ a, o.val = some a ∧ o.deref hardened = .value a := by
  cases o with
  | mk v =>
    cases v with
    | none => simp [OptionalRef.hasValue] at h
    | some a => exact ⟨a, rfl, rfl⟩

/-- [optional.ref.observe]/1, /3: otherwise a contract violation (hardened
implementation) or undefined behavior. -/
theorem OptionalRef.deref_violation (hardened : Bool) (o : OptionalRef Addr)
    (h : o.hasValue = false) :
    o.deref hardened = if hardened then .contractViolation else .undefined := by
  cases o with
  | mk v =>
    cases v with
    | none => rfl
    | some a => simp [OptionalRef.hasValue] at h

/-- [optional.ref.observe]/1–4: `T* operator->() const noexcept` and
`T& operator*() const noexcept`: constness is shallow — the result types do
not depend on the cv-qualification of `*this`. -/
def refArrowType (T : QualType) : QualType := .unqual (.pointer T)

/-- [optional.ref.observe]/3–4: the type of `operator*`. -/
def refStarType (T : QualType) : QualType := lref T

/-- [optional.ref.observe]/5–6: `explicit operator bool()` and
`has_value()`. *Returns*: `val != nullptr`. -/
def OptionalRef.toBool (o : OptionalRef Addr) : Bool := !o.val.isNone

/-- [optional.ref.observe]/5–6 agree with "contains a value"
([optional.optional.ref.general]/1). -/
theorem OptionalRef.toBool_eq (o : OptionalRef Addr) : o.toBool = o.hasValue := by
  cases o with
  | mk v => cases v <;> rfl

/-- [optional.ref.observe]/7: `T& value() const`. *Effects*: equivalent to
`return has_value() ? *val : throw bad_optional_access();`. -/
def OptionalRef.value (o : OptionalRef Addr) : Except BadOptionalAccess Addr :=
  match o.val with
  | some a => .ok a
  | none => .error .mk

/-- [optional.ref.observe]/7: `value()` throws iff there is no value. -/
theorem OptionalRef.value_throws_iff (o : OptionalRef Addr) :
    o.value = .error .mk ↔ o.hasValue = false := by
  cases o with
  | mk v => cases v <;> simp [OptionalRef.value, OptionalRef.hasValue]

/-- [optional.ref.observe]/9: `X` is `remove_cv_t<T>`. -/
def refValueOrX (T : QualType) : QualType := removeCV T

/-- [optional.ref.observe]/8, /10: `template<class U = remove_cv_t<T>>
constexpr remove_cv_t<T> value_or(U&& u) const`. *Constraints*: `T` is a
non-array object type. *Mandates*:
`is_constructible_v<X, T&> && is_convertible_v<U, X>`. -/
def refValueOrDecl (E : Env) (T U : QualType) : Decl :=
  { participates := isNonArrayObject T
    mandates :=
      E.isConstructible (refValueOrX T) [lref T] && E.isConvertible U (refValueOrX T) }

/-- [optional.ref.observe]/12 *Remarks*: the return type of `value_or` is
`remove_cv_t<T>`, but unspecified if `T` is an array type or a non-object
type (so that the declaration is not ill-formed); `unspecifiedType` is the
implementation's choice in that case. -/
def refValueOrReturnType (unspecifiedType : QualType) (T : QualType) : QualType :=
  if isNonArrayObject T then removeCV T else unspecifiedType

/-- [optional.ref.observe]/12: the behavior class of the return type. -/
def refValueOrReturnTypeBehavior (T : QualType) : BehaviorClass :=
  if isNonArrayObject T then .defined else .unspecified

/-- [optional.ref.observe]/12: the unspecified case coincides with the
function being constrained out (/8). -/
theorem refValueOr_unspecified_iff (E : Env) (T U : QualType) :
    refValueOrReturnTypeBehavior T = .unspecified ↔ (refValueOrDecl E T U).use = none := by
  rw [Decl.use_none_iff]
  unfold refValueOrReturnTypeBehavior refValueOrDecl
  cases isNonArrayObject T <;> simp

/-- [optional.ref.observe]/11 *Effects*: equivalent to
`return has_value() ? *val : static_cast<X>(std::forward<U>(u));` — the
result is a prvalue `X` copied from the referenced object (`load`) or
converted from `u` (`conv`). -/
def OptionalRef.valueOr {χ : Type} (load : Addr → Except ε χ) (conv : β → Except ε χ)
    (o : OptionalRef Addr) (u : β) : Except ε χ :=
  match o.val with
  | some a => load a
  | none => conv u

/-- [optional.ref.observe]/11: `u` is not converted when a value is
present. -/
theorem OptionalRef.valueOr_some {χ : Type} (load : Addr → Except ε χ)
    (conv conv' : β → Except ε χ) (a : Addr) (u : β) :
    (OptionalRef.mk (some a)).valueOr load conv u = (OptionalRef.mk (some a)).valueOr load conv' u :=
  rfl

/-- [optional.ref.observe]/1–7: observers other than `value()` and
`value_or` are `noexcept`. -/
def refObserverDecl : Decl := { noexcept := true }

/-! ## [optional.ref.monadic] -/

/-- [optional.ref.monadic]/1: `U` is `invoke_result_t<F, T&>`. -/
def refAndThenU (E : Env) (T F : QualType) : Option QualType := E.invokeResult F [lref T]

/-- [optional.ref.monadic]/2 *Mandates*: `remove_cvref_t<U>` is a
specialization of `optional`. -/
def refAndThenDecl (E : Env) (T F : QualType) : Decl :=
  { mandates :=
      match refAndThenU E T F with
      | some U => E.isOptionalSpec (removeCVRef U)
      | none => false }

/-- [optional.ref.monadic]/3 *Effects*: equivalent to `if (has_value())
return invoke(std::forward<F>(f), *val); else return remove_cvref_t<U>();`. -/
def OptionalRef.andThen (f : Addr → Except ε (Optional β)) (o : OptionalRef Addr) :
    Except ε (Optional β) :=
  Utilities.Part03.andThen f o.val

/-- [optional.ref.monadic]/3: `f` is invoked with the referenced object. -/
theorem OptionalRef.andThen_some (f : Addr → Except ε (Optional β)) (a : Addr) :
    (OptionalRef.mk (some a)).andThen f = f a := rfl

/-- [optional.ref.monadic]/4: `U` is `remove_cv_t<invoke_result_t<F, T&>>`. -/
def refTransformU (E : Env) (T F : QualType) : Option QualType :=
  (E.invokeResult F [lref T]).map removeCV

/-- [optional.ref.monadic]/5 *Mandates*: `U` is a valid contained type for
`optional`, and `U u(invoke(std::forward<F>(f), *val));` is well-formed. -/
def refTransformDecl (E : Env) (T F : QualType) : Decl :=
  { mandates :=
      match E.invokeResult F [lref T] with
      | some R => E.validContainedType (removeCV R) && E.declInitWellFormed (removeCV R) R
      | none => false }

/-- [optional.ref.monadic]/4 (itemdecl): the declared return type
`optional<remove_cv_t<invoke_result_t<F, T&>>>`. -/
def refTransformResultType (E : Env) (T F : QualType) : Option QualType :=
  (refTransformU E T F).map E.optionalOf

/-- [optional.ref.monadic]/6 *Returns*: if `*this` contains a value, an
`optional<U>` whose contained value is direct-non-list-initialized with
`invoke(std::forward<F>(f), *val)`; otherwise `optional<U>()`. -/
def OptionalRef.transform (f : Addr → Except ε β) (o : OptionalRef Addr) : Except ε (Optional β) :=
  Utilities.Part03.transform f o.val

/-- [optional.ref.monadic]/6: on normal return the result contains a value
iff `*this` does. -/
theorem OptionalRef.transform_hasValue (f : Addr → Except ε β) (o : OptionalRef Addr)
    (r : Optional β) (h : o.transform f = .ok r) : Utilities.Part03.hasValue r = o.hasValue :=
  Utilities.Part03.transform_hasValue f o.val r h

/-- [optional.ref.monadic]/7–8: `or_else`. *Constraints*: `F` models
`invocable`. *Mandates*:
`is_same_v<remove_cvref_t<invoke_result_t<F>>, optional>`. -/
def refOrElseDecl (E : Env) (T F : QualType) : Decl :=
  { participates := E.modelsInvocable F []
    mandates :=
      match E.invokeResult F [] with
      | some R => sameQual (removeCVRef R) (E.optionalOf (lref T))
      | none => false }

/-- [optional.ref.monadic]/9 *Effects*: equivalent to `if (has_value())
return *val; else return std::forward<F>(f)();` — returning `*val`
constructs an `optional<T&>` referring to the same object. -/
def OptionalRef.orElse (f : Unit → Except ε (OptionalRef Addr)) (o : OptionalRef Addr) :
    Except ε (OptionalRef Addr) :=
  match o.val with
  | some a => .ok ⟨some a⟩
  | none => f ()

/-- [optional.ref.monadic]/9: an engaged `optional<T&>` is returned
unchanged and `f` is not invoked. -/
theorem OptionalRef.orElse_some (f : Unit → Except ε (OptionalRef Addr)) (o : OptionalRef Addr)
    (h : o.hasValue = true) : o.orElse f = .ok o := by
  cases o with
  | mk v =>
    cases v with
    | none => simp [OptionalRef.hasValue] at h
    | some a => rfl

/-! ## Checks -/

#guard (refDefaultCtor : OptionalRef Nat).hasValue = false
#guard refCtorValue (ε := String) (fun (n : Nat) => .ok n) 5 = .ok ⟨some 5⟩
#guard refCtorFromOptional (ε := String) (fun (n : Nat) => .ok (n + 100)) (some 1) = .ok ⟨some 101⟩
#guard refCtorFromOptional (ε := String) (fun (n : Nat) => .ok (n + 100)) none = .ok ⟨none⟩
#guard ((OptionalRef.mk (some 1)).swap ⟨none⟩) = ((⟨none⟩ : OptionalRef Nat), ⟨some 1⟩)
#guard (OptionalRef.mk (some 1)).reset.hasValue = false
#guard (OptionalRef.mk (some 1)).value = .ok 1
#guard (OptionalRef.mk (none : Option Nat)).value = .error .mk
#guard (OptionalRef.mk (none : Option Nat)).deref true = .contractViolation
#guard ((OptionalRef.mk (some 1)).emplace (ε := String) (fun (n : Nat) => .ok n) 2).1 = ⟨some 2⟩
#guard ((OptionalRef.mk (some 1)).emplace (fun (_ : Nat) => (.error "x" : Except String Nat)) 2).1
  = ⟨some 1⟩
#guard (OptionalRef.mk (some 1)).orElse (ε := String) (fun _ => .ok ⟨some 2⟩) = .ok ⟨some 1⟩
#guard (OptionalRef.mk (none : Option Nat)).orElse (ε := String) (fun _ => .ok ⟨some 2⟩)
  = .ok ⟨some 2⟩

end CppStd.Utilities.Part03
