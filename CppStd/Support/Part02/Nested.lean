import CppStd.Core
import CppStd.Support.Part02.Propagation

/-!
# [except.nested] `nested_exception`
-/

namespace CppStd.Support.Part02

/-- The members of `std::nested_exception` as listed in [except.nested]. -/
inductive NestedMember where
  /-- `nested_exception() noexcept;` -/
  | defaultCtor
  /-- `nested_exception(const nested_exception&) noexcept = default;` -/
  | copyCtor
  /-- `nested_exception& operator=(const nested_exception&) noexcept = default;` -/
  | assign
  /-- `virtual ~nested_exception() = default;` -/
  | dtor
  /-- `[[noreturn]] void rethrow_nested() const;` -/
  | rethrow_nested
  /-- `exception_ptr nested_ptr() const noexcept;` -/
  | nested_ptr
  deriving Repr, DecidableEq, Inhabited

/-- Whether the member is declared `noexcept`. -/
def NestedMember.isNoexcept : NestedMember → Bool
  | .rethrow_nested => false
  | _ => true

/-- Whether the member is declared `[[noreturn]]`. -/
def NestedMember.isNoreturn : NestedMember → Bool
  | .rethrow_nested => true
  | _ => false

/-- Whether the member is `const`-qualified. -/
def NestedMember.isConst : NestedMember → Bool
  | .rethrow_nested | .nested_ptr => true
  | _ => false

/-- Whether the member is virtual. -/
def NestedMember.isVirtual : NestedMember → Bool
  | .dtor => true
  | _ => false

/-- [except.nested]: the class synopsis, in order. -/
def nestedExceptionSynopsis : List NestedMember :=
  [.defaultCtor, .copyCtor, .assign, .dtor, .rethrow_nested, .nested_ptr]

#guard nestedExceptionSynopsis.length == 6
#guard (nestedExceptionSynopsis.filter NestedMember.isVirtual) == [.dtor]
#guard (nestedExceptionSynopsis.filter NestedMember.isNoreturn) == [.rethrow_nested]
#guard (nestedExceptionSynopsis.filter (fun m => !m.isNoexcept)) == [.rethrow_nested]

/-- [except.nested]/2: `nested_exception` has a virtual destructor, which
makes it a polymorphic class whose presence can be tested for with
`dynamic_cast`. -/
def isPolymorphicClass (members : List NestedMember) : Bool :=
  members.any fun m => m.isVirtual

#guard isPolymorphicClass nestedExceptionSynopsis = true

/-- [except.nested]/1: the state of a `nested_exception`: the currently
handled exception captured by the constructor and stored for later use. -/
structure NestedException where
  /-- The stored exception, as captured from `current_exception()`. -/
  stored : CurrentExceptionResult
  deriving Repr, DecidableEq, Inhabited

/-- [except.nested]/3 (Effects): the constructor calls `current_exception()`
and stores the returned value. -/
def NestedException.ctor (handled : Option ExceptionId) (copy : ExceptionId → CopyOutcome) :
    NestedException := ⟨currentException handled copy⟩

/-- [except.nested]/5 (Returns): the stored exception captured by this
object. -/
def NestedException.nestedPtr (ne : NestedException) : CurrentExceptionResult := ne.stored

/-- [except.nested]/4 (Effects): if `nested_ptr()` returns a null pointer,
the function calls `std::terminate`; otherwise it throws the stored
exception. -/
inductive RethrowNestedOutcome where
  /-- Calls `std::terminate`. -/
  | terminates
  /-- Throws the stored exception (through `rethrow_exception`). -/
  | throws (r : RethrowOutcome)
  deriving Repr, DecidableEq

/-- The result of `rethrow_nested()`: `terminate` for a null stored
pointer, otherwise the result of `rethrow_exception` on the stored
pointer. -/
def NestedException.rethrowNested (ne : NestedException) (makeU : ExceptionId → CopyOutcome) :
    RethrowNestedOutcome :=
  match ne.stored with
  | .null => .terminates
  | r => .throws (rethrowException (r.refersTo 0 1) makeU)

/-- A stored exception is null only when nothing was handled at
construction. -/
theorem NestedException.rethrowNested_of_nothing_handled (copy : ExceptionId → CopyOutcome) :
    (NestedException.ctor none copy).rethrowNested (fun _ => .copied .default) = .terminates := by
  simp [NestedException.ctor, NestedException.rethrowNested, currentException]

/-- [except.nested]/1: a mixin through multiple inheritance: a class `U`
combined with `nested_exception` carries both. -/
structure NestedMixin (U : Type) where
  /-- The `U` part, constructed from `std::forward<T>(t)`. -/
  base : U
  /-- The `nested_exception` part. -/
  nested : NestedException

/-! ## [except.nested]/6–9: `throw_with_nested`, `rethrow_if_nested` -/

/-- The type traits of `U = decay_t<T>` that [except.nested]/7–8 use
([meta.unary.prop.cat], owned by the core language clauses). -/
structure TypeFacts where
  /-- `is_class_v<U>`. -/
  isClass : Bool
  /-- `is_final_v<U>`. -/
  isFinal : Bool
  /-- `is_base_of_v<nested_exception, U>`. -/
  isBaseOfNested : Bool
  /-- `E` is a polymorphic class type. -/
  isPolymorphic : Bool
  /-- `nested_exception` is an inaccessible base class of `E`. -/
  inaccessibleBase : Bool
  /-- `nested_exception` is an ambiguous base class of `E`. -/
  ambiguousBase : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [except.nested]/8: whether the thrown exception is of an unspecified
type publicly derived from both `U` and `nested_exception`. -/
def wrapsInNested (u : TypeFacts) : Bool := u.isClass && !u.isFinal && !u.isBaseOfNested

#guard wrapsInNested { isClass := true, isFinal := false, isBaseOfNested := false, isPolymorphic := true, inaccessibleBase := false, ambiguousBase := false } = true
#guard wrapsInNested { isClass := true, isFinal := true, isBaseOfNested := false, isPolymorphic := true, inaccessibleBase := false, ambiguousBase := false } = false
#guard wrapsInNested { isClass := true, isFinal := false, isBaseOfNested := true, isPolymorphic := true, inaccessibleBase := false, ambiguousBase := false } = false
#guard wrapsInNested { isClass := false, isFinal := false, isBaseOfNested := false, isPolymorphic := false, inaccessibleBase := false, ambiguousBase := false } = false

/-- [except.nested]/8 (Throws): if `is_class_v<U> && !is_final_v<U> &&
!is_base_of_v<nested_exception, U>`, an exception of unspecified type that is
publicly derived from both `U` and `nested_exception` and constructed from
`std::forward<T>(t)`, otherwise `std::forward<T>(t)`. -/
inductive ThrowWithNestedOutcome (U : Type) where
  /-- Throws an exception of an unspecified type publicly derived from both
  `U` and `nested_exception`, constructed from the argument. -/
  | wrapped (nested : NestedException) (base : U)
  /-- Throws the argument itself. -/
  | plain (base : U)
  deriving Repr

instance [BEq U] : BEq (ThrowWithNestedOutcome U) := ⟨fun a b => match a, b with
  | .wrapped n₁ b₁, .wrapped n₂ b₂ => n₁ == n₂ && b₁ == b₂
  | .plain b₁, .plain b₂ => b₁ == b₂
  | _, _ => false⟩

/-- [except.nested]/8 (Expects): `U` meets the `Cpp17CopyConstructible`
requirements; the outcome of copying is given as input. -/
def throwWithNested (u : TypeFacts) (t : U) (copy : U → Option U)
    (handled : Option ExceptionId) (copyE : ExceptionId → CopyOutcome) : ThrowWithNestedOutcome U :=
  if wrapsInNested u then
    match copy t with
    | some t' => .wrapped (NestedException.ctor handled copyE) t'
    | none => .plain t
  else .plain t

#guard throwWithNested { isClass := true, isFinal := false, isBaseOfNested := false, isPolymorphic := true, inaccessibleBase := false, ambiguousBase := false } 5 (fun _ => some 5) none (fun _ => .copied .default)
  == .wrapped ⟨.null⟩ 5
#guard throwWithNested { isClass := false, isFinal := false, isBaseOfNested := false, isPolymorphic := false, inaccessibleBase := false, ambiguousBase := false } 5 (fun _ => some 5) none (fun _ => .copied .default)
  == .plain 5

/-- [except.nested]/9 (Effects): if `E` is not a polymorphic class type, or
if `nested_exception` is an inaccessible or ambiguous base class of `E`,
there is no effect; otherwise performs
`if (auto p = dynamic_cast<const nested_exception*>(addressof(e))) p->rethrow_nested();`. -/
inductive RethrowIfNestedOutcome where
  /-- No effect. -/
  | noEffect
  /-- `terminate` was called through `rethrow_nested`. -/
  | terminates
  /-- The nested exception was rethrown. -/
  | rethrows (r : RethrowOutcome)
  deriving Repr, DecidableEq

def rethrowIfNested (e : TypeFacts) (asNested : Option NestedException) (makeU : ExceptionId → CopyOutcome) :
    RethrowIfNestedOutcome :=
  if !e.isPolymorphic || e.inaccessibleBase || e.ambiguousBase then .noEffect
  else match asNested with
    | none => .noEffect
    | some ne =>
      match ne.rethrowNested makeU with
      | .terminates => .terminates
      | .throws r => .rethrows r

/-- No effect when `E` is not polymorphic, even if the cast would succeed. -/
theorem rethrowIfNested_not_polymorphic (e : TypeFacts) (asNested : Option NestedException)
    (makeU : ExceptionId → CopyOutcome) (h : e.isPolymorphic = false) :
    rethrowIfNested e asNested makeU = .noEffect := by
  simp [rethrowIfNested, h]

/-- No effect when the cast to `const nested_exception*` yields null. -/
theorem rethrowIfNested_cast_null (e : TypeFacts) (makeU : ExceptionId → CopyOutcome)
    (h : e.isPolymorphic = true) (hi : e.inaccessibleBase = false) (ha : e.ambiguousBase = false) :
    rethrowIfNested e none makeU = .noEffect := by
  simp [rethrowIfNested, h, hi, ha]

end CppStd.Support.Part02
