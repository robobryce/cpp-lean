import CppStd.Core

/-!
# Type-level vocabulary of [smartptr]

The template arguments of `shared_ptr`, `weak_ptr`, `enable_shared_from_this`,
`out_ptr_t` and `inout_ptr_t`, and the type-system facts about them that are
defined elsewhere in the draft (pointer conversion, `delete`-expressions, the
`Allocator` and `NullablePointer` requirements, trait variables).
-/

namespace CppStd.Memory.Part03

/-- The pointer type `T*`. -/
def ptrOf (t : QualType) : CppType := .pointer t

/-- `remove_extent_t<T>` ([meta.unary.prop.part]): the `element_type` of
`shared_ptr<T>` and `weak_ptr<T>` ([util.smartptr.shared.general]/1,
[util.smartptr.weak.general]/1). One extent is removed. -/
def removeExtent (T : QualType) : QualType :=
  match T.ty with
  | .array e _ => e
  | _ => T

/-- `element_type` of `shared_ptr<T>` and `weak_ptr<T>`. -/
def elementType (T : QualType) : QualType := removeExtent T

/-- Shape of a template argument `T`: not an array, an array of known bound
`U[N]`, or an array of unknown bound `U[]`. -/
inductive ArrayShape where
  | nonArray
  | known (u : QualType) (n : Nat)
  | unknown (u : QualType)

/-- The shape of `T`. -/
def arrayShape (T : QualType) : ArrayShape :=
  match T.ty with
  | .array e (some n) => .known e n
  | .array e none => .unknown e
  | _ => .nonArray

theorem arrayShape_known {u : QualType} {n : Nat} : arrayShape (.mk {} (.array u (some n))) = .known u n := rfl
theorem arrayShape_unknown {u : QualType} : arrayShape (.mk {} (.array u none)) = .unknown u := rfl
theorem arrayShape_nonArray (cv : CV) {t : CppType} (h : ∀ u n, t ≠ .array u (some n)) (h' : ∀ u, t ≠ .array u none) :
    arrayShape (.mk cv t) = .nonArray := by
  cases t with
  | array e b =>
    cases b with
    | none => exact absurd rfl (h' e)
    | some n => exact absurd rfl (h e n)
  | _ => rfl

@[simp] theorem removeExtent_array_known (u : QualType) (n : Nat) :
    removeExtent (.mk {} (.array u (some n))) = u := rfl
@[simp] theorem removeExtent_array_unknown (u : QualType) :
    removeExtent (.mk {} (.array u none)) = u := rfl
@[simp] theorem removeExtent_of_nonArray (cv : CV) (t : CppType) (h : ∀ u b, t ≠ .array u b) :
    removeExtent (.mk cv t) = .mk cv t := by
  cases t with
  | array e b => exact absurd rfl (h e b)
  | _ => rfl

/-- Whether `T` is an array type (`U[N]` or `U[]`). -/
def isArrayType (T : QualType) : Bool :=
  match T.ty with
  | .array _ _ => true
  | _ => false

/-- Facts about types that the specifications of [smartptr] rely on and that
are defined in other clauses of the draft; they are parameters here. -/
structure TypeFacts where
  /-- Pointer conversion ([conv.ptr], [conv.array], [conv.func]): `A*` is
  convertible to `B*`. -/
  ptrConv : CppType → CppType → Bool
  /-- For `p` of type `Y*`, the expression `delete p` is well-formed
  ([expr.delete]/1). -/
  deleteWF : QualType → Bool
  /-- For `p` of type `Y*`, the expression `delete[] p` is well-formed. -/
  deleteArrayWF : QualType → Bool
  /-- For `p` of type `Y*`, `delete p` (or `delete[] p`) has well-defined
  behavior and does not throw ([util.smartptr.shared.const]/4). -/
  deleteOK : QualType → Addr → Prop
  /-- `remove_cv_t<Y>*` is implicitly convertible to `T*`
  ([util.smartptr.shared.const]/1, a requirement on the program). -/
  convRemoveCV : QualType → QualType → Bool
  /-- `Y` is a complete type ([basic.types]). -/
  isComplete : QualType → Bool
  /-- `Y` has an unambiguous and accessible base class that is a
  specialization of `enable_shared_from_this` ([util.smartptr.enab]). -/
  hasESFTBase : QualType → Bool
  /-- `is_move_constructible_v<D>` for a deleter type (by identity). -/
  isMoveConstructible : Nat → Bool
  /-- `is_constructible_v<T>` for a type identity. -/
  isConstructible : Nat → Bool
  /-- `is_pointer_v<T>`. -/
  isPointerType : Nat → Bool
  /-- `is_same_v<T, void*>`. -/
  isVoidPtr : Nat → Bool
  /-- `is_void_v<T>`. -/
  isVoidType : Nat → Bool

/-- `Y*` is convertible to `T*` ([util.smartptr.shared.general]/7). -/
def TypeFacts.ptrConvertible (F : TypeFacts) (Y T : QualType) : Prop := F.ptrConv (ptrOf Y) (ptrOf T) = true

/-- [util.smartptr.shared.general]/7: `Y*` is *compatible with* `T*` when
either `Y*` is convertible to `T*` or `Y` is `U[N]` and `T` is `U[]`. -/
def Compatible (F : TypeFacts) (Y T : QualType) : Prop :=
  F.ptrConvertible Y T ∨ ∃ u n, Y.ty = .array u (some n) ∧ T.ty = .array u none

/-- [util.smartptr.shared.const]/2: constraints on `T` and `Y` of
`shared_ptr(Y* p)`. -/
def CtorPtrConstraint (F : TypeFacts) (T Y : QualType) : Prop :=
  match T.ty with
  | .array _ (some n) =>
      F.deleteArrayWF Y = true ∧ F.ptrConv (.array (.mk {} (ptrOf Y)) (some n)) (ptrOf T) = true
  | .array _ none =>
      F.deleteArrayWF Y = true ∧ F.ptrConv (.array (.mk {} (ptrOf Y)) none) (ptrOf T) = true
  | _ => F.deleteWF Y = true ∧ F.ptrConvertible Y T

/-- [util.smartptr.shared.const]/7: the pointer constraints of
`shared_ptr(Y* p, D d)` (and the overloads with an allocator). -/
def CtorDeleterConstraint (F : TypeFacts) (T Y : QualType) (d : Nat) : Prop :=
  F.isMoveConstructible d = true ∧
    match T.ty with
    | .array _ (some n) => F.ptrConv (.array (.mk {} (ptrOf Y)) (some n)) (ptrOf T) = true
    | .array _ none => F.ptrConv (.array (.mk {} (ptrOf Y)) none) (ptrOf T) = true
    | _ => F.ptrConvertible Y T

/-- [util.smartptr.shared.const]/8: `d(p)` is a well-formed expression. -/
def DeleterCallable (F : TypeFacts) (d : Nat) : Prop := F.isMoveConstructible d = true

/-- [util.smartptr.shared.const]/26: constraints of `shared_ptr(const weak_ptr<Y>& r)`. -/
def CtorWeakConstraint (F : TypeFacts) (Y T : QualType) : Prop := Compatible F Y T

/-- [util.smartptr.shared.const]/31: constraints of `shared_ptr(unique_ptr<Y, D>&&)`:
`Y*` is compatible with `T*` and `unique_ptr<Y, D>::pointer` is convertible to
`element_type*`. -/
def CtorUniqueConstraint (F : TypeFacts) (Y T : QualType) (up : CppType) : Prop :=
  Compatible F Y T ∧ F.ptrConv up (ptrOf (elementType T)) = true

/-- [util.smartptr.shared.general]/3: `T` may be an incomplete type: no
completeness is required of `T` (in particular `T` may be a function type,
note [util.smartptr.shared.general]/3). -/
theorem elementType_total (cv : CV) (t : CppType) : ∃ e : QualType, removeExtent (.mk cv t) = e := by
  cases t with
  | array e b => exact ⟨e, rfl⟩
  | _ => exact ⟨_, rfl⟩

/-- [util.smartptr.shared.general]/3 note: `T` can be a function type. -/
theorem elementType_function (ret : QualType) (params : List QualType) :
    elementType (.mk {} (.function ret params false .none .none false)) = .mk {} (.function ret params false .none .none false) := rfl

/-- [util.smartptr.enab]/3: `T` of `enable_shared_from_this` may be incomplete. -/
theorem enab_T_unconstrained (T : QualType) : elementType T = removeExtent T := rfl

end CppStd.Memory.Part03
