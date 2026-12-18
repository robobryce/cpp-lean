import CppStd.Memory.Part02.Single

/-!
# [unique.ptr.runtime] `unique_ptr` for array objects with a runtime length
-/

namespace CppStd.Memory.Part02
namespace Runtime

/-! ## [unique.ptr.runtime.general] -/

/-- [unique.ptr.runtime.general]: the synopsis of the partial specialization
`unique_ptr<T[], D>`, in declaration order. -/
def synopsis : List MemberDecl :=
  [ ⟨.ctorDefault, true, false, .yes, false, false⟩,
    ⟨.ctorPtr, true, true, .yes, false, true⟩,
    ⟨.ctorPtrDeleterLvalue, true, false, .yes, false, true⟩,
    ⟨.ctorPtrDeleterRvalue, true, false, .yes, false, true⟩,
    ⟨.ctorMove, true, false, .yes, false, false⟩,
    ⟨.ctorConvert, true, false, .yes, false, true⟩,
    ⟨.ctorNullptr, true, false, .yes, false, false⟩,
    ⟨.dtor, true, false, .yes, false, false⟩,
    ⟨.assignMove, true, false, .yes, false, false⟩,
    ⟨.assignConvert, true, false, .yes, false, true⟩,
    ⟨.assignNullptr, true, false, .yes, false, false⟩,
    ⟨.opIndex, true, false, .no, false, false⟩,
    ⟨.get, true, false, .yes, false, false⟩,
    ⟨.getDeleter, true, false, .yes, false, false⟩,
    ⟨.getDeleterConst, true, false, .yes, false, false⟩,
    ⟨.opBool, true, true, .yes, false, false⟩,
    ⟨.release, true, false, .yes, false, false⟩,
    ⟨.reset, true, false, .yes, false, true⟩,
    ⟨.resetNullptr, true, false, .yes, false, false⟩,
    ⟨.swap, true, false, .yes, false, false⟩,
    ⟨.ctorCopy, false, false, .no, true, false⟩,
    ⟨.assignCopy, false, false, .no, true, false⟩ ]

/-- [unique.ptr.runtime.general]/1, third bullet: "The observers
`operator*` and `operator->` are not provided." -/
example : MemberDecl.find? synopsis .opStar = none ∧
    MemberDecl.find? synopsis .opArrow = none := by decide

/-- [unique.ptr.runtime.general]/1, fourth bullet: "The indexing observer
`operator[]` is provided" (and it is not in the primary template). -/
example : (MemberDecl.find? synopsis .opIndex).isSome = true ∧
    MemberDecl.find? Single.synopsis .opIndex = none := by decide

/-- [unique.ptr.runtime.general]/1, fifth bullet: "The default deleter will
call `delete[]`": the form of *delete-expression* that
`default_delete<T>` applies for the template argument `T` of
`unique_ptr<T>` ([unique.ptr.dltr.dflt]/4, [unique.ptr.dltr.dflt1]/5). -/
def defaultDeleteForm (i : Inst) : DeleteForm :=
  if i.isArraySpec then .array else .single

/-- [unique.ptr.runtime.general]/2: "Descriptions are provided below only
for members that differ from the primary template": the members that
[unique.ptr.runtime.ctor] … [unique.ptr.runtime.modifiers] describe. All
other members of `synopsis` have the specification of the member of the
same name in [unique.ptr.single]. -/
def differsFromPrimary : Member → Bool
  | .ctorPtr | .ctorPtrDeleterLvalue | .ctorPtrDeleterRvalue | .ctorConvert
  | .assignConvert | .opIndex | .reset | .resetNullptr => true
  | _ => false

/-- [unique.ptr.runtime.general]/2: every member of the array
specialization that is not separately described is also a member of the
primary template, from which its description is taken. -/
example : (synopsis.filter fun d => !differsFromPrimary d.member).all
    (fun d => (MemberDecl.find? Single.synopsis d.member).isSome) = true := by decide

/-- [unique.ptr.runtime.general]/3: "The template argument `T` shall be a
complete type" (`T` being the element type of `unique_ptr<T[], D>`),
together with the requirements of the primary template
([unique.ptr.single.general]/2–/4). -/
structure ClientRequirements (env : TypeEnv) (R : ReqEnv) (i : Inst) : Prop where
  isArray : i.isArraySpec = true
  complete : env.isComplete i.elementType = true
  primary : Inst.ClientRequirements env R i

/-! ## [unique.ptr.runtime.ctor] -/

/-- [unique.ptr.runtime.ctor]/2, /4, [unique.ptr.runtime.modifiers]/3: the
*Constraints* on the type `U` of a pointer argument:
* `U` is the same type as `pointer`,
* (only for the constructors taking a deleter, /4) `U` is `nullptr_t`, or
* `pointer` is the same type as `element_type*`, `U` is a pointer type `V*`,
  and `V(*)[]` is convertible to `element_type(*)[]`. -/
def ptrArgOk (env : TypeEnv) (i : Inst) (u : QualType) (allowNullptr : Bool) : Bool :=
  u == i.pointer env ||
  (allowNullptr && u.ty.isNullptrT) ||
  (i.pointer env == ptrTo i.elementType &&
    match u.ty with
    | .pointer v => env.arrayPtrConvertible v i.elementType
    | _ => false)

/-- [unique.ptr.runtime.ctor]/1, /2:
`template<class U> constexpr explicit unique_ptr(U p) noexcept;`
"This constructor behaves the same as the constructor in the primary
template that takes a single parameter of type `pointer`", with the
additional *Constraints* `ptrArgOk`. -/
def ctorPtr (env : TypeEnv) (R : ReqEnv) (i : Inst) (u : QualType) : FnSpec :=
  let base := Single.ctorPtr env R i
  { base with constraints := base.constraints && ptrArgOk env i u false }

/-- [unique.ptr.runtime.ctor]/3, /4:
`template<class U> constexpr unique_ptr(U p, `*see below*` d) noexcept;`
(both overloads). "These constructors behave the same as the constructors
in the primary template that take a parameter of type `pointer` and a
second parameter", with the additional *Constraints* `ptrArgOk` (which here
also admits `nullptr_t`). -/
def ctorPtrDeleter (env : TypeEnv) (R : ReqEnv) (i : Inst) (c : Single.DeleterCtor)
    (u : QualType) : FnSpec :=
  let base := Single.ctorPtrDeleter env R i c
  { base with constraints := base.constraints && ptrArgOk env i u true }

/-- [unique.ptr.runtime.ctor]/6 and [unique.ptr.runtime.asgn]/2, first four
bullets, where `UP` is `unique_ptr<U, E>`: `U` is an array type, `pointer`
is the same type as `element_type*`, `UP::pointer` is the same type as
`UP::element_type*`, and `UP::element_type(*)[]` is convertible to
`element_type(*)[]`. -/
def arrayConvertible (env : TypeEnv) (i src : Inst) : Bool :=
  src.T.ty.isArray &&
  i.pointer env == ptrTo i.elementType &&
  src.pointer env == ptrTo src.elementType &&
  env.arrayPtrConvertible src.elementType i.elementType

/-- [unique.ptr.runtime.ctor]/5, /6:
`template<class U, class E> constexpr unique_ptr(unique_ptr<U, E>&& u) noexcept;`
"This constructor behaves the same as in the primary template", except
that its *Constraints* are replaced by `arrayConvertible` and the deleter
condition `Single.deleterConvertible`. -/
def ctorConvert (env : TypeEnv) (R : ReqEnv) (i src : Inst) : FnSpec :=
  { Single.ctorConvert env R i src with
    constraints := arrayConvertible env i src && Single.deleterConvertible env src.D i.D }

/-! ## [unique.ptr.runtime.asgn] -/

/-- [unique.ptr.runtime.asgn]/1, /2:
`template<class U, class E> constexpr unique_ptr& operator=(unique_ptr<U, E>&& u) noexcept;`
"This operator behaves the same as in the primary template", except that
its *Constraints* are replaced by `arrayConvertible` and
`is_assignable_v<D&, E&&>`. -/
def assignConvert (env : TypeEnv) (R : ReqEnv) (i src : Inst) : FnSpec :=
  { Single.assignConvert env R i src with
    constraints := arrayConvertible env i src &&
      env.isAssignable (addLvalueReference i.D) (addRvalueReference src.D) }

/-- [unique.ptr.runtime.general]/1, first bullet: "conversions to or from
the non-array forms of `unique_ptr` produce an ill-formed program": the
converting constructor and assignment of the primary template reject an
array source, and those of the array specialization reject a non-array
source, so no conversion function is viable. -/
theorem no_conversion_between_forms (env : TypeEnv) (R : ReqEnv) (i src : Inst) :
    (src.T.ty.isArray = true →
      (Single.ctorConvert env R i src).viable = false ∧
      (Single.assignConvert env R i src).viable = false) ∧
    (src.T.ty.isArray = false →
      (ctorConvert env R i src).viable = false ∧
      (assignConvert env R i src).viable = false) := by
  constructor
  · intro h
    simp [Single.ctorConvert, Single.assignConvert, FnSpec.viable, h]
  · intro h
    simp [ctorConvert, assignConvert, arrayConvertible, FnSpec.viable, h]

/-! ## [unique.ptr.runtime.observers] -/

variable {W P Dl : Type}

/-- [unique.ptr.runtime.observers]/1: `operator[](size_t i)`.
*Preconditions:* `i <` the number of elements in the array to which the
stored pointer points. `length` gives that number for a pointer value. -/
def IndexExpects (length : P → Option Nat) (u : UniquePtr P Dl) (i : Nat) : Prop :=
  ∃ n, length u.p = some n ∧ i < n

/-- Decidability of the precondition of `operator[]`
([unique.ptr.runtime.observers]/1). -/
instance (length : P → Option Nat) (u : UniquePtr P Dl) (i : Nat) :
    Decidable (IndexExpects length u i) :=
  match h : length u.p with
  | some n =>
    if hi : i < n then isTrue ⟨n, h, hi⟩
    else isFalse (by rintro ⟨m, hm, hlt⟩; rw [h] at hm; cases hm; exact hi hlt)
  | none => isFalse (by rintro ⟨m, hm, _⟩; rw [h] at hm; cases hm)

/-- [unique.ptr.runtime.observers]/2: *Returns:* `get()[i]`, where `index`
is the meaning of the built-in subscript on `pointer` ([expr.sub]). -/
def opIndex {R : Type} (index : P → Nat → R) (u : UniquePtr P Dl) (i : Nat) : R :=
  index u.p i

/-- [unique.ptr.runtime.observers]/1: a call that violates the
precondition has undefined behavior ([structure.specifications]/3.3). -/
def indexBehavior (length : P → Option Nat) (u : UniquePtr P Dl) (i : Nat) : BehaviorClass :=
  if IndexExpects length u i then .defined else .undefined

/-! ## [unique.ptr.runtime.modifiers] -/

/-- [unique.ptr.runtime.modifiers]/1:
`constexpr void reset(nullptr_t p = nullptr) noexcept;`
*Effects:* equivalent to `reset(pointer())`. -/
def resetNullptr [DecidableEq P] (M : Sem W P Dl) (this : Addr) (s : State W P Dl) :
    Result (State W P Dl) Unit :=
  Single.reset M this M.null s

/-- [unique.ptr.runtime.modifiers]/2, /3:
`template<class U> constexpr void reset(U p) noexcept;`
"This function behaves the same as the `reset` member of the primary
template", with *Constraints* `ptrArgOk` (without the `nullptr_t`
alternative). -/
def resetSpec (env : TypeEnv) (i : Inst) (u : QualType) : FnSpec where
  constraints := ptrArgOk env i u false
  mandates := true
  expects := True
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.runtime.modifiers]/2: the effects of `reset(U p)`: those of
the primary template's `reset` applied to `p` converted to `pointer`
(`conv`, the identity or the qualification conversion admitted by /3). -/
def reset {PU : Type} [DecidableEq P] (M : Sem W P Dl) (conv : PU → P) (this : Addr) (p : PU)
    (s : State W P Dl) : Result (State W P Dl) Unit :=
  Single.reset M this (conv p) s

/-- [unique.ptr.runtime.ctor]/1: the effects of `unique_ptr(U p)`: those of
the primary template's constructor ([unique.ptr.single.ctor]/7) applied to
`p` converted to `pointer`. -/
def mkFromPtr {PU : Type} (M : Sem W P Dl) (conv : PU → P) (p : PU) : Option (UniquePtr P Dl) :=
  Single.mkFromPtr M (conv p)

/-- [unique.ptr.runtime.ctor]/3: the effects of `unique_ptr(U p, d)`: those
of the primary template's constructors ([unique.ptr.single.ctor]/11)
applied to `p` converted to `pointer` (a `nullptr_t` argument converts to
the null value). -/
def mkFromPtrDeleter {PU : Type} (M : Sem W P Dl) (conv : PU → P) (c : Single.DeleterCtor)
    (p : PU) (d : Dl) : UniquePtr P Dl × Dl :=
  Single.mkFromPtrDeleter M c (conv p) d

/-- [unique.ptr.runtime.modifiers]/1 with
[unique.ptr.single.modifiers]/4: after `reset(nullptr)`, `get()` is null
(for a deleter that leaves the unique pointer alone). -/
theorem resetNullptr_post [DecidableEq P] (M : Sem W P Dl) (hframe : M.DeleterFrame)
    (this : Addr) (s s' : State W P Dl) (h : resetNullptr M this s = .ok () s') :
    s'.get this = some M.null :=
  Single.reset_post M hframe this M.null s s' h

end Runtime
end CppStd.Memory.Part02
