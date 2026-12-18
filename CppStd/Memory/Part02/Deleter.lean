import CppStd.Memory.Part02.Model

/-!
# [unique.ptr.dltr] Default deleters

`default_delete<T>` and `default_delete<T[]>`, with a small model of the
free store sufficient to state what "calls `delete` on `ptr`" and "calls
`delete[]` on `ptr`" do ([expr.new], [expr.delete]).
-/

namespace CppStd.Memory.Part02

/-! ## A model of the free store ([expr.new], [expr.delete]) -/

/-- Which form of *new-expression* created an object ([expr.new]/1): a
single object, or an array of `n` elements. -/
inductive NewForm where
  | single
  | array (n : Nat)
  deriving Repr, DecidableEq

/-- How a *new-expression* initializes the object ([expr.new]/24,
[dcl.init]): default-initialization (`new T`), value-initialization
(`new T()`, `new T[n]()`), or direct-initialization from arguments
(`new T(args...)`). -/
inductive InitForm (A : Type) where
  | default
  | value
  | direct (args : A)
  deriving Repr, DecidableEq

/-- An object created by a *new-expression* that has not been deleted
([expr.new], [basic.stc.dynamic]). -/
structure Cell (A : Type) where
  form : NewForm
  init : InitForm A
  deriving Repr, DecidableEq

/-- The objects with dynamic storage duration created by
*new-expression*s, by address ([basic.stc.dynamic]). -/
structure Heap (A : Type) where
  live : List (Nat × Cell A)
  deriving Repr, DecidableEq

/-- Pointer values of type `T*` into the free store: `none` is the null
pointer value ([basic.compound]/3). -/
abbrev HPtr := Option Nat

/-- The form of a *delete-expression* ([expr.delete]/1): `delete p`
(single-object delete) or `delete[] p` (array delete). A value of
`default_delete<T>` is `.single`, a value of `default_delete<T[]>` is
`.array` ([unique.ptr.dltr.dflt]/4, [unique.ptr.dltr.dflt1]/5); the classes
have no other state. -/
inductive DeleteForm where
  | single
  | array
  deriving Repr, DecidableEq

/-- [expr.delete]/2: a single-object delete requires an object created by a
non-array *new-expression*; an array delete requires an array created by an
array *new-expression*. -/
def DeleteForm.matches : DeleteForm → NewForm → Bool
  | .single, .single => true
  | .array, .array _ => true
  | _, _ => false

namespace Heap
variable {A : Type}

/-- The live object at an address ([basic.stc.dynamic]). -/
def lookup (h : Heap A) (a : Nat) : Option (Cell A) :=
  (h.live.find? (·.1 == a)).map (·.2)

/-- Evaluate a *new-expression* that obtains storage at address `addr`
([expr.new]/10): the result points to the created object. -/
def new (h : Heap A) (addr : Nat) (c : Cell A) : HPtr × Heap A :=
  (some addr, { live := (addr, c) :: h.live })

/-- Evaluate a *delete-expression* ([expr.delete]/2, /7): a null operand has
no effect; an operand of the matching form is destroyed and deallocated;
anything else is undefined behavior (`none`). -/
def delete (h : Heap A) (form : DeleteForm) : HPtr → Option (Heap A)
  | none => some h
  | some a =>
    match h.lookup a with
    | some c => if form.matches c.form then some { live := h.live.filter (·.1 != a) } else none
    | none => none

/-- Number of elements of the array a pointer points to
([unique.ptr.runtime.observers]/1), if it points to an array created by an
array *new-expression*. -/
def arrayLength (h : Heap A) : HPtr → Option Nat
  | none => none
  | some a =>
    match h.lookup a with
    | some ⟨.array n, _⟩ => some n
    | _ => none

end Heap

/-- The implementation's choice of storage for a *new-expression*
([expr.new]/10, [basic.stc.dynamic.allocation]): unspecified, except that
the storage is disjoint from that of any live object. -/
structure Allocator (A : Type) where
  fresh : Heap A → Nat
  fresh_not_live : ∀ h, ∀ x ∈ h.live, x.1 ≠ fresh h

namespace Heap
variable {A : Type}

/-- [expr.delete]: deleting a pointer just obtained from a matching
*new-expression* restores the free store. -/
theorem delete_new (al : Allocator A) (h : Heap A) (c : Cell A) (f : DeleteForm)
    (hm : f.matches c.form = true) :
    (h.new (al.fresh h) c).2.delete f (h.new (al.fresh h) c).1 = some h := by
  have hf := al.fresh_not_live h
  simp only [new, delete, lookup, List.find?_cons, beq_self_eq_true, Option.map_some, hm,
    ite_true]
  congr 1
  cases h with
  | mk live =>
    simp only [Heap.mk.injEq]
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using hf x hx

end Heap

/-! ## [unique.ptr.dltr.general] -/

/-- [unique.ptr.dltr.general]/1: "The class template `default_delete`
serves as the default deleter (destruction policy) for the class template
`unique_ptr`": the default template argument `D` for element type `T`
([unique.ptr.single.general] synopsis: `class D = default_delete<T>`). -/
def defaultDeleterFor (env : TypeEnv) (t : QualType) : QualType :=
  env.defaultDeleteType t

namespace DefaultDelete

/-! ## [unique.ptr.dltr.dflt] -/

/-- [unique.ptr.dltr.dflt] synopsis:
`constexpr default_delete() noexcept = default;`. There is no requirement
on `T`; in particular [unique.ptr.dltr.general]/2: "The template parameter
`T` of `default_delete` may be an incomplete type." -/
def defaultCtor : FnSpec where
  constraints := true
  mandates := true
  expects := True
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.dltr.dflt]/1:
`template<class U> constexpr default_delete(const default_delete<U>&) noexcept;`
*Constraints:* `U*` is implicitly convertible to `T*`. -/
def convertCtor (env : TypeEnv) (u t : QualType) : FnSpec where
  constraints := env.implicitlyConvertible (ptrTo u) (ptrTo t)
  mandates := true
  expects := True
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.dltr.dflt]/2, [unique.ptr.dltr.dflt1]/2: *Effects:*
"Constructs a `default_delete` object from another `default_delete<U>`
object." The class has no state beyond the form of delete it applies, which
the constructed object's type determines. -/
def convert (target : DeleteForm) (_other : DeleteForm) : DeleteForm := target

/-- [unique.ptr.dltr.dflt]/3: `constexpr void operator()(T* ptr) const;`
*Mandates:* `T` is a complete type. -/
def call (env : TypeEnv) (t : QualType) : FnSpec where
  constraints := true
  mandates := env.isComplete t
  expects := True
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- [unique.ptr.dltr.dflt]/4: *Effects:* "Calls `delete` on `ptr`";
[unique.ptr.dltr.dflt1]/5: "Calls `delete[]` on `ptr`". The deleter value
selects the form. Undefined behavior of the *delete-expression*
([expr.delete]/2) is `Result.ub`. -/
def invoke {A P Dl : Type} (d : DeleteForm) (ptr : HPtr) (s : State (Heap A) P Dl) :
    Result (State (Heap A) P Dl) Unit :=
  match s.world.delete d ptr with
  | some h => .ok () { s with world := h }
  | none => .ub

/-- [unique.ptr.dltr.general]/2: using `default_delete<T>` as a type and
constructing it is well-formed whether or not `T` is complete; only
`operator()` requires completeness ([unique.ptr.dltr.dflt]/3). -/
theorem incomplete_ok (env : TypeEnv) (t : QualType) :
    defaultCtor.conformance = .wellFormed ∧
    ((call env t).conformance = .illFormed ↔ env.isComplete t = false) := by
  refine ⟨rfl, ?_⟩
  cases h : env.isComplete t <;> simp [call, FnSpec.conformance, h]

/-! ## [unique.ptr.dltr.dflt1] -/

/-- [unique.ptr.dltr.dflt1]/1:
`template<class U> constexpr default_delete(const default_delete<U[]>&) noexcept;`
*Constraints:* `U(*)[]` is convertible to `T(*)[]`. -/
def arrayConvertCtor (env : TypeEnv) (u t : QualType) : FnSpec where
  constraints := env.arrayPtrConvertible u t
  mandates := true
  expects := True
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.dltr.dflt1]/3, /4:
`template<class U> constexpr void operator()(U* ptr) const;`
*Constraints:* `U(*)[]` is convertible to `T(*)[]`.
*Mandates:* `U` is a complete type. -/
def arrayCall (env : TypeEnv) (u t : QualType) : FnSpec where
  constraints := env.arrayPtrConvertible u t
  mandates := env.isComplete u
  expects := True
  isNoexcept := false
  isExplicit := false
  deleted := false

/-- [unique.ptr.dltr.dflt]/4: calling `default_delete<T>` on a null pointer
has no effect ([expr.delete]/7). -/
theorem invoke_null {A P Dl : Type} (d : DeleteForm) (s : State (Heap A) P Dl) :
    invoke d none s = .ok () s := rfl

/-- [unique.ptr.dltr.dflt]/4 with [expr.delete]/2: applying
`default_delete<T>` (single-object `delete`) to a pointer obtained from an
array *new-expression* is undefined, and vice versa
([unique.ptr.dltr.dflt1]/5). -/
theorem invoke_mismatch {A P Dl : Type} (d : DeleteForm) (a : Nat) (c : Cell A)
    (s : State (Heap A) P Dl) (hl : s.world.lookup a = some c)
    (hm : d.matches c.form = false) : invoke d (some a) s = .ub := by
  simp [invoke, Heap.delete, hl, hm]

end DefaultDelete

/-- [unique.ptr.dltr.general]/1: the semantics of `unique_ptr<T>` (`form =
.single`) and `unique_ptr<T[]>` (`form = .array`) with the default deleter:
`pointer` is `T*`, the deleter is value-initializable and calls
`delete`/`delete[]`. -/
def defaultDeleteSem (A : Type) (form : DeleteForm) : Sem (Heap A) HPtr DeleteForm :=
  Sem.ofValueDeleter none DefaultDelete.invoke (some form)

end CppStd.Memory.Part02
