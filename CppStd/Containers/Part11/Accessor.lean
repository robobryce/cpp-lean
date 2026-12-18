import CppStd.Containers.Part11.Basic

/-!
# [mdspan.accessor] Accessor policy

Accessor policy requirements, `default_accessor` and `aligned_accessor`.
-/

namespace CppStd.Containers.Part11

/-! ## [mdspan.accessor.general] -/

/-- [mdspan.accessor.general]/1, /3: an *accessor policy* `A` with a value
`a`: it "defines types and operations by which a reference to a single object
is created from an abstract data handle to a number of such objects and an
index".  `Handle` is `A::data_handle_type` (the type of `p`), `OffHandle` is
`A::offset_policy::data_handle_type`, and `Obj` identifies the objects that
references can denote.  `access p i` is `a.access(p, i)`: `some o` when it
produces a valid reference to the object `o`, `none` when it does not;
indices (`n`, `i`, `j`) are values of `size_t`, modelled by `Nat`.
Both operations being functions of `(a, p, i)` is what
[mdspan.accessor.reqmts]/7 and /11 call *equality preserving*. -/
structure AccessorPolicy (Handle OffHandle Obj : Type) where
  /-- `a.access(p, i)` ([mdspan.accessor.reqmts]/6). -/
  access : Handle → Nat → Option Obj
  /-- `a.offset(p, i)` ([mdspan.accessor.reqmts]/9). -/
  offset : Handle → Nat → OffHandle

namespace AccessorPolicy

variable {Handle OffHandle OffHandle' Obj : Type}

/-- [mdspan.accessor.general]/2: `[0, N)` is an *accessible range* of a data
handle `p` and an accessor `a` if, for each `i` in the range, the accessor
policy's `access` function produces a valid reference to an object. -/
def Accessible (a : AccessorPolicy Handle OffHandle Obj) (p : Handle) (N : Nat) : Prop :=
  ∀ i, i < N → (a.access p i).isSome = true

instance (a : AccessorPolicy Handle OffHandle Obj) (p : Handle) (N : Nat) :
    Decidable (a.Accessible p N) :=
  inferInstanceAs (Decidable (∀ i, i < N → _))

/-- [mdspan.accessor.general]/2: accessible ranges are downward closed. -/
theorem Accessible.mono {a : AccessorPolicy Handle OffHandle Obj} {p : Handle} {N M : Nat}
    (h : a.Accessible p N) (hM : M ≤ N) : a.Accessible p M :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hM)

/-- [mdspan.accessor.general]/2: the empty range is accessible for every
handle and accessor. -/
theorem accessible_zero (a : AccessorPolicy Handle OffHandle Obj) (p : Handle) :
    a.Accessible p 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- [mdspan.accessor.reqmts]/10 (*Returns* of `a.offset(p, i)`): `q` such
that, for `b` being `A::offset_policy(a)` and any `n` for which `[0, n)` is
an accessible range of `p` and `a`: `[0, n - i)` is an accessible range of
`q` and `b`, and `b.access(q, j)` provides access to the same element as
`a.access(p, i + j)` for every `j` in `[0, n - i)`. -/
def OffsetSpec (a : AccessorPolicy Handle OffHandle Obj)
    (b : AccessorPolicy OffHandle OffHandle' Obj) : Prop :=
  ∀ (p : Handle) (i n : Nat), a.Accessible p n →
    b.Accessible (a.offset p i) (n - i) ∧
      ∀ j, j < n - i → b.access (a.offset p i) j = a.access p (i + j)

end AccessorPolicy

/-! ## [mdspan.accessor.reqmts] -/

/-- The type-level properties the accessor policy requirements ask of `A`
and of `A::data_handle_type` ([mdspan.accessor.reqmts]/1, /3): models
`copyable` ([concepts.object]) and the three `is_nothrow_*_v` traits
([meta.unary.prop]). -/
structure NothrowMovable where
  copyable : Bool
  nothrowMoveConstructible : Bool
  nothrowMoveAssignable : Bool
  nothrowSwappable : Bool
  deriving Repr, DecidableEq

/-- All four properties hold. -/
def NothrowMovable.ok (t : NothrowMovable) : Bool :=
  t.copyable && t.nothrowMoveConstructible && t.nothrowMoveAssignable && t.nothrowSwappable

/-- What this unit needs to know of an element type: its identity up to
cv-qualification, its cv-qualifiers, whether it is a complete type
([basic.types.general]), an object type, an abstract class type
([class.abstract]) or an array type ([dcl.array]), and `alignof`/`sizeof`
([expr.alignof], [expr.sizeof]). -/
structure ElementType where
  /-- identity of the cv-unqualified type -/
  id : Nat
  cv : CV
  complete : Bool
  isObject : Bool
  isAbstractClass : Bool
  isArray : Bool
  alignof : Nat
  sizeof : Nat
  deriving Repr, DecidableEq

/-- [mdspan.accessor.reqmts]/2: `A::element_type` is "a complete object type
that is not an abstract class type". -/
def ElementType.okForAccessor (e : ElementType) : Bool :=
  e.complete && e.isObject && !e.isAbstractClass

/-- [mdspan.accessor.default.overview]/2, [mdspan.accessor.aligned.overview]/3:
`ElementType` "is required to be a complete object type that is neither an
abstract class type nor an array type". -/
def ElementType.okForStdAccessor (e : ElementType) : Bool :=
  e.okForAccessor && !e.isArray

/-- The members of an accessor policy type other than `offset_policy`
([mdspan.accessor.reqmts]/1–/4): the properties of `A` itself,
`A::element_type`, the properties of `A::data_handle_type`, and whether
`A::reference` models `common_reference_with<A::reference&&, A::element_type&>`. -/
structure AccessorMembers where
  self : NothrowMovable
  elementType : ElementType
  dataHandle : NothrowMovable
  referenceCommonWithElement : Bool
  /-- `a.access(p, i)` is well-formed with type `A::reference`
  ([mdspan.accessor.reqmts]/6). -/
  accessReturnsReference : Bool
  /-- `a.offset(p, i)` is well-formed with type
  `A::offset_policy::data_handle_type` ([mdspan.accessor.reqmts]/9). -/
  offsetReturnsOffsetHandle : Bool
  deriving Repr, DecidableEq

/-- A description of an accessor policy type together with its
`offset_policy` chain ([mdspan.accessor.reqmts]/5): either `offset_policy`
is the type itself, or it is another described type `OP`, with a flag for
`constructible_from<OP, const A&>`. -/
inductive AccessorType where
  | selfOffset (m : AccessorMembers)
  | chained (m : AccessorMembers) (opConstructibleFromThis : Bool) (op : AccessorType)
  deriving Repr, DecidableEq

/-- The members of the described type. -/
def AccessorType.members : AccessorType → AccessorMembers
  | .selfOffset m => m
  | .chained m _ _ => m

/-- [mdspan.accessor.reqmts]/1–/4, /6, /9 without the `offset_policy`
requirement. -/
def AccessorMembers.ok (m : AccessorMembers) : Bool :=
  m.self.ok && m.elementType.okForAccessor && m.dataHandle.ok &&
    m.referenceCommonWithElement && m.accessReturnsReference && m.offsetReturnsOffsetHandle

/-- [mdspan.accessor.reqmts]/1: "a type `A` meets the accessor policy
requirements" — the type-level part: /1's four bullets, /2 `element_type`,
/3 `data_handle_type`, /4 `reference`, /6 and /9 the result types of
`access` and `offset`, and /5 `offset_policy`: a type `OP` that itself meets
the requirements, with `constructible_from<OP, const A&>` (for
`OP = A` this is copy construction, implied by `copyable`) and
`is_same_v<OP::element_type, A::element_type>`. -/
def AccessorType.meetsRequirements : AccessorType → Bool
  | .selfOffset m => m.ok
  | .chained m ctor op =>
    m.ok && op.meetsRequirements && ctor && op.members.elementType == m.elementType

/-- [mdspan.accessor.reqmts]/1, /10: the semantic part of the accessor policy
requirements for a value `a` whose `offset_policy` value `A::offset_policy(a)`
is `b`: `offset` satisfies its *Returns* specification, and `b` in turn
satisfies it with respect to its own offset policy value `b'` when
`offset_policy::offset_policy` is `offset_policy` itself. -/
structure MeetsSemantics {H H' Obj : Type} (a : AccessorPolicy H H' Obj)
    (b : AccessorPolicy H' H' Obj) : Prop where
  offset : a.OffsetSpec b
  offsetPolicy : b.OffsetSpec b

/-! ## Storage model for `ElementType*` data handles -/

/-- A value of type `ElementType*` pointing into (or one past the end of) an
array of `length` elements whose first element has address `base`
([basic.compound], [expr.add]/4): the array's identity, and the position
`pos` of the element pointed to. -/
structure Ptr where
  array : Nat
  length : Nat
  base : Nat
  elemSize : Nat
  pos : Nat
  deriving Repr, DecidableEq

/-- An array element: the object a `reference` (`ElementType&`) denotes. -/
structure ElemRef where
  array : Nat
  pos : Nat
  deriving Repr, DecidableEq

namespace Ptr

/-- `p + i` ([expr.add]/4). -/
def add (p : Ptr) (i : Nat) : Ptr := { p with pos := p.pos + i }

/-- "`[p, p + n)` is a valid range" ([iterator.requirements.general]): `p`
points into the array or past its end, and `p + n` is reachable within it. -/
def ValidRange (p : Ptr) (n : Nat) : Prop := p.pos + n ≤ p.length

instance (p : Ptr) (n : Nat) : Decidable (p.ValidRange n) := inferInstanceAs (Decidable (_ ≤ _))

/-- `p[i]` ([expr.sub]): the element `i` positions after `p`, if there is
one; otherwise the expression has undefined behavior and yields no valid
reference. -/
def index (p : Ptr) (i : Nat) : Option ElemRef :=
  if p.pos + i < p.length then some ⟨p.array, p.pos + i⟩ else none

/-- The address represented by the pointer ([basic.compound]). -/
def address (p : Ptr) : Nat := p.base + p.pos * p.elemSize

/-- `is_sufficiently_aligned<Alignment>(p)` ([ptr.align]): `p` points to an
object whose alignment is at least `Alignment`, i.e. its address is a
multiple of it. -/
def isSufficientlyAligned (alignment : Nat) (p : Ptr) : Bool := p.address % alignment == 0

end Ptr

/-- `is_convertible_v<From(*)[], To(*)[]>` for element types that are not
arrays ([conv.qual]): the two are the same type up to cv-qualification and
`To` is at least as cv-qualified as `From`. -/
def arrayPtrConvertible (src dst : ElementType) : Bool :=
  src.id == dst.id && decide (src.cv ≤ dst.cv)

/-- [conv.qual]: the qualification conversion above is reflexive. -/
theorem arrayPtrConvertible_refl (e : ElementType) : arrayPtrConvertible e e = true := by
  simp [arrayPtrConvertible, CV.le_refl]

/-- [conv.qual]: the qualification conversion above is transitive. -/
theorem arrayPtrConvertible_trans {a b c : ElementType}
    (h₁ : arrayPtrConvertible a b = true) (h₂ : arrayPtrConvertible b c = true) :
    arrayPtrConvertible a c = true := by
  simp only [arrayPtrConvertible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  exact ⟨h₁.1.trans h₂.1, CV.le_trans h₁.2 h₂.2⟩

/-- A member function of an accessor class as declared in a synopsis. -/
structure MemberDecl where
  name : String
  isNoexcept : Bool
  isExplicit : Bool
  isConst : Bool
  deriving Repr, DecidableEq

/-! ## [mdspan.accessor.default] `default_accessor` -/

namespace DefaultAccessor

/-- [mdspan.accessor.default.overview] synopsis: the member types of
`default_accessor<ElementType>`: `offset_policy = default_accessor`,
`element_type = ElementType`, `reference = ElementType&`,
`data_handle_type = ElementType*`.  A pointer type is copyable with
non-throwing move and swap; `ElementType&&` and `ElementType&` have the
common reference `ElementType&`. -/
def type (E : ElementType) : AccessorType :=
  .selfOffset
    { self := ⟨true, true, true, true⟩
      elementType := E
      dataHandle := ⟨true, true, true, true⟩
      referenceCommonWithElement := true
      accessReturnsReference := true
      offsetReturnsOffsetHandle := true }

/-- [mdspan.accessor.default.overview]/2: a specialization whose
`ElementType` is not a complete object type that is neither an abstract
class type nor an array type violates a requirement on the program. -/
def conformance (E : ElementType) : Conformance :=
  if E.okForStdAccessor then .wellFormed else .illFormed

/-- [mdspan.accessor.default.overview]/1: `default_accessor` meets the
accessor policy requirements (type-level part), for every admissible
`ElementType`. -/
theorem meetsRequirements {E : ElementType} (h : E.okForStdAccessor = true) :
    (type E).meetsRequirements = true := by
  simp only [ElementType.okForStdAccessor, Bool.and_eq_true] at h
  simp [type, AccessorType.meetsRequirements, AccessorMembers.ok, NothrowMovable.ok, h.1]

/-- [mdspan.accessor.default.overview]/3: each specialization is a trivially
copyable type that models `semiregular` (it is an empty class, so it is not
required to model `regular`: it declares no `operator==`). -/
def typeProperties : TypeProperties :=
  { triviallyCopyable := true, copyable := true, semiregular := true, regular := false }

/-- [mdspan.accessor.default.overview] synopsis: the member functions, all
`noexcept`; `access` and `offset` are `const`; the converting constructor is
not `explicit`. -/
def members : List MemberDecl :=
  [ ⟨"default_accessor()", true, false, false⟩,
    ⟨"default_accessor(default_accessor<OtherElementType>)", true, false, false⟩,
    ⟨"access", true, false, true⟩,
    ⟨"offset", true, false, true⟩ ]

/-- [mdspan.accessor.default.members]/1 (*Constraints* of the converting
constructor): `is_convertible_v<OtherElementType(*)[], element_type(*)[]>`. -/
def convCtorConstraints (other elem : ElementType) : Bool := arrayPtrConvertible other elem

/-- [mdspan.accessor.default.members]/2: `access(p, i)` is `return p[i];`. -/
def access (p : Ptr) (i : Nat) : Option ElemRef := p.index i

/-- [mdspan.accessor.default.members]/3: `offset(p, i)` is `return p + i;`. -/
def offset (p : Ptr) (i : Nat) : Ptr := p.add i

/-- `default_accessor<ElementType>` as an accessor policy value; the class
has no data members, so there is exactly one value. -/
def policy : AccessorPolicy Ptr Ptr ElemRef := ⟨access, offset⟩

/-- [mdspan.accessor.default.overview]/4: `[0, n)` is an accessible range
for `p` and a `default_accessor` if and only if `[p, p + n)` is a valid
range (for a pointer `p` that points into or one past the end of its array). -/
theorem accessible_iff {p : Ptr} (hp : p.pos ≤ p.length) (n : Nat) :
    policy.Accessible p n ↔ p.ValidRange n := by
  simp only [AccessorPolicy.Accessible, policy, access, Ptr.index, Ptr.ValidRange]
  constructor
  · intro h
    cases n with
    | zero => exact hp
    | succ k =>
      have := h k (Nat.lt_succ_self k)
      split at this
      · omega
      · simp at this
  · intro h i hi
    have : p.pos + i < p.length := by omega
    simp [this]

/-- [mdspan.accessor.default.overview]/1 with [mdspan.accessor.reqmts]/10:
`offset` meets its *Returns* specification, `offset_policy` being
`default_accessor` itself. -/
theorem offsetSpec : policy.OffsetSpec policy := by
  intro p i n h
  refine ⟨?_, ?_⟩
  · intro j hj
    have := h (i + j) (by omega)
    simpa [policy, access, offset, Ptr.index, Ptr.add, Nat.add_assoc] using this
  · intro j _
    simp [policy, access, offset, Ptr.index, Ptr.add, Nat.add_assoc]

/-- [mdspan.accessor.default.overview]/1: `default_accessor` meets the
semantic accessor policy requirements. -/
theorem meetsSemantics : MeetsSemantics policy policy := ⟨offsetSpec, offsetSpec⟩

end DefaultAccessor

/-! ## [mdspan.accessor.aligned] `aligned_accessor` -/

/-- "is a power of two": `n = 2^k` for some `k` (necessarily `k ≤ n`). -/
def isPowerOfTwo (n : Nat) : Bool := (List.range (n + 1)).any fun k => 2 ^ k == n

theorem isPowerOfTwo_iff (n : Nat) : isPowerOfTwo n = true ↔ ∃ k, 2 ^ k = n := by
  simp only [isPowerOfTwo, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨k, by have := Nat.lt_two_pow_self (n := k); omega, h⟩

namespace AlignedAccessor

/-- A specialization `aligned_accessor<ElementType, ByteAlignment>`
([mdspan.accessor.aligned.overview] synopsis); `byteAlignment` is the static
member `byte_alignment`. -/
structure Spec where
  elementType : ElementType
  byteAlignment : Nat
  deriving Repr, DecidableEq

/-- [mdspan.accessor.aligned.overview]/1 (*Mandates*): `byte_alignment` is a
power of two, and `byte_alignment >= alignof(ElementType)`. -/
def mandates (S : Spec) : Bool :=
  isPowerOfTwo S.byteAlignment && decide (S.elementType.alignof ≤ S.byteAlignment)

/-- [mdspan.accessor.aligned.overview]/1 and /3: a specialization violating
the *Mandates* or the requirement on `ElementType` is ill-formed. -/
def conformance (S : Spec) : Conformance :=
  if mandates S && S.elementType.okForStdAccessor then .wellFormed else .illFormed

/-- [mdspan.accessor.aligned.overview] synopsis: the member types:
`offset_policy = default_accessor<ElementType>`, `element_type = ElementType`,
`reference = ElementType&`, `data_handle_type = ElementType*`.  The
conversion function to `default_accessor<OtherElementType>` with
`OtherElementType = ElementType` makes
`constructible_from<offset_policy, const aligned_accessor&>` hold. -/
def type (S : Spec) : AccessorType :=
  .chained
    { self := ⟨true, true, true, true⟩
      elementType := S.elementType
      dataHandle := ⟨true, true, true, true⟩
      referenceCommonWithElement := true
      accessReturnsReference := true
      offsetReturnsOffsetHandle := true }
    (arrayPtrConvertible S.elementType S.elementType)
    (DefaultAccessor.type S.elementType)

/-- [mdspan.accessor.aligned.overview]/2: `aligned_accessor` meets the
accessor policy requirements (type-level part). -/
theorem meetsRequirements {S : Spec} (h : S.elementType.okForStdAccessor = true) :
    (type S).meetsRequirements = true := by
  have h' := h
  simp only [ElementType.okForStdAccessor, Bool.and_eq_true] at h'
  simp [type, AccessorType.meetsRequirements, AccessorMembers.ok, NothrowMovable.ok, h'.1,
    arrayPtrConvertible_refl, AccessorType.members,
    DefaultAccessor.type]

/-- [mdspan.accessor.aligned.overview]/4: each specialization is a trivially
copyable type that models `semiregular`. -/
def typeProperties : TypeProperties :=
  { triviallyCopyable := true, copyable := true, semiregular := true, regular := false }

/-- [mdspan.accessor.aligned.overview] synopsis: the member functions, all
`noexcept`; only the constructor from `default_accessor` is `explicit`; the
conversion function, `access` and `offset` are `const`. -/
def members : List MemberDecl :=
  [ ⟨"aligned_accessor()", true, false, false⟩,
    ⟨"aligned_accessor(aligned_accessor<OtherElementType, OtherByteAlignment>)",
      true, false, false⟩,
    ⟨"aligned_accessor(default_accessor<OtherElementType>)", true, true, false⟩,
    ⟨"operator default_accessor<OtherElementType>", true, false, true⟩,
    ⟨"access", true, false, true⟩,
    ⟨"offset", true, false, true⟩ ]

/-- [mdspan.accessor.aligned.overview]/5: `[0, n)` is an accessible range
for `p` and an `aligned_accessor` if and only if `[p, p + n)` is a valid
range and, if `n` is greater than zero,
`is_sufficiently_aligned<byte_alignment>(p)` is `true`. -/
def AccessibleRange (S : Spec) (p : Ptr) (n : Nat) : Prop :=
  p.ValidRange n ∧ (0 < n → p.isSufficientlyAligned S.byteAlignment = true)

instance (S : Spec) (p : Ptr) (n : Nat) : Decidable (AccessibleRange S p n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [mdspan.accessor.aligned.members]/1 (*Constraints* of the constructor
from `aligned_accessor<OtherElementType, OtherByteAlignment>`):
`is_convertible_v<OtherElementType(*)[], element_type(*)[]>` and
`OtherByteAlignment >= byte_alignment`. -/
def convCtorConstraints (S other : Spec) : Bool :=
  arrayPtrConvertible other.elementType S.elementType &&
    decide (S.byteAlignment ≤ other.byteAlignment)

/-- [mdspan.accessor.aligned.members]/3 (*Constraints* of the explicit
constructor from `default_accessor<OtherElementType>`):
`is_convertible_v<OtherElementType(*)[], element_type(*)[]>`. -/
def fromDefaultCtorConstraints (S : Spec) (other : ElementType) : Bool :=
  arrayPtrConvertible other S.elementType

/-- [mdspan.accessor.aligned.members]/7 (*Constraints* of
`operator default_accessor<OtherElementType>`):
`is_convertible_v<element_type(*)[], OtherElementType(*)[]>`. -/
def toDefaultConstraints (S : Spec) (other : ElementType) : Bool :=
  arrayPtrConvertible S.elementType other

/-- The abstract state of an `aligned_accessor` object: the class has no
non-static data members, so its state is determined by its specialization.
[mdspan.accessor.aligned.members]/2 and /4 (*Effects*: None) say the
converting constructors establish nothing beyond that: each yields the unique
value of the target specialization. -/
structure Value (S : Spec) where
  deriving Repr, DecidableEq

/-- [mdspan.accessor.aligned.members]/2 and /4: the converting constructors
have no effects; the result does not depend on the argument. -/
def convCtor {S : Spec} {Src : Type} (_ : Src) : Value S := ⟨⟩

/-- [mdspan.accessor.aligned.members]/2, /4: all values of a specialization
are equal, so the constructors' result is the default-constructed value. -/
theorem convCtor_eq_default {S : Spec} {Src : Type} (x : Src) (d : Value S) :
    convCtor (S := S) x = d := rfl

/-- `assume_aligned<N>(p)` ([ptr.align]): returns `p` if it is aligned to
`N`; otherwise the behavior is undefined (`none`). -/
def assumeAligned (n : Nat) (p : Ptr) : Option Ptr :=
  if p.isSufficientlyAligned n then some p else none

/-- [mdspan.accessor.aligned.members]/5 and /9 (*Preconditions* of
`access(p, i)` and `offset(p, i)`): `[0, i + 1)` is an accessible range for
`p` and `*this`. -/
def AccessPre (S : Spec) (p : Ptr) (i : Nat) : Prop := AccessibleRange S p (i + 1)

instance (S : Spec) (p : Ptr) (i : Nat) : Decidable (AccessPre S p i) :=
  inferInstanceAs (Decidable (AccessibleRange _ _ _))

/-- [mdspan.accessor.aligned.members]/5, /9: violating the precondition is
undefined behavior ([structure.specifications]). -/
def preconditionViolation : BehaviorClass := .undefined

/-- [mdspan.accessor.aligned.members]/6: `access(p, i)` is
`return assume_aligned<byte_alignment>(p)[i];`. -/
def access (S : Spec) (p : Ptr) (i : Nat) : Option ElemRef :=
  (assumeAligned S.byteAlignment p).bind fun q => q.index i

/-- [mdspan.accessor.aligned.members]/10: `offset(p, i)` is
`return assume_aligned<byte_alignment>(p) + i;`; `none` when
`assume_aligned` has undefined behavior. -/
def offset? (S : Spec) (p : Ptr) (i : Nat) : Option Ptr :=
  (assumeAligned S.byteAlignment p).map fun q => q.add i

/-- The value of `offset(p, i)` whenever it is defined: `p + i`. -/
def offset (p : Ptr) (i : Nat) : Ptr := p.add i

/-- [mdspan.accessor.aligned.members]/10: under its precondition, `offset`
is defined and returns `p + i`. -/
theorem offset?_eq {S : Spec} {p : Ptr} {i : Nat} (h : AccessPre S p i) :
    offset? S p i = some (offset p i) := by
  have := h.2 (Nat.succ_pos i)
  simp [offset?, assumeAligned, this, offset]

/-- [mdspan.accessor.aligned.members]/6: under its precondition, `access`
yields a valid reference, to the element `p[i]`. -/
theorem access_eq {S : Spec} {p : Ptr} {i : Nat} (h : AccessPre S p i) :
    access S p i = some ⟨p.array, p.pos + i⟩ := by
  have h1 := h.2 (Nat.succ_pos i)
  have h2 : p.pos + i < p.length := by have := h.1; simp only [Ptr.ValidRange] at this; omega
  simp [access, assumeAligned, h1, Ptr.index, h2]

/-- [mdspan.accessor.aligned.members]/8: the conversion function is
`return {};` — the value-initialized `default_accessor`. -/
def toDefault (S : Spec) (_ : Value S) : AccessorPolicy Ptr Ptr ElemRef := DefaultAccessor.policy

/-- `aligned_accessor<ElementType, ByteAlignment>` as an accessor policy
value; its offset handle is that of `default_accessor<ElementType>`. -/
def policy (S : Spec) : AccessorPolicy Ptr Ptr ElemRef := ⟨access S, offset⟩

/-- [mdspan.accessor.aligned.overview]/5 agrees with
[mdspan.accessor.general]/2: the ranges the draft declares accessible are
exactly those on which `access` produces valid references (for a pointer `p`
into or one past the end of its array). -/
theorem accessible_iff (S : Spec) {p : Ptr} (hp : p.pos ≤ p.length) (n : Nat) :
    (policy S).Accessible p n ↔ AccessibleRange S p n := by
  simp only [AccessorPolicy.Accessible, policy, AccessibleRange, Ptr.ValidRange]
  constructor
  · intro h
    cases n with
    | zero => exact ⟨hp, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ k =>
      have hk := h k (Nat.lt_succ_self k)
      have h0 := h 0 (Nat.succ_pos k)
      simp only [access, assumeAligned] at hk h0
      by_cases ha : p.isSufficientlyAligned S.byteAlignment = true
      · simp only [ha, ite_true, Option.bind_some, Ptr.index] at hk
        refine ⟨?_, fun _ => ha⟩
        split at hk
        · omega
        · simp at hk
      · simp [ha] at h0
  · rintro ⟨hv, ha⟩ i hi
    have hpre : AccessPre S p i :=
      ⟨by simp only [Ptr.ValidRange]; omega, fun _ => ha (by omega)⟩
    simp [access_eq hpre]

/-- [mdspan.accessor.aligned.overview]/2 with [mdspan.accessor.reqmts]/10:
`offset` meets its *Returns* specification with respect to
`offset_policy = default_accessor<ElementType>`. -/
theorem offsetSpec (S : Spec) : (policy S).OffsetSpec DefaultAccessor.policy := by
  intro p i n h
  have key : ∀ j, j < n - i →
      DefaultAccessor.policy.access (offset p i) j = (policy S).access p (i + j) := by
    intro j hj
    have hij := h (i + j) (by omega)
    simp only [policy, access, assumeAligned] at hij ⊢
    by_cases ha : p.isSufficientlyAligned S.byteAlignment = true
    · simp [ha, DefaultAccessor.policy, DefaultAccessor.access, offset, Ptr.index, Ptr.add,
        Nat.add_assoc]
    · simp [ha] at hij
  refine ⟨fun j hj => ?_, key⟩
  have := key j hj
  have hij := h (i + j) (by omega)
  show (DefaultAccessor.policy.access (offset p i) j).isSome = true
  rw [this]; exact hij

/-- [mdspan.accessor.aligned.overview]/2: `aligned_accessor` meets the
semantic accessor policy requirements. -/
theorem meetsSemantics (S : Spec) : MeetsSemantics (policy S) DefaultAccessor.policy :=
  ⟨offsetSpec S, DefaultAccessor.offsetSpec⟩

end AlignedAccessor

/-! ## Examples -/

/-- [mdspan.accessor.reqmts]/8 (note): the accessor where `p` is a
`span<element_type>` (here the pointer `p` and the `p.length - p.pos`
elements after it) and `access(p, i)` returns `p[i % p.size()]`. -/
def wrappingAccessor : AccessorPolicy Ptr Ptr ElemRef :=
  ⟨fun p i => p.index (i % (p.length - p.pos)), fun p _ => p⟩

/-- [mdspan.accessor.reqmts]/8 (note): that accessor "does not need to impose
a precondition on `i`": over a non-empty span every range is accessible. -/
theorem wrappingAccessor_accessible {p : Ptr} (h : p.pos < p.length) (n : Nat) :
    wrappingAccessor.Accessible p n := by
  intro i _
  have : i % (p.length - p.pos) < p.length - p.pos := Nat.mod_lt _ (by omega)
  have : p.pos + i % (p.length - p.pos) < p.length := by omega
  simp [wrappingAccessor, Ptr.index, this]

private def floatTy : ElementType := ⟨0, {}, true, true, false, false, 4, 4⟩
private def constFloatTy : ElementType := { floatTy with cv := CV.c }
private def buf (base pos : Nat) : Ptr := ⟨0, 8, base, 4, pos⟩

-- default_accessor
#guard DefaultAccessor.access (buf 1000 0) 3 = some ⟨0, 3⟩
#guard DefaultAccessor.access (buf 1000 0) 8 = none
#guard DefaultAccessor.offset (buf 1000 2) 3 = buf 1000 5
#guard DefaultAccessor.policy.Accessible (buf 1000 2) 6
#guard ¬ DefaultAccessor.policy.Accessible (buf 1000 2) 7
#guard DefaultAccessor.convCtorConstraints floatTy constFloatTy
#guard !DefaultAccessor.convCtorConstraints constFloatTy floatTy
#guard DefaultAccessor.conformance floatTy = .wellFormed
#guard DefaultAccessor.conformance { floatTy with isArray := true } = .illFormed
#guard (DefaultAccessor.type floatTy).meetsRequirements
#guard !(DefaultAccessor.type { floatTy with isAbstractClass := true }).meetsRequirements
-- aligned_accessor mandates
#guard AlignedAccessor.mandates ⟨floatTy, 16⟩
#guard !AlignedAccessor.mandates ⟨floatTy, 12⟩
#guard !AlignedAccessor.mandates ⟨floatTy, 2⟩
#guard !AlignedAccessor.mandates ⟨floatTy, 0⟩
#guard AlignedAccessor.conformance ⟨floatTy, 16⟩ = .wellFormed
#guard (AlignedAccessor.type ⟨floatTy, 16⟩).meetsRequirements
-- conversions: alignment may only be weakened implicitly
#guard AlignedAccessor.convCtorConstraints ⟨constFloatTy, 4⟩ ⟨floatTy, 16⟩
#guard !AlignedAccessor.convCtorConstraints ⟨floatTy, 16⟩ ⟨floatTy, 4⟩
#guard AlignedAccessor.toDefaultConstraints ⟨floatTy, 16⟩ constFloatTy
#guard !AlignedAccessor.fromDefaultCtorConstraints ⟨floatTy, 16⟩ constFloatTy
-- [mdspan.accessor.aligned.overview]/6 (example): `compute` tests
-- `is_sufficiently_aligned<4 * sizeof(float)>(x_handle)` and only then uses
-- `aligned_accessor<float, 4 * sizeof(float)>`.
#guard (buf 1024 0).isSufficientlyAligned (4 * floatTy.sizeof)
#guard AlignedAccessor.AccessibleRange ⟨floatTy, 16⟩ (buf 1024 0) 8
#guard AlignedAccessor.access ⟨floatTy, 16⟩ (buf 1024 0) 5 = some ⟨0, 5⟩
#guard AlignedAccessor.offset? ⟨floatTy, 16⟩ (buf 1024 0) 5 = some (buf 1024 5)
#guard !(buf 1028 0).isSufficientlyAligned (4 * floatTy.sizeof)
#guard ¬ AlignedAccessor.AccessibleRange ⟨floatTy, 16⟩ (buf 1028 0) 8
#guard AlignedAccessor.AccessibleRange ⟨floatTy, 16⟩ (buf 1028 0) 0
#guard AlignedAccessor.access ⟨floatTy, 16⟩ (buf 1028 0) 5 = none
#guard DefaultAccessor.policy.Accessible (buf 1028 0) 8
#guard ¬ AlignedAccessor.AccessPre ⟨floatTy, 16⟩ (buf 1024 0) 8

end CppStd.Containers.Part11
