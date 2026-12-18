import CppStd.Core

/-!
# [mdspan.layout.stride] – [mdspan.accessor.aligned]: shared local vocabulary

This file holds the definitions that the unit `containers-11` needs from
subclauses that precede it in [views.multidim] (`extents`, the layout mapping
requirements, the exposition-only helpers of [mdspan.layout.general]) and a
few list utilities.  Each such definition names its owning subclause.

Modelling conventions used throughout the unit:

* `dynamic_extent` is `none : Option Nat`; a static extent or padding value
  `n` is `some n`.
* extents are natural numbers, index values and user supplied strides are
  mathematical integers (`Int`); "representable as a value of type
  `index_type`" is `CppStd.Implementation.representable`.
-/

namespace CppStd.Containers.Part11

/-! ## List utilities -/

/-- Product of a list of naturals; used for "the size of the multidimensional
index space" ([mdspan.overview]/3) and the `fwd-prod-of-extents` /
`rev-prod-of-extents` helpers ([mdspan.extents.expo]). -/
def prod : List Nat → Nat
  | [] => 1
  | a :: l => a * prod l

/-- The fold `((i₀ * s₀) + ... + 0)` used by the `operator()` of every mapping
in this unit ([mdspan.layout.stride.obs]/4, [mdspan.layout.leftpad.obs]/5,
[mdspan.layout.rightpad.obs]/5).  Missing factors contribute nothing. -/
def dot : List Int → List Int → Int
  | i :: is, s :: ss => i * s + dot is ss
  | _, _ => 0

/-- All ways of inserting `a` into a list (helper for `perms`). -/
def inserts {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (inserts a l).map (b :: ·)

/-- All permutations of a list.  Used to decide the "there exists a
permutation P of the integers in the range [0, rank_)" conditions of
[mdspan.layout.stride.cons]/4 and [mdspan.layout.stride.obs]/6. -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap (inserts a)

theorem perm_of_mem_inserts {α : Type} {a : α} {l p : List α}
    (h : p ∈ inserts a l) : p.Perm (a :: l) := by
  induction l generalizing p with
  | nil => simp [inserts] at h; subst h; exact List.Perm.refl _
  | cons b l ih =>
    simp only [inserts, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact List.Perm.refl _
    · exact ((ih hq).cons b).trans (List.Perm.swap a b l)

theorem mem_inserts_append {α : Type} (a : α) (s t : List α) :
    s ++ a :: t ∈ inserts a (s ++ t) := by
  induction s with
  | nil => cases t <;> simp [inserts]
  | cons b s ih =>
    simp only [List.cons_append, inserts, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

/-- `perms l` enumerates exactly the permutations of `l`. -/
theorem mem_perms {α : Type} {l p : List α} : p ∈ perms l ↔ p.Perm l := by
  induction l generalizing p with
  | nil => simp [perms]
  | cons a l ih =>
    simp only [perms, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hp⟩
      exact (perm_of_mem_inserts hp).trans ((ih.1 hq).cons a)
    · intro h
      have ha : a ∈ p := h.symm.subset (List.mem_cons_self)
      obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      have h' : (s ++ t).Perm l :=
        List.Perm.cons_inv ((List.perm_middle (a := a) (l₁ := s) (l₂ := t)).symm.trans h)
      exact ⟨s ++ t, ih.2 h', mem_inserts_append a s t⟩

/-- "There exists a permutation `P` of the integers in the range `[0, n)`
such that `pred P`" ([mdspan.layout.stride.cons]/4,
[mdspan.layout.stride.obs]/6). -/
def ExistsPerm (n : Nat) (pred : List Nat → Bool) : Prop :=
  ∃ P : List Nat, P.Perm (List.range n) ∧ pred P = true

instance (n : Nat) (pred : List Nat → Bool) : Decidable (ExistsPerm n pred) :=
  decidable_of_iff ((perms (List.range n)).any pred = true) (by
    simp only [ExistsPerm, List.any_eq_true, mem_perms])

/-- `rel p_{i-1} p_i` holds for every `i` in `[1, |P|)`: the shape of the
conditions quantified "for all i in the range [1, rank_)" over consecutive
elements of a permutation ([mdspan.layout.stride.cons]/4,
[mdspan.layout.stride.obs]/6). -/
def adjAll (rel : Nat → Nat → Bool) : List Nat → Bool
  | a :: b :: t => rel a b && adjAll rel (b :: t)
  | _ => true

/-! ## Implementation context -/

/-- The implementation-defined quantities this unit depends on: the
fundamental-type parameters of [basic.fundamental] and which unsigned integer
type `size_t` is ([support.types.layout]). -/
structure Ctx where
  impl : Implementation
  /-- The type `std::size_t` ([support.types.layout]/3). -/
  sizeT : Fundamental
  /-- `size_t` is an unsigned integer type. -/
  sizeT_unsigned : sizeT.isUnsignedInteger = true

namespace Ctx

/-- "`v` is representable as a value of type `size_t`". -/
def repSize (C : Ctx) (v : Int) : Prop := C.impl.representable C.sizeT v

instance (C : Ctx) (v : Int) : Decidable (C.repSize v) :=
  inferInstanceAs (Decidable (C.impl.representable _ _))

/-- `numeric_limits<T>::max()` for an integer type ([basic.fundamental]). -/
def maxOf (C : Ctx) (t : Fundamental) : Int :=
  if C.impl.isSigned t then 2 ^ (C.impl.width t - 1) - 1 else 2 ^ C.impl.width t - 1

end Ctx

/-! ## [mdspan.layout.general]: `LEAST-MULTIPLE-AT-LEAST` -/

/-- [mdspan.layout.general]/2: `LEAST-MULTIPLE-AT-LEAST(x, y)` is `y` if `x`
is zero, otherwise the least multiple of `x` that is greater than or equal to
`y`.  (Owned by [mdspan.layout.general]; used by [mdspan.layout.leftpad] and
[mdspan.layout.rightpad].) -/
def leastMultipleAtLeast (x y : Nat) : Nat :=
  if x = 0 then y else ((y + x - 1) / x) * x

theorem leastMultipleAtLeast_zero (y : Nat) : leastMultipleAtLeast 0 y = y := by
  simp [leastMultipleAtLeast]

/-- The result is a multiple of `x` (for `x ≠ 0`). -/
theorem leastMultipleAtLeast_dvd {x : Nat} (hx : x ≠ 0) (y : Nat) :
    x ∣ leastMultipleAtLeast x y := by
  simp only [leastMultipleAtLeast, hx, ite_false]
  exact Nat.dvd_mul_left _ _

/-- The result is at least `y`. -/
theorem le_leastMultipleAtLeast (x y : Nat) : y ≤ leastMultipleAtLeast x y := by
  unfold leastMultipleAtLeast
  split
  · exact Nat.le_refl _
  · rename_i hx
    have hpos : 0 < x := Nat.pos_of_ne_zero hx
    have h := Nat.lt_mul_div_succ (y + x - 1) hpos
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h
    omega

/-- The result is the least such multiple. -/
theorem leastMultipleAtLeast_le {x y m : Nat} (hx : x ≠ 0) (hd : x ∣ m) (hm : y ≤ m) :
    leastMultipleAtLeast x y ≤ m := by
  simp only [leastMultipleAtLeast, hx, ite_false]
  obtain ⟨k, rfl⟩ := hd
  have hpos : 0 < x := Nat.pos_of_ne_zero hx
  have : (y + x - 1) / x < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  rw [Nat.mul_comm x k]
  exact Nat.mul_le_mul_right x (Nat.lt_succ_iff.mp this)

#guard leastMultipleAtLeast 0 7 = 7
#guard leastMultipleAtLeast 4 5 = 8
#guard leastMultipleAtLeast 4 8 = 8
#guard leastMultipleAtLeast 4 0 = 0

/-! ## `extents` ([mdspan.extents]) -/

/-- A static extent: `none` is `dynamic_extent` ([span.syn]). -/
abbrev StaticExtent := Option Nat

/-- A specialization `extents<IndexType, Extents...>` ([mdspan.extents.overview]):
the index type and the pack of static extents. -/
structure ExtentsType where
  indexType : Fundamental
  static : List StaticExtent
  deriving Repr, DecidableEq

namespace ExtentsType

/-- `extents::rank()` ([mdspan.extents.overview]). -/
def rank (T : ExtentsType) : Nat := T.static.length

/-- `extents::rank_dynamic()` ([mdspan.extents.overview]). -/
def rankDynamic (T : ExtentsType) : Nat := T.static.count none

/-- `extents::static_extent(r)` ([mdspan.extents.obs]); `none` is
`dynamic_extent`. -/
def staticExtent (T : ExtentsType) (r : Nat) : StaticExtent := T.static.getD r none

/-- [mdspan.extents.cons]/1 (constraints of the converting constructor), which
is what `is_constructible_v<extents_type, OtherExtents>` tests in this unit:
equal ranks and, in each dimension, equal static extents unless one of them
is `dynamic_extent`. -/
def constructibleFrom (T O : ExtentsType) : Bool :=
  T.rank == O.rank &&
    (T.static.zip O.static).all fun (t, o) => t.isNone || o.isNone || t == o

/-- [mdspan.extents.cons]/4: the `explicit` condition of the converting
constructor of `extents`. -/
def explicitFrom (C : Ctx) (T O : ExtentsType) : Bool :=
  ((T.static.zip O.static).any fun (t, o) => t.isSome && o.isNone) ||
    decide (C.maxOf T.indexType < C.maxOf O.indexType)

/-- `is_convertible_v<OtherExtents, extents_type>`: constructible through a
non-explicit constructor ([mdspan.extents.cons]). -/
def convertibleFrom (C : Ctx) (T O : ExtentsType) : Bool :=
  T.constructibleFrom O && !T.explicitFrom C O

end ExtentsType

/-- A value of a specialization of `extents` ([mdspan.extents]): its type and
the extent of every dimension. -/
structure Extents where
  ty : ExtentsType
  /-- `extent(r)` for each rank index `r`. -/
  ext : List Nat
  deriving Repr, DecidableEq

namespace Extents

/-- Class invariant of `extents`: one extent per dimension, equal to the
static extent where that is not `dynamic_extent` ([mdspan.extents.obs]). -/
def WF (e : Extents) : Prop :=
  e.ext.length = e.ty.static.length ∧
    (e.ty.static.zip e.ext).all (fun (s, x) => s.isNone || s == some x) = true

instance (e : Extents) : Decidable e.WF := inferInstanceAs (Decidable (_ ∧ _))

/-- `rank()`. -/
def rank (e : Extents) : Nat := e.ty.rank

/-- `extent(r)` ([mdspan.extents.obs]). -/
def extent (e : Extents) (r : Nat) : Nat := e.ext.getD r 0

/-- [mdspan.overview]/3: the size of the multidimensional index space. -/
def size (e : Extents) : Nat := prod e.ext

/-- [mdspan.extents.expo]: `fwd-prod-of-extents(i)`, the product of
`extent(k)` for `k` in `[0, i)`. -/
def fwdProd (e : Extents) (i : Nat) : Nat := prod (e.ext.take i)

/-- [mdspan.extents.expo]: `rev-prod-of-extents(i)`, the product of
`extent(k)` for `k` in `[i + 1, rank())`. -/
def revProd (e : Extents) (i : Nat) : Nat := prod (e.ext.drop (i + 1))

/-- Value-initialized `extents_type()` ([mdspan.extents.cons]): dynamic
extents are zero. -/
def default (T : ExtentsType) : Extents := ⟨T, T.static.map (·.getD 0)⟩

/-- Direct-non-list-initialization of an `extents_type` object from another
`extents` value: the extents are carried over ([mdspan.extents.cons]/3). -/
def convert (T : ExtentsType) (o : Extents) : Extents := ⟨T, o.ext⟩

/-- [mdspan.extents.cmp]: `operator==` on `extents` of possibly different
specializations: equal rank and equal extents. -/
def eqv (a b : Extents) : Bool := a.ext == b.ext

/-- "`v` is representable as a value of type `index_type`" for
`index_type = e.ty.indexType` ([basic.fundamental]). -/
def repIndex (C : Ctx) (e : Extents) (v : Int) : Prop :=
  C.impl.representable e.ty.indexType v

instance (C : Ctx) (e : Extents) (v : Int) : Decidable (e.repIndex C v) :=
  inferInstanceAs (Decidable (C.impl.representable _ _))

end Extents

/-- [mdspan.overview]/2: a pack of integers `idx` is a multidimensional index
in the index space with extents `ext` if there is one index per dimension and
`0 ≤ idxᵢ < extᵢ` for each. -/
def InBounds : List Int → List Nat → Prop
  | [], [] => True
  | i :: is, e :: es => 0 ≤ i ∧ i < (e : Int) ∧ InBounds is es
  | _, _ => False

instance instDecidableInBounds : (idx : List Int) → (ext : List Nat) → Decidable (InBounds idx ext)
  | [], [] => isTrue trivial
  | i :: is, e :: es =>
    have := instDecidableInBounds is es
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | [], _ :: _ => isFalse (by simp [InBounds])
  | _ :: _, [] => isFalse (by simp [InBounds])

/-- [mdspan.overview]/2 for an `extents` object. -/
def Extents.IsMultiIndex (e : Extents) (idx : List Int) : Prop := InBounds idx e.ext

instance (e : Extents) (idx : List Int) : Decidable (e.IsMultiIndex idx) :=
  inferInstanceAs (Decidable (InBounds _ _))

theorem InBounds.length_eq : ∀ {idx : List Int} {ext : List Nat}, InBounds idx ext →
    idx.length = ext.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [InBounds.length_eq h.2.2]
  | [], _ :: _, h => by simp [InBounds] at h
  | _ :: _, [], h => by simp [InBounds] at h

/-- An index space that contains a multidimensional index is not empty. -/
theorem InBounds.prod_pos : ∀ {idx : List Int} {ext : List Nat}, InBounds idx ext →
    0 < prod ext
  | [], [], _ => by simp [prod]
  | i :: _, e :: _, h => by
    have h1 := h.1; have h2 := h.2.1
    have : 0 < e := by omega
    exact Nat.mul_pos this (InBounds.prod_pos h.2.2)
  | [], _ :: _, h => by simp [InBounds] at h
  | _ :: _, [], h => by simp [InBounds] at h

/-! ## Layout mappings as seen through [mdspan.layout.reqmts] -/

/-- Which layout mapping class template a mapping type is a specialization
of.  This is what the exposition-only `is-mapping-of`,
`is-layout-left-padded-mapping-of` and `is-layout-right-padded-mapping-of`
([mdspan.layout.general]/2) inspect; a padded kind carries its
`padding_value` (`none` is `dynamic_extent`). -/
inductive LayoutKind where
  | left | right | stride
  | leftPadded (paddingValue : Option Nat)
  | rightPadded (paddingValue : Option Nat)
  | other
  deriving Repr, DecidableEq

namespace LayoutKind

/-- [mdspan.layout.general]/2: `is-layout-left-padded-mapping-of<M>`. -/
def isLeftPadded : LayoutKind → Bool | leftPadded _ => true | _ => false

/-- [mdspan.layout.general]/2: `is-layout-right-padded-mapping-of<M>`. -/
def isRightPadded : LayoutKind → Bool | rightPadded _ => true | _ => false

/-- `M::padding_value` of a padded mapping type. -/
def paddingValue : LayoutKind → Option Nat
  | leftPadded p | rightPadded p => p
  | _ => none

end LayoutKind

/-- The observable interface of an object `m` of some layout mapping type
`M` ([mdspan.layout.reqmts]): the operations that the constructors and
comparison operators of this unit call on a mapping of another type. -/
structure MappingView where
  /-- The class template `M` is a specialization of. -/
  kind : LayoutKind
  /-- `m.extents()`. -/
  extents : Extents
  /-- `m(i...)`. -/
  apply : List Int → Int
  /-- `m.stride(r)`. -/
  stride : Nat → Int
  /-- `m.required_span_size()`. -/
  requiredSpanSize : Int
  /-- `M::is_always_unique()`. -/
  isAlwaysUnique : Bool
  /-- `M::is_always_exhaustive()`. -/
  isAlwaysExhaustive : Bool
  /-- `M::is_always_strided()`. -/
  isAlwaysStrided : Bool

/-- The constraints on a type `OtherIndexType` / `Indices` used as an index:
`is_convertible_v<..., index_type>` and
`is_nothrow_constructible_v<index_type, ...>` ([meta.rel], [meta.unary.prop]),
as answered by the implementation's type traits for that type. -/
structure IndexConv where
  convertible : Bool
  nothrowConstructible : Bool
  deriving Repr, DecidableEq

/-- Both index-conversion constraints hold. -/
def IndexConv.ok (c : IndexConv) : Bool := c.convertible && c.nothrowConstructible

/-- Properties of a class type that this unit asserts for its classes:
"is a trivially copyable type" ([basic.types.general]) and which of the
object concepts of [concepts.object] it models. -/
structure TypeProperties where
  triviallyCopyable : Bool
  /-- models `copyable` -/
  copyable : Bool
  /-- models `semiregular` (`copyable` and `default_initializable`) -/
  semiregular : Bool
  /-- models `regular` (`semiregular` and `equality_comparable`) -/
  regular : Bool
  deriving Repr, DecidableEq

/-- A sample implementation (LP64-like, 8-bit bytes) used by the checks in
this unit. -/
def sampleImpl : Implementation where
  charBit := 8
  charBit_ge := by decide
  width
    | .bool | .char | .signedChar | .unsignedChar | .char8T => 8
    | .short | .unsignedShort | .char16T => 16
    | .int | .unsignedInt | .char32T | .wcharT => 32
    | .long | .unsignedLong | .longLong | .unsignedLongLong => 64
    | .extSigned _ | .extUnsigned _ => 128
    | _ => 0
  charIsSigned := true
  wcharIsSigned := true
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

/-- The sample context: `size_t` is `unsigned long`. -/
def sampleCtx : Ctx := ⟨sampleImpl, .unsignedLong, rfl⟩

#guard sampleCtx.repSize (2 ^ 64 - 1) ∧ ¬ sampleCtx.repSize (2 ^ 64)
#guard sampleCtx.maxOf .int = 2147483647

end CppStd.Containers.Part11
