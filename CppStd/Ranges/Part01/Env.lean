import CppStd.Ranges.Part01.Basic

/-!
# The translation-time environment of [range.access]

[range.access] defines each customization point object by case analysis on
the type and value category of its argument and on whether certain candidate
expressions are valid and what concepts their types model. Those facts are
owned by other clauses ([expr], [basic.lookup.argdep], [iterator.concepts],
[concepts], [class.derived]); they enter here as the fields of `Env`.
-/

namespace CppStd.Ranges.Part01

/-- The names looked up as members or by argument-dependent lookup in
[range.access]. -/
inductive Name where
  | begin | end_ | rbegin | rend | size | reserveHint | empty | data
  deriving Repr, DecidableEq

/-- Spelling of a looked-up name. -/
def Name.spelling : Name → String
  | .begin => "begin" | .end_ => "end" | .rbegin => "rbegin" | .rend => "rend"
  | .size => "size" | .reserveHint => "reserve_hint" | .empty => "empty" | .data => "data"

/-- Facts about the program and implementation that [range.access] and
[range.req] consult but that other subclauses own. All type arguments are the
types of expressions (non-reference) unless stated otherwise. -/
structure Env where
  /-- Integer-like types ([iterator.concept.winc]) and `size_t`/`ptrdiff_t`. -/
  ints : IntegerModel
  /-- [basic.types.general]/5: the type is complete. -/
  isComplete : CppType → Bool
  /-- [range.range]/6: the value of `enable_borrowed_range<T>` for
  cv-unqualified `T` (`false` unless specialized). -/
  enableBorrowedRange : CppType → Bool
  /-- [range.sized]/3: the value of `disable_sized_range<T>` for cv-unqualified
  `T` (`false` unless specialized). -/
  disableSizedRange : CppType → Bool
  /-- [expr.ref], [expr.call], [expr.type.conv]: for an lvalue `t` of class
  type `T`, the type of `auto(t.name())` when that expression is valid. -/
  memberCall : Name → QualType → Option CppType
  /-- [basic.lookup.argdep]: for an lvalue `t` of type `T`, the type of
  `auto(name(t))` when valid, "where the meaning of `name` is established
  as-if by performing argument-dependent lookup only". -/
  adlCall : Name → QualType → Option CppType
  /-- [iterator.concept.iterator] `input_or_output_iterator`. -/
  inputOrOutputIterator : CppType → Bool
  /-- [iterator.concept.input] `input_iterator`. -/
  inputIterator : CppType → Bool
  /-- [iterator.concept.forward] `forward_iterator`. -/
  forwardIterator : CppType → Bool
  /-- [iterator.concept.bidir] `bidirectional_iterator`. -/
  bidirectionalIterator : CppType → Bool
  /-- [iterator.concept.random.access] `random_access_iterator`. -/
  randomAccessIterator : CppType → Bool
  /-- [iterator.concept.contiguous] `contiguous_iterator`. -/
  contiguousIterator : CppType → Bool
  /-- [iterator.concept.output] `output_iterator<I, T>`. -/
  outputIterator : CppType → QualType → Bool
  /-- [iterator.concept.sentinel] `sentinel_for<S, I>` (sentinel first). -/
  sentinelFor : CppType → CppType → Bool
  /-- [iterator.concept.sizedsentinel] `sized_sentinel_for<S, I>`. -/
  sizedSentinelFor : CppType → CppType → Bool
  /-- [expr.add], [over.oper]: the type of `s - i` for a sentinel of type `S`
  and an iterator of type `I`, when valid. -/
  difference : CppType → CppType → Option CppType
  /-- `bool(i == s)` is a valid expression for `i : I`, `s : S`. -/
  eqComparable : CppType → CppType → Bool
  /-- [expr.type.conv]: `bool(x)` is valid for `x` of the given type. -/
  boolConvertible : CppType → Bool
  /-- [const.iterators.alias] *constant-iterator*. -/
  constantIterator : CppType → Bool
  /-- [const.iterators.iterator] `basic_const_iterator<I>`. -/
  basicConstIterator : CppType → CppType
  /-- [reverse.iterator] `reverse_iterator<I>`. -/
  reverseIterator : CppType → CppType
  /-- [pointer.conversion] the type of `to_address(i)`, when valid. -/
  toAddress : CppType → Option CppType
  /-- [readable.traits] `iter_value_t<I>`. -/
  iterValue : CppType → Option QualType
  /-- [iterator.synopsis] `iter_reference_t<I>` (may be a reference type). -/
  iterReference : CppType → Option QualType
  /-- [incrementable.traits] `iter_difference_t<I>`. -/
  iterDifference : CppType → Option QualType
  /-- [iterator.synopsis] `iter_const_reference_t<I>`. -/
  iterConstReference : CppType → Option QualType
  /-- [iterator.synopsis] `iter_rvalue_reference_t<I>`. -/
  iterRvalueReference : CppType → Option QualType
  /-- [iterator.synopsis] `iter_common_reference_t<I>`. -/
  iterCommonReference : CppType → Option QualType
  /-- [concepts.object] `movable<T>` (`T` may be a reference type). -/
  movable : QualType → Bool
  /-- [concept.copyconstructible] `copy_constructible<T>`. -/
  copyConstructible : QualType → Bool
  /-- [concepts.object] `copyable<T>`. -/
  copyable : QualType → Bool
  /-- [concept.constructible] `constructible_from<T, U>`. -/
  constructibleFrom : QualType → QualType → Bool
  /-- [concept.derived] `derived_from<T, view_base>`. -/
  derivedFromViewBase : CppType → Bool
  /-- [class.derived]: the base classes (direct or indirect) of `T` that are
  specializations `view_interface<U>`, each with `U` and whether it is a
  public base class. -/
  viewInterfaceBases : CppType → List (QualType × Bool)
  /-- [range.view]/6: a program-provided specialization of `enable_view` for
  the (cv-unqualified) type, if any. -/
  enableViewSpecialization : CppType → Option Bool
  /-- [range.refinements]/6: the (cv-unqualified, non-reference) type is a
  specialization of `initializer_list` ([initializer.list.syn]). -/
  isInitializerList : CppType → Bool

/-- Properties of the `Env` oracles that hold in every C++ program by the
clauses that own them. They are assumptions of the theorems that reproduce
the notes of [range.access]; the resolution functions do not depend on
them. -/
structure Env.Lawful (env : Env) : Prop where
  /-- [iterator.concept.contiguous]: `contiguous_iterator` refines
  `random_access_iterator`. -/
  contiguous_random : ∀ t, env.contiguousIterator t = true → env.randomAccessIterator t = true
  /-- [iterator.concept.random.access]. -/
  random_bidir : ∀ t, env.randomAccessIterator t = true → env.bidirectionalIterator t = true
  /-- [iterator.concept.bidir]. -/
  bidir_forward : ∀ t, env.bidirectionalIterator t = true → env.forwardIterator t = true
  /-- [iterator.concept.forward]. -/
  forward_input : ∀ t, env.forwardIterator t = true → env.inputIterator t = true
  /-- [iterator.concept.input]. -/
  input_io : ∀ t, env.inputIterator t = true → env.inputOrOutputIterator t = true
  /-- [iterator.concept.contiguous], [iterator.traits]: a pointer to the
  (object) element type of an array whose `remove_all_extents_t` is complete
  models `contiguous_iterator`. -/
  array_pointer : ∀ T e, arrayElement T = some e → e.ty.isObjectType = true →
    env.isComplete (removeAllExtents T).ty = true → env.contiguousIterator (.pointer e) = true
  /-- [iterator.concept.sentinel]: a forward iterator type is a sentinel for
  itself (it is `semiregular` and equality comparable). -/
  forward_self_sentinel : ∀ t, env.forwardIterator t = true → env.sentinelFor t t = true
  /-- [reverse.iterator]: `reverse_iterator<I>` of a bidirectional iterator
  models `bidirectional_iterator`. -/
  reverse_bidir : ∀ t, env.bidirectionalIterator t = true →
    env.bidirectionalIterator (env.reverseIterator t) = true
  /-- [const.iterators]: `basic_const_iterator<I>` of an input iterator models
  `input_iterator` and *constant-iterator*. -/
  basicConst_input : ∀ t, env.inputIterator t = true →
    env.inputIterator (env.basicConstIterator t) = true ∧
    env.constantIterator (env.basicConstIterator t) = true
  /-- [const.iterators.iterator]: `basic_const_iterator<I>` is a sentinel for
  itself, and `basic_const_iterator<S>`/`S` are sentinels for the constant
  iterators of anything `S` is a sentinel for. -/
  const_sentinel : ∀ s i, env.sentinelFor s i = true →
    (env.inputIterator s = true →
      env.sentinelFor (if env.constantIterator s then s else env.basicConstIterator s)
        (if env.constantIterator i then i else env.basicConstIterator i) = true) ∧
    (env.inputIterator s = false →
      env.sentinelFor s (if env.constantIterator i then i else env.basicConstIterator i) = true)
  /-- [iterator.concept.contiguous]: `to_address` of a contiguous iterator is
  valid and yields a pointer to object type. -/
  contiguous_toAddress : ∀ t, env.contiguousIterator t = true →
    ∃ p, env.toAddress t = some p ∧ isPointerToObject p = true

end CppStd.Ranges.Part01
