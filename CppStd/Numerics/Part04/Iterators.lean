import CppStd.Numerics.Part04.Store

/-!
# [valarray.range]/1: the iterator requirements

[valarray.range]/1 says that `valarray<T>::iterator` meets the requirements of
a mutable *Cpp17RandomAccessIterator* ([random.access.iterators]) and models
`contiguous_iterator` ([iterator.concept.contiguous]), with `value_type` `T`
and `reference` `T&` (resp. `const T&` for `const_iterator`).

This file gives those requirements real content over the position model of
`Store.lean`:

* `IteratorTraits`: the associated types `iterator_traits<I>` reports, and the
  syntactic part of `contiguous_iterator` as a predicate on them;
* `IteratorOps` / `RandomAccessLaws`: the operational semantics and
  postconditions of the *Cpp17RandomAccessIterator* table and of
  [iterator.concept.random.access]/2, stated for an arbitrary iterator type;
* `positionOps`: positions into an array satisfy them, and are mutable
  (the *OutputIterator* requirement `*r = o`);
* the semantic requirements of [iterator.concept.contiguous]/2
  (`to_address`, `iter_move`, `iter_swap`) for positions, proved from the
  element addresses (`Store.Addresses`).
-/

namespace CppStd.Numerics.Part04

/-! ### Associated types -/

/-- [valarray.range]/1 ([iterator.traits]): the associated types of an
iterator type `I`, as reported by `iterator_traits<I>`. -/
structure IteratorTraits where
  /-- `difference_type`: a signed integer type. -/
  differenceType : CppType
  /-- `value_type`. -/
  valueType : CppType
  /-- `reference`. -/
  reference : CppType
  /-- `pointer`. -/
  pointer : CppType

/-- [iterator.cpp17.general]/1, [iterator.traits]: the iterator category
tags that `iterator_category` / `ITER_CONCEPT(X)` can name. -/
inductive IteratorCategory where
  /-- `input_iterator_tag`. -/
  | input
  /-- `output_iterator_tag` (not one of the six categories of the taxonomy). -/
  | output
  /-- `forward_iterator_tag`. -/
  | forward
  /-- `bidirectional_iterator_tag`. -/
  | bidirectional
  /-- `random_access_iterator_tag`. -/
  | randomAccess
  /-- `contiguous_iterator_tag`. -/
  | contiguous
  deriving Repr, DecidableEq

/-- [iterator.cpp17.general]/1, [basic.fundamental]: `difference_type` is a
signed integer type. -/
def IteratorTraits.differenceTypeIsSignedInteger (tr : IteratorTraits) : Bool :=
  match tr.differenceType with
  | .fundamental f =>
      match f with
      | .signedChar | .short | .int | .long | .longLong | .extSigned _ => true
      | _ => false
  | _ => false

/-- [valarray.range]/1: the traits of `valarray<T>::iterator` (`mutable`) and
of `const_iterator`: `difference_type` is `ptrdiff_t` (`long`), `value_type`
is `T`, `reference` is `T&` resp. `const T&`, `pointer` is `T*` resp.
`const T*`. -/
def IteratorKind.traits (t : CppType) : IteratorKind → IteratorTraits
  | .iterator =>
      ⟨.fundamental .long, t, .reference .lvalue (QualType.unqual t),
        .pointer (QualType.unqual t)⟩
  | .constIterator =>
      ⟨.fundamental .long, t, .reference .lvalue ((QualType.unqual t).addCV .c),
        .pointer ((QualType.unqual t).addCV .c)⟩

/-- [valarray.range]/1: `difference_type` is a signed integer type for both
iterator types. -/
theorem IteratorKind.traits_signed (t : CppType) (k : IteratorKind) :
    (k.traits t).differenceTypeIsSignedInteger = true := by
  cases k <;> rfl

/-- [valarray.range]/1: `value_type` is the template parameter `T` for both
iterator types. -/
theorem IteratorKind.traits_valueType (t : CppType) (k : IteratorKind) :
    (k.traits t).valueType = t := by cases k <;> rfl

/-! ### The syntactic requirements of `contiguous_iterator` -/

/-- [dcl.ref]: the type is an lvalue reference. -/
def IsLvalueReference : CppType → Bool
  | .reference .lvalue _ => true
  | _ => false

/-- [basic.type.qualifier] `remove_cvref_t`: strips a reference, then
cv-qualifiers. -/
def removeCvref : QualType → CppType
  | .mk _ (.reference _ q) => q.ty
  | q => q.ty

/-- [dcl.ref] `remove_reference_t`. -/
def removeReference : QualType → QualType
  | .mk _ (.reference _ q) => q
  | q => q

/-- [iterator.concept.contiguous]/1: the syntactic requirements of the
concept on an iterator type with traits `tr` and category tag `cat`. -/
structure ContiguousIteratorSyntax (tr : IteratorTraits) (cat : IteratorCategory) : Prop where
  /-- `is_lvalue_reference_v<iter_reference_t<I>>`. -/
  reference_isLvalue : IsLvalueReference tr.reference = true
  /-- `same_as<iter_value_t<I>, remove_cvref_t<iter_reference_t<I>>>`. -/
  valueType_eq : tr.valueType = removeCvref tr.reference
  /-- `to_address(i)` has return type `add_pointer_t<iter_reference_t<I>>`. -/
  pointer_isAddPointer : tr.pointer = .pointer (removeReference tr.reference)
  /-- `derived_from<ITER_CONCEPT(I), contiguous_iterator_tag>`. -/
  category_derives : cat = IteratorCategory.contiguous

/-- [valarray.range]/1: `iterator` and `const_iterator` satisfy the syntactic
requirements of `contiguous_iterator` with `value_type` `T` and `reference`
`T&` resp. `const T&`. -/
theorem IteratorKind.traits_contiguousSyntax (t : CppType) (k : IteratorKind) :
    ContiguousIteratorSyntax (k.traits t) IteratorCategory.contiguous := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · cases k <;> simp [traits, IsLvalueReference]
  · cases k <;> simp [traits, removeCvref, QualType.unqual, QualType.ty, QualType.addCV]
  · cases k <;> simp [traits, removeReference, QualType.unqual, QualType.addCV]

/-- [valarray.range]/1: `reference` is `T&` for `iterator` and `const T&` for
`const_iterator`. -/
def IteratorKind.traits_reference (t : CppType) : IteratorKind → CppType
  | .iterator => .reference .lvalue (QualType.unqual t)
  | .constIterator => .reference .lvalue ((QualType.unqual t).addCV .c)

/-- [valarray.range]/1: `traits` reports exactly those reference types. -/
theorem IteratorKind.traits_reference_eq (t : CppType) (k : IteratorKind) :
    (k.traits t).reference = k.traits_reference t := by cases k <;> rfl

/-! ### Operational semantics of a random access iterator -/

/-- Operations on an iterator type `I` over values `V`
([random.access.iterators], [iterator.concept.random.access]). -/
structure IteratorOps (I V : Type) where
  /-- `*a` (`none` when `a` is not dereferenceable: the table has a
  *Preconditions* element "a is dereferenceable"). -/
  deref : I → Option V
  /-- `++r` (returns `r`); modelled as the new value. -/
  succ : I → I
  /-- `--r`. -/
  pred : I → I
  /-- `a + n`. -/
  advance : I → Int → I
  /-- `n + a`. -/
  advanceLeft : Int → I → I
  /-- `a - n`. -/
  retreat : I → Int → I
  /-- `b - a`. -/
  distance : I → I → Int
  /-- `a[n]` (`none` when not dereferenceable). -/
  subscript : I → Int → Option V
  /-- `a == b`. -/
  eq : I → I → Bool
  /-- `a < b`. -/
  lt : I → I → Bool
  /-- `a > b`. -/
  gt : I → I → Bool
  /-- `a <= b`. -/
  le : I → I → Bool
  /-- `a >= b`. -/
  ge : I → I → Bool

/-- `n` applications of `++r` to `a` (the operational semantics of `r += n`
for `n >= 0` in the `r += n` row of [random.access.iterators]/1). -/
def IteratorOps.stepN (op : IteratorOps I V) : Nat → I → I
  | 0, a => a
  | n + 1, a => op.succ (op.stepN n a)

/-- [random.access.iterators]/1, [iterator.concept.random.access]/2: the
requirements, stated as laws on the operations of an iterator type. `D` is
the domain of `==`: iterators over the same underlying sequence. -/
structure RandomAccessLaws {I V : Type} [DecidableEq I] (op : IteratorOps I V)
    (D : I → I → Prop) : Prop where
  /-- `++r` is `r + 1` and `--r` is `r - 1`. -/
  succ_advance : ∀ a, op.succ a = op.advance a 1
  pred_advance : ∀ a, op.pred a = op.advance a (-1)
  /-- If `a` is incrementable, `--(++a)` equals `a`
  ([iterator.concept.bidir]/3). -/
  pred_succ : ∀ a, op.pred (op.succ a) = a
  /-- For `n >= 0`, `a + n` is `n` applications of `++a`. -/
  advance_steps : ∀ (n : Nat) (a : I), op.advance a n = op.stepN n a
  /-- `(a + 0)` is equal to `a`. -/
  add_zero : ∀ a, op.advance a 0 = a
  /-- `a + n == n + a`. -/
  add_comm : ∀ (n : Int) (a : I), op.advanceLeft n a = op.advance a n
  /-- For positive `x`, `y`: `(a + (x + y))` equals `((a + x) + y)`. -/
  add_add : ∀ (a : I) {x y : Int}, 0 ≤ x → 0 ≤ y →
    op.advance (op.advance a x) y = op.advance a (x + y)
  /-- `a - n` equals `a + (-n)`. -/
  retreat_add_neg : ∀ (a : I) (n : Int), op.retreat a n = op.advance a (-n)
  /-- `a[n]` equals `*(a + n)`. -/
  subscript_deref : ∀ (a : I) (n : Int), op.subscript a n = op.deref (op.advance a n)
  /-- Postcondition of `b - a`: if `a + n == b` then `b == a + (b - a)`. -/
  distance_add : ∀ (a b : I) (n : Int), op.advance a n = b →
    op.advance a (op.distance a b) = b
  /-- `sized_sentinel_for`: if `n >= 0`, the distance from `a` to `a + n`
  is `n`. -/
  distance_advance : ∀ (a : I) {n : Int}, 0 ≤ n → op.distance a (op.advance a n) = n
  /-- If `b` is reachable from `a` after `n` applications of `++a`, then
  `(b += -n)` and `(b -= n)` are equal to `a`. -/
  back : ∀ (a b : I) {n : Int}, 0 ≤ n → op.advance a n = b →
    op.advance b (-n) = a ∧ op.retreat b n = a
  /-- `a < b` is equivalent to `b - a > 0`. -/
  lt_iff : ∀ a b, D a b → op.lt a b = decide (0 < op.distance a b)
  /-- `a > b` is `b < a`. -/
  gt_iff : ∀ a b, op.gt a b = op.lt b a
  /-- `a <= b` is `!(b < a)`. -/
  le_iff : ∀ a b, op.le a b = !op.lt b a
  /-- `a >= b` is `!(a < b)`. -/
  ge_iff : ∀ a b, op.ge a b = !op.lt a b
  /-- `==` is equality. -/
  eq_iff : ∀ a b, op.eq a b = decide (a = b)
  /-- `<` is asymmetric (hence irreflexive). -/
  lt_irrefl : ∀ a b, D a b → op.lt a b = true → op.lt b a = false
  /-- `<` is transitive. -/
  lt_trans : ∀ a b c, D a b → D b c → op.lt a b = true → op.lt b c = true → op.lt a c = true
  /-- `<` is a total ordering on its domain. -/
  lt_total : ∀ a b, D a b → op.lt a b = false → op.lt b a = false → a = b
  /-- `bool(a <= b)` is true when `b` is reachable from `a`
  ([iterator.concept.random.access]/2). -/
  le_of_reach : ∀ (a b : I) {n : Int}, 0 ≤ n → op.advance a n = b → op.le a b = true

/-! ### Positions model the requirements -/

namespace Store
variable {T : Type}

/-- [valarray.range]/1: the iterator operations on positions into the arrays
of a store. -/
def positionOps (s : Store T) : IteratorOps Position T where
  deref r := s.read r
  succ r := r.advance 1
  pred r := r.advance (-1)
  advance r n := r.advance n
  advanceLeft n r := r.advance n
  retreat r n := r.advance (-n)
  distance a b := a.distance b
  subscript r n := s.read (r.advance n)
  eq a b := decide (a = b)
  lt a b := a.pos < b.pos
  gt a b := b.pos < a.pos
  le a b := !(b.pos < a.pos)
  ge a b := !(a.pos < b.pos)

end Store

/-- [iterator.cpp17.general]/1, [forward.iterators]/2 (domain of `==`):
two positions denote the same underlying sequence. -/
def Position.sameSequence (a b : Position) : Prop :=
  a.array = b.array ∧ a.generation = b.generation

theorem Position.sameSequence_refl (a : Position) : a.sameSequence a := ⟨rfl, rfl⟩

/-- Positions with the same array, generation and index are equal. -/
theorem Position.ext' (a b : Position) (h1 : a.array = b.array) (h2 : a.generation = b.generation)
    (h3 : a.pos = b.pos) : a = b := by
  cases a; cases b; simp_all

theorem Position.sameSequence_comm {a b : Position} (h : a.sameSequence b) : b.sameSequence a :=
  ⟨h.1.symm, h.2.symm⟩

theorem Position.sameSequence_trans {a b c : Position} (hab : a.sameSequence b)
    (hbc : b.sameSequence c) : a.sameSequence c := by
  obtain ⟨h1, h2⟩ := hab; obtain ⟨h3, h4⟩ := hbc
  exact ⟨h1.trans h3, h2.trans h4⟩

/-- [iterator.concept.random.access]/2: `b` is reachable from `a` after `n`
applications of `++a`: the positions are in the same sequence and `n` steps
along it lead from `a` to `b`. -/
def Position.Reachable (a b : Position) (n : Int) : Prop :=
  0 ≤ n ∧ a.advance n = b

namespace Store

/-- [valarray.range]/1: positions into the arrays of a store meet the
requirements of *Cpp17RandomAccessIterator* on their domain. -/
theorem positionOps_randomAccessLaws (s : Store T) :
    RandomAccessLaws (positionOps s) Position.sameSequence := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; rfl
  · intro a; rfl
  · intro a
    simp only [positionOps, Position.advance]
    refine Position.ext' _ _ rfl rfl ?_
    dsimp only
    have := Int.toNat_eq_max ((a.pos : Int) + 1 + -1)
    omega
  · intro n a
    have key : ∀ m b, (positionOps s).stepN m b = ⟨b.array, b.generation, b.pos + m⟩ := by
      intro m b
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [IteratorOps.stepN, ih]
        simp only [positionOps, Position.advance]
        refine Position.ext' _ _ rfl rfl ?_
        dsimp only
        have := Int.toNat_eq_max (((b.pos + m : Nat) : Int) + 1)
        omega
    rw [key]
    simp only [positionOps, Position.advance]
    refine Position.ext' _ _ rfl rfl ?_
    dsimp only
    have := Int.toNat_eq_max ((a.pos : Int) + n)
    omega
  · intro a
    simp only [positionOps, Position.advance]
    refine Position.ext' _ _ rfl rfl ?_
    dsimp only
    have := Int.toNat_eq_max ((a.pos : Int) + 0)
    omega
  · intro n a; rfl
  · intro a x y hx hy
    simp only [positionOps, Position.advance]
    refine Position.ext' _ _ rfl rfl ?_
    dsimp only
    have h1 := Int.toNat_eq_max ((a.pos : Int) + x)
    have h2 := Int.toNat_eq_max ((Int.toNat ((a.pos : Int) + x) : Int) + y)
    have h3 := Int.toNat_eq_max ((a.pos : Int) + (x + y))
    omega
  · intro a n; rfl
  · intro a n; rfl
  · intro a b n h
    simp only [positionOps, Position.advance, Position.distance] at h
    have hp := congrArg Position.pos h
    have h1 := congrArg Position.array h
    have h2 := congrArg Position.generation h
    simp only [positionOps, Position.advance, Position.distance]
    have h3 := Int.toNat_eq_max ((a.pos : Int) + n)
    have h4 := Int.toNat_eq_max ((a.pos : Int) + ((b.pos : Int) - a.pos))
    dsimp only at hp
    subst h
    refine Position.ext' _ _ rfl rfl ?_
    dsimp only
    omega
  · intro a n hn
    simp only [positionOps, Position.advance, Position.distance]
    have h1 := Int.toNat_eq_max ((a.pos : Int) + n)
    omega
  · intro a b n hn h
    simp only [positionOps, Position.advance, Position.distance] at h
    have hp := congrArg Position.pos h
    have h1 := congrArg Position.array h
    have h2 := congrArg Position.generation h
    simp only [positionOps, Position.advance, Position.distance]
    have ha := Int.toNat_eq_max ((a.pos : Int) + n)
    have hb := Int.toNat_eq_max (((Int.toNat ((a.pos : Int) + n) : Int) + -n))
    dsimp only at hp
    subst h
    constructor
    · refine Position.ext' _ _ rfl rfl ?_
      dsimp only
      omega
    · refine Position.ext' _ _ rfl rfl ?_
      dsimp only
      omega
  · intro a b hab
    simp only [positionOps, Position.distance]
    by_cases hlt : a.pos < b.pos
    · rw [decide_eq_true hlt]
      exact (decide_eq_true (p := 0 < a.distance b) (by simp [Position.distance]; omega)).symm
    · rw [decide_eq_false hlt]
      exact (decide_eq_false (p := 0 < a.distance b) (by simp [Position.distance]; omega)).symm
  · intro a b; rfl
  · intro a b; simp [positionOps]
  · intro a b; simp [positionOps]
  · intro a b; rfl
  · intro a b hab hlt
    simp only [positionOps, decide_eq_true_eq] at hlt
    simp only [positionOps]
    rw [decide_eq_false (by omega)]
  · intro a b c hab hbc h1 h2
    simp only [positionOps, decide_eq_true_eq] at h1 h2 ⊢
    omega
  · intro a b hab h1 h2
    simp only [positionOps] at h1 h2
    rw [decide_eq_false_iff_not] at h1 h2
    obtain ⟨ha, hg⟩ := hab
    refine Position.ext' _ _ ha hg ?_
    omega
  · intro a b n hn h
    simp only [positionOps, Position.advance] at h
    have hp := congrArg Position.pos h
    simp only [positionOps, Position.advance]
    dsimp only at hp ⊢
    have ha := Int.toNat_eq_max ((a.pos : Int) + n)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-! ### Mutability (the *OutputIterator* requirement) -/

/-- [random.access.iterators]/1 note: a *mutable iterator* also meets the
*OutputIterator* requirements ([output.iterators]): a position is
dereferenceable when it refers to an element of a live array. -/
def Dereferenceable (s : Store T) (r : Position) : Prop := (s.read r).isSome = true

/-- [output.iterators]/1: `*r = o` on a dereferenceable position results in
`*r == o` (the element of the array is replaced). -/
theorem read_assignThrough' (s : Store T) (r : Position) (q : T) (h : s.Dereferenceable r) :
    (s.assignThrough r q).read r = some q := by
  simp only [Dereferenceable, read] at h
  cases hr : s.objs r.array with
  | none => simp [hr] at h
  | some o =>
    rw [hr] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i hg
      have hlt : r.pos < o.value.elems.length := by
        cases hl : o.value.elems[r.pos]? with
        | none => simp [Valarray.get?, hl] at h
        | some x => exact (List.getElem?_eq_some_iff.mp hl).1
      simp only [assignThrough, read, hr, Option.map_some, hg, ite_true, Store.set,
        Option.bind_some, Valarray.get?]
      exact List.getElem?_set_self (by simpa using hlt)
    · simp at h

/-- [output.iterators]/1: assigning through a position leaves every other
element of the same array unchanged: if `i` and `r` are positions into the
same sequence with different positions, reading through `i` is unaffected. -/
theorem read_assignThrough_ne (s : Store T) (r i : Position) (q : T)
    (hseq : i.sameSequence r) (hne : r.pos ≠ i.pos) : (s.assignThrough r q).read i = s.read i := by
  cases i
  obtain ⟨rfl, rfl⟩ := hseq
  simp only [read, assignThrough]
  cases hr : s.objs r.array with
  | none => simp
  | some o =>
    simp only [hr, Option.map_some, Store.set]
    by_cases hgr : o.generation = r.generation
    · simp only [hgr, ite_true, Option.bind_some, Valarray.get?, List.getElem?_set_ne hne]
    · simp [hgr]

/-- A position in the same sequence as a dereferenceable position, with a
different index, keeps its value across `*r = o`. -/
theorem read_assignThrough_other (s : Store T) (r i : Position) (q y : T)
    (hseq : i.sameSequence r) (hi : s.read i = some y) (hne : r.pos ≠ i.pos) :
    (s.assignThrough r q).read i = some y := by
  rw [read_assignThrough_ne s r i q hseq hne, hi]

/-! ### The semantic requirements of `contiguous_iterator` -/

/-- [valarray.range]/1, [iterator.concept.contiguous]/2: the implementation's
element addresses, constrained further by `contiguous_iterator`: the address
one past the last element is the address of the first element plus `size()`
(so that `to_address(end())` is `to_address(begin()) + size()`). -/
structure ContiguousAddresses (s : Store T) extends Store.Addresses s where
  /-- `addressof(a[size()]) == addressof(a[0]) + size()`. -/
  pastTheEnd : ∀ a o, s.objs a = some o → addr a o.value.size = addr a 0 + o.value.size

/-- [iterator.concept.contiguous]/1: `to_address(i)`, an `add_pointer_t<T&>`
(i.e. `T*`), as an address in units of `sizeof(T)`. Total, hence well-defined
for every position, including a value-initialized one. -/
def ContiguousAddresses.toAddress (A : ContiguousAddresses s) (r : Position) : Nat :=
  A.addr r.array r.pos

/-- [valarray.range]/1, [iterator.concept.contiguous]/2: `I{}`, a
value-initialized iterator. `to_address` is total on positions, so
`to_address(I{})` is well-defined. -/
def _root_.CppStd.Numerics.Part04.Position.valueInit : Position := ⟨0, 0, 0⟩

/-- [valarray.range]/1: `to_address(begin()) + size() == to_address(end())`. -/
theorem ContiguousAddresses.toAddress_end (s : Store T) (A : ContiguousAddresses s) (a : ArrayId)
    (o : ArrayObject T) (h : s.objs a = some o) :
    A.toAddress ⟨a, o.generation, o.value.size⟩ =
      A.toAddress ⟨a, o.generation, 0⟩ + o.value.size := A.pastTheEnd a o h

/-- Every element address is determined by the address of element 0, up to
and including the past-the-end position. -/
theorem ContiguousAddresses.addr_eq_of_le (s : Store T) (A : ContiguousAddresses s) (a : ArrayId)
    (o : ArrayObject T) (h : s.objs a = some o) {i : Nat} (hi : i ≤ o.value.size) :
    A.addr a i = A.addr a 0 + i := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · exact A.pastTheEnd a o h
  · exact A.addr_eq a o h i hlt

/-- [iterator.concept.contiguous]/2: a position is dereferenceable exactly
when it denotes an element (its index is less than `size()`). -/
theorem ContiguousAddresses.deref_iff (s : Store T) (_A : ContiguousAddresses s) (r : Position)
    (o : ArrayObject T) (h : s.objs r.array = some o) (hg : o.generation = r.generation) :
    s.Dereferenceable r ↔ r.pos < o.value.size := by
  simp only [Dereferenceable, read, h, Option.bind_some, hg, ite_true]
  constructor
  · intro hd
    cases hl : o.value.elems[r.pos]? with
    | none => rw [Valarray.get?, hl] at hd; simp at hd
    | some x => exact (List.getElem?_eq_some_iff.mp hl).1
  · intro hlt
    simp only [Valarray.get?]
    rw [List.getElem?_eq_getElem hlt]
    exact Option.isSome_some

/-- [iterator.concept.contiguous]/2 first bullet: for a dereferenceable
position `a`, `to_address(a)` is `addressof(*a)`, the address of the element
it denotes. -/
theorem ContiguousAddresses.toAddress_deref (s : Store T) (A : ContiguousAddresses s) (r : Position)
    (o : ArrayObject T) (h : s.objs r.array = some o) (hg : o.generation = r.generation)
    (hlt : r.pos < o.value.size) : A.toAddress r = A.addr r.array r.pos ∧
      (s.read r).isSome = true := by
  refine ⟨rfl, ?_⟩
  simp only [read, h, Option.bind_some, hg, ite_true, Valarray.get?,
    List.getElem?_eq_getElem hlt, Option.isSome_some]

/-- [iterator.concept.contiguous]/2 second bullet: if `b` is reachable from
`a` (same array, `a.pos ≤ b.pos ≤ size()`), then
`to_address(b) == to_address(a) + (b - a)`. -/
theorem ContiguousAddresses.toAddress_add_distance (s : Store T) (A : ContiguousAddresses s)
    (a b : Position) (o : ArrayObject T) (h : s.objs a.array = some o)
    (_ha : a.generation = o.generation) (hb : b.sameSequence a)
    (hle : a.pos ≤ b.pos) (hb_le : b.pos ≤ o.value.size) :
    A.toAddress b = A.toAddress a + (a.distance b) := by
  obtain ⟨harr, hgen⟩ := hb
  simp only [toAddress, Position.distance]
  rw [harr]
  have h1 := A.addr_eq_of_le s a.array o h (i := b.pos) hb_le
  have h2 := A.addr_eq_of_le s a.array o h (i := a.pos) (Nat.le_trans hle hb_le)
  rw [h1, h2]
  omega

/-- [iterator.concept.contiguous]/2 third bullet: for a non-dereferenceable
position `c` reachable from `a` (here: the past-the-end iterator of the same
array), `to_address(c) == to_address(a) + (c - a)`. -/
theorem ContiguousAddresses.toAddress_add_distance_pastEnd (s : Store T) (A : ContiguousAddresses s)
    (a : Position) (o : ArrayObject T) (h : s.objs a.array = some o)
    (ha : a.generation = o.generation) (ha_le : a.pos ≤ o.value.size) :
    A.toAddress ⟨a.array, o.generation, o.value.size⟩ =
      A.toAddress a + ((o.value.size : Int) - a.pos) := by
  have := A.toAddress_add_distance s a ⟨a.array, o.generation, o.value.size⟩ o h ha
    ⟨rfl, ha.symm⟩ ha_le (Nat.le_refl _)
  simpa [Position.distance] using this

/-- [iterator.concept.contiguous]/2 fourth bullet: `ranges::iter_move(a)` has
the same effect as `std::move(*a)`: both denote the element `*a` (of the
rvalue-reference type `T&&`), leaving the array unchanged. -/
def _root_.CppStd.Numerics.Part04.Store.iterMove (s : Store T) (r : Position) : Option T := s.read r

/-- The type of `ranges::iter_move(a)` and of `std::move(*a)`:
`iter_rvalue_reference_t<I>`, an rvalue reference to `value_type`. -/
def _root_.CppStd.Numerics.Part04.IteratorTraits.iterRvalueReference (tr : IteratorTraits) : CppType :=
  .reference .rvalue (QualType.unqual tr.valueType)

/-- [valarray.range]/1: for both iterator types `iter_move` yields a `T&&`. -/
theorem _root_.CppStd.Numerics.Part04.IteratorKind.traits_iterMove (t : CppType) (k : IteratorKind) :
    (k.traits t).iterRvalueReference = .reference .rvalue (QualType.unqual t) := by
  cases k <;> rfl

/-- [iterator.concept.contiguous]/2 fifth bullet: `ranges::iter_swap(a, b)`
is well-formed iff `a` and `b` are dereferenceable, and swaps the elements
they denote. -/
def iterSwap (s : Store T) (a b : Position) : Store T :=
  match s.read a, s.read b with
  | some x, some y => (s.assignThrough a y).assignThrough b x
  | _, _ => s

/-- `iter_swap(a, b)` exchanges the two denoted elements. -/
theorem iterSwap_read (s : Store T) (a b : Position) (x y : T)
    (hseq : b.sameSequence a) (hx : s.read a = some x) (hy : s.read b = some y) (hne : a.pos ≠ b.pos) :
    (s.iterSwap a b).read a = some y ∧ (s.iterSwap a b).read b = some x := by
  have hba := Position.sameSequence_comm hseq
  have hb : (s.assignThrough a y).read b = some y :=
    read_assignThrough_other s a b y y hseq hy hne
  simp only [iterSwap, hx, hy]
  constructor
  · have hne' := read_assignThrough_ne (s := s.assignThrough a y) b a x hba (by omega)
    rw [hne']
    exact read_assignThrough' s a y (by simp only [Dereferenceable, hx]; rfl)
  · refine read_assignThrough' (s := s.assignThrough a y) b x ?_
    simp only [Dereferenceable]
    rw [hb]
    rfl

end Store

end CppStd.Numerics.Part04
