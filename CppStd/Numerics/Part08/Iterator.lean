import CppStd.Numerics.Part08.Basic

/-!
# [simd.iterator]: Class template exposition-only `simd-iterator`

`simd-iterator<V>` is the iterator type of `basic_vec` (`iterator` and
`const_iterator`). Its state is a pointer `data_` to a `V` object and an
`offset_` into it. The pointer is modelled as an optional index into a memory
`Mem α n` that assigns to each non-null pointer the `V` object it addresses;
`nullptr` is `none`. `offset_` has the signed type `simd-size-type`, and the
invariant `0 ≤ offset_ ≤ V::size()` is the precondition of the operations.
-/

namespace CppStd.Numerics.Part08

/-- The memory a `simd-iterator` points into: the `V` object addressed by
each non-null pointer value. -/
abbrev SimdIterator.Mem (α : Type u) (n : Nat) := Nat → Vec α n

/-- [simd.iterator]: exposition-only class template `simd-iterator<V>`; the
type argument `V` is `basic_vec<T, Abi>` of width `n` and element type `α`,
possibly `const` (`c = true`). -/
structure SimdIterator (α : Type u) (n : Nat) (c : Bool) where
  /-- `V* data_ = nullptr;` -/
  data : Option Nat
  /-- `simd-size-type offset_ = 0;` -/
  offset : Int
  deriving Repr

/-- [simd.iterator]: the exposition-only members `value_type`, `iterator_category`,
`iterator_concept` and `difference_type` of `simd-iterator<V>`. -/
structure SimdIterator.Traits (α : Type u) where
  /-- `using value_type = V::value_type;` -/
  valueType : Type u := α
  /-- `using iterator_category = input_iterator_tag;` -/
  iteratorCategory : String := "input_iterator_tag"
  /-- `using iterator_concept = random_access_iterator_tag;` -/
  iteratorConcept : String := "random_access_iterator_tag"
  /-- `using difference_type = simd-size-type;`: a signed integer type. -/
  differenceType : String := "simd-size-type"
  deriving Repr

/-- The traits of `simd-iterator<V>`. -/
def SimdIterator.traits (α : Type u) : SimdIterator.Traits α where
  valueType := α
  iteratorCategory := "input_iterator_tag"
  iteratorConcept := "random_access_iterator_tag"
  differenceType := "simd-size-type"

/-- `default_sentinel_t` ([iterator.range.iterator]), the type of `end()`. -/
structure DefaultSentinel where
  deriving Repr, DecidableEq, Inhabited

/-! ## Range of offsets -/

/-- `\crange{0}{V::size()}`: the closed range of valid offsets, from `0` to
`V::size()` (the end position). -/
def OffsetInRange (n : Nat) (x : Int) : Prop := 0 ≤ x ∧ x ≤ (n : Int)

/-- Position strictly inside the vector, the precondition of `V::operator[]`
([simd.subscr]/1). -/
def OffsetInside (n : Nat) (x : Int) : Prop := 0 ≤ x ∧ x < (n : Int)

theorem OffsetInRange.toInside {n : Nat} {x : Int} (h : OffsetInRange n x) (hx : x ≠ n) :
    OffsetInside n x := by obtain ⟨h1, h2⟩ := h; exact ⟨h1, by omega⟩

theorem OffsetInside.toInRange {n : Nat} {x : Int} (h : OffsetInside n x) : OffsetInRange n x := by
  obtain ⟨h1, h2⟩ := h; exact ⟨h1, by omega⟩

instance (n : Nat) (x : Int) : Decidable (OffsetInRange n x) := by unfold OffsetInRange; infer_instance
instance (n : Nat) (x : Int) : Decidable (OffsetInside n x) := by unfold OffsetInside; infer_instance

/-! ## Construction ([simd.iterator]) -/

/-- [simd.iterator] `constexpr simd-iterator() = default;`: the defaulted
default constructor leaves `data_` `nullptr` and `offset_` `0`, the
member initializers of the class. -/
instance : Inhabited (SimdIterator α n c) := ⟨⟨none, 0⟩⟩

/-- [simd.iterator] `constexpr simd-iterator(V& d, simd-size-type off) noexcept;`
Effects: initializes `data_` with `addressof(d)` and `offset_` with `off`. -/
def SimdIterator.mk' (α : Type u) (n : Nat) (d : Nat) (off : Int) : SimdIterator α n false :=
  ⟨some d, off⟩

theorem SimdIterator.mk'_data (α : Type u) (n : Nat) (d : Nat) (off : Int) :
    (SimdIterator.mk' α n d off).data = some d := rfl
theorem SimdIterator.mk'_offset (α : Type u) (n : Nat) (d : Nat) (off : Int) :
    (SimdIterator.mk' α n d off).offset = off := rfl

/-- [simd.iterator] `constexpr simd-iterator(const simd-iterator<remove_const_t<V>>& i)
requires is_const_v<V>;` Effects: initializes `data_` with `i.data_` and
`offset_` with `i.offset_`. The converting constructor exists only for the
`const` specialization, which is the codomain here. -/
def SimdIterator.toConst (i : SimdIterator α n false) : SimdIterator α n true :=
  ⟨i.data, i.offset⟩

theorem SimdIterator.toConst_data (i : SimdIterator α n false) : (i.toConst).data = i.data := rfl
theorem SimdIterator.toConst_offset (i : SimdIterator α n false) : (i.toConst).offset = i.offset := rfl

/-- The defaulted copy constructor and copy assignment make no change. -/
theorem SimdIterator.copy_eq (i : SimdIterator α n c) : (⟨i.data, i.offset⟩ : SimdIterator α n c) = i := rfl

/-! ## Element access -/

/-- The `V` object addressed by `data_`, if the pointer is non-null. -/
def SimdIterator.deref (m : SimdIterator.Mem α n) (i : SimdIterator α n c) : Option (Vec α n) :=
  i.data.map m

/-- `V::operator[](i)` for an offset satisfying its precondition
`i >= 0 && i < size()` ([simd.subscr]/1). -/
def Vec.getInside {α : Type u} {n : Nat} (v : Vec α n) {x : Int} (h : OffsetInside n x) : α :=
  v.get ⟨x.toNat, Int.toNat_lt h.1 |>.2 h.2⟩

theorem Vec.getInside_eq {α : Type u} {n : Nat} (v : Vec α n) (i : Fin n) (h : OffsetInside n (i.val : Int)) :
    v.getInside h = v.get i := by
  have hi : (i.val : Int).toNat = i.val := by omega
  simp only [Vec.getInside, hi]

/-- [simd.iterator] `constexpr value_type operator*() const;` Effects:
equivalent to `return (*data_)[offset_];`. The precondition is that of
`V::operator[]` ([simd.subscr]/1): `offset_` in `[0, size())`, and `data_`
non-null. -/
def SimdIterator.derefElem {α : Type u} {n : Nat} {c : Bool} (m : SimdIterator.Mem α n)
    (i : SimdIterator α n c) {d : Nat} (_hd : i.data = some d) (h : OffsetInside n i.offset) : α :=
  (m d).getInside h

/-- [simd.iterator] `constexpr value_type operator[](difference_type n) const;`
Effects: equivalent to `return (*data_)[offset_ + n];`, with the precondition of
`V::operator[]` at `offset_ + n`. -/
def SimdIterator.subscript {α : Type u} {n : Nat} {c : Bool} (m : SimdIterator.Mem α n)
    (i : SimdIterator α n c) (k : Int) {d : Nat} (_hd : i.data = some d)
    (h : OffsetInside n (i.offset + k)) : α :=
  (m d).getInside h

/-- `*i` is `i[0]`. -/
theorem SimdIterator.derefElem_eq_subscript_zero {α : Type u} {n : Nat} {c : Bool}
    (m : SimdIterator.Mem α n) (i : SimdIterator α n c) {d : Nat} (hd : i.data = some d)
    (h : OffsetInside n i.offset) : i.derefElem m hd h = i.subscript m 0 hd (by simpa using h) := by
  simp only [SimdIterator.subscript, SimdIterator.derefElem, Int.add_zero]

/-! ## Increment and decrement -/

/-- [simd.iterator] `constexpr simd-iterator& operator++();` Effects:
equivalent to `return *this += 1;`, so `offset_` becomes `offset_ + 1` under the
precondition of `operator+=`: `offset_ + 1` is in `\crange{0}{V::size()}`. -/
def SimdIterator.inc {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (_h : OffsetInRange n (i.offset + 1)) : SimdIterator α n c := ⟨i.data, i.offset + 1⟩

/-- [simd.iterator] `constexpr simd-iterator operator++(int);` Effects:
equivalent to `simd-iterator tmp = *this; *this += 1; return tmp;`. The result
is the copy `tmp` together with the modified `*this`. -/
def SimdIterator.postInc {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset + 1)) : SimdIterator α n c × SimdIterator α n c :=
  (i, i.inc h)

/-- [simd.iterator] `constexpr simd-iterator& operator--();` Effects:
equivalent to `return *this -= 1;`. -/
def SimdIterator.dec {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (_h : OffsetInRange n (i.offset - 1)) : SimdIterator α n c := ⟨i.data, i.offset - 1⟩

/-- [simd.iterator] `constexpr simd-iterator operator--(int);` Effects:
equivalent to `simd-iterator tmp = *this; *this -= 1; return tmp;`. -/
def SimdIterator.postDec {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset - 1)) : SimdIterator α n c × SimdIterator α n c :=
  (i, i.dec h)

/-- [simd.iterator] `constexpr simd-iterator& operator+=(difference_type n);`
Preconditions: `offset_ + n` is in `\crange{0}{V::size()}`. Effects: equivalent to
`offset_ += n; return *this;`. -/
def SimdIterator.addEq {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c) (k : Int)
    (_h : OffsetInRange n (i.offset + k)) : SimdIterator α n c := ⟨i.data, i.offset + k⟩

/-- [simd.iterator] `constexpr simd-iterator& operator-=(difference_type n);`
Preconditions: `offset_ - n` is in `\crange{0}{V::size()}`. Effects: equivalent to
`offset_ -= n; return *this;`. -/
def SimdIterator.subEq {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c) (k : Int)
    (_h : OffsetInRange n (i.offset - k)) : SimdIterator α n c := ⟨i.data, i.offset - k⟩

/-- `i[k]` is `*(i + k)`: the element of the iterator advanced by `k`. -/
theorem SimdIterator.subscript_eq_derefElem_add {α : Type u} {n : Nat} {c : Bool}
    (m : SimdIterator.Mem α n) (i : SimdIterator α n c) (k : Int) {d : Nat} (hd : i.data = some d)
    (h : OffsetInside n (i.offset + k)) :
    i.subscript m k hd h = (i.addEq k (OffsetInside.toInRange h)).derefElem m hd h := rfl

/-- `operator++` is `operator+=(1)`: the Effects of [simd.iterator] say so. -/
theorem SimdIterator.inc_eq_addEq_one {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset + 1)) : i.inc h = i.addEq 1 h := rfl

/-- `operator--` is `operator-=(1)`. -/
theorem SimdIterator.dec_eq_subEq_one {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset - 1)) : i.dec h = i.subEq 1 (by simpa using h) := rfl

/-- The post-increment result is the iterator before, and `*this` after is the
pre-increment result. -/
theorem SimdIterator.postInc_fst {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (_h : OffsetInRange n (i.offset + 1)) : (i.postInc _h).1 = i := rfl

theorem SimdIterator.postInc_snd {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset + 1)) : (i.postInc h).2 = i.inc h := rfl

theorem SimdIterator.postDec_fst {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (_h : OffsetInRange n (i.offset - 1)) : (i.postDec _h).1 = i := rfl

theorem SimdIterator.postDec_snd {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset - 1)) : (i.postDec h).2 = i.dec h := rfl

/-- Increment followed by decrement returns to the same position. -/
theorem SimdIterator.inc_dec {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset + 1)) (h' : OffsetInRange n (i.offset + 1 - 1)) :
    (i.inc h).dec h' = i := by
  cases i; simp [SimdIterator.inc, SimdIterator.dec]

/-- Decrement followed by increment returns to the same position. -/
theorem SimdIterator.dec_inc {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c)
    (h : OffsetInRange n (i.offset - 1)) (h' : OffsetInRange n (i.offset - 1 + 1)) :
    (i.dec h).inc h' = i := by
  cases i; simp [SimdIterator.inc, SimdIterator.dec]

/-- `operator+=` and `operator-=` with the same `n` are inverse. -/
theorem SimdIterator.addEq_subEq {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c) (k : Int)
    (h : OffsetInRange n (i.offset + k))
    (h' : OffsetInRange n ((i.addEq k h).offset - k)) : (i.addEq k h).subEq k h' = i := by
  cases i; simp [SimdIterator.addEq, SimdIterator.subEq]

/-- `offset_` never leaves `\crange{0}{V::size()}` under `operator+=`: the
precondition of the next application holds for `k = 0`. -/
theorem SimdIterator.addEq_inRange {α : Type u} {n : Nat} {c : Bool} (i : SimdIterator α n c) (k : Int)
    (h : OffsetInRange n (i.offset + k)) : OffsetInRange n (i.addEq k h).offset := h

/-! ## Comparison -/

/-- [simd.iterator] `friend constexpr bool operator==(simd-iterator a,
simd-iterator b) = default;`: compares `data_` and `offset_`. -/
def SimdIterator.eq (a b : SimdIterator α n c) : Bool := a.data == b.data && a.offset == b.offset

instance : DecidableEq (SimdIterator α n c) := fun a b =>
  if h : a.data = b.data ∧ a.offset = b.offset then
    isTrue (by cases a; cases b; simp only [SimdIterator.mk.injEq]; exact h)
  else isFalse fun e => h (by cases e; exact ⟨rfl, rfl⟩)

/-- `operator==` is the equality of the two members. -/
theorem SimdIterator.eq_iff (a b : SimdIterator α n c) : a.eq b = true ↔ a = b := by
  simp [SimdIterator.eq]; cases a; cases b; simp [and_comm]

/-- [simd.iterator] `friend constexpr bool operator==(simd-iterator a,
default_sentinel_t) noexcept;` Effects: equivalent to
`return a.offset_ == V::size();`. -/
def SimdIterator.atEnd (i : SimdIterator α n c) : Bool := i.offset == (n : Int)

theorem SimdIterator.atEnd_iff {α : Type u} {n : Nat} {c : Bool} {i : SimdIterator α n c}
    (_h : OffsetInRange n i.offset) : i.atEnd = true ↔ i.offset = n := by
  simp only [SimdIterator.atEnd, beq_iff_eq]

/-- An iterator is at the end iff its offset is not strictly inside. -/
theorem SimdIterator.atEnd_iff_not_inside {α : Type u} {n : Nat} {c : Bool} {i : SimdIterator α n c}
    (h : OffsetInRange n i.offset) : i.atEnd = true ↔ ¬ OffsetInside n i.offset := by
  rw [SimdIterator.atEnd_iff h]
  constructor
  · intro he hi; exact absurd hi.2 (by omega)
  · intro hi
    obtain ⟨h1, h2⟩ := h
    by_cases hlt : i.offset < (n : Int)
    · exact absurd ⟨h1, hlt⟩ hi
    · omega

/-- [simd.iterator] `friend constexpr auto operator<=>(simd-iterator a, simd-iterator b);`
Preconditions: `a.data_ == b.data_` is `true`. Effects: equivalent to
`return a.offset_ <=> b.offset_;`. -/
def SimdIterator.cmp (a b : SimdIterator α n c) (_h : a.data = b.data) : Ordering :=
  if a.offset < b.offset then .lt else if a.offset = b.offset then .eq else .gt

theorem SimdIterator.cmp_lt {α : Type u} {n : Nat} {c : Bool} {a b : SimdIterator α n c}
    (h : a.data = b.data) : a.cmp b h = Ordering.lt ↔ a.offset < b.offset := by
  simp [SimdIterator.cmp]; split <;> simp_all

theorem SimdIterator.cmp_eq {α : Type u} {n : Nat} {c : Bool} {a b : SimdIterator α n c}
    (h : a.data = b.data) : a.cmp b h = Ordering.eq ↔ a = b := by
  simp only [SimdIterator.cmp]
  constructor
  · intro he
    split at he
    · exact absurd he (by simp)
    · split at he
      · cases a; cases b; simp_all
      · exact absurd he (by simp)
  · intro he
    rw [he]
    simp

/-- [simd.iterator] `friend constexpr difference_type operator-(simd-iterator a,
simd-iterator b);` Preconditions: `a.data_ == b.data_` is `true`. Effects:
equivalent to `return a.offset_ - b.offset_;`. -/
def SimdIterator.diff (a b : SimdIterator α n c) (_h : a.data = b.data) : Int := a.offset - b.offset

/-- [simd.iterator] `friend constexpr difference_type operator-(simd-iterator i,
default_sentinel_t) noexcept;` Effects: equivalent to
`return i.offset_ - V::size();`. -/
def SimdIterator.diffEnd (i : SimdIterator α n c) : Int := i.offset - (n : Int)

/-- [simd.iterator] `friend constexpr difference_type operator-(default_sentinel_t,
simd-iterator i) noexcept;` Effects: equivalent to `return V::size() - i.offset_;`. -/
def SimdIterator.endDiff (i : SimdIterator α n c) : Int := (n : Int) - i.offset

/-- The two distance-to-end operators are negatives of each other. -/
theorem SimdIterator.diffEnd_neg_endDiff (i : SimdIterator α n c) :
    i.diffEnd = -i.endDiff := by simp [SimdIterator.diffEnd, SimdIterator.endDiff]; omega

/-- The distance from `a` to `b` is the negative of the distance from `b` to `a`. -/
theorem SimdIterator.diff_comm (a b : SimdIterator α n c) (h : a.data = b.data) :
    a.diff b h = -(b.diff a h.symm) := by simp [SimdIterator.diff]; omega

/-- The ordering compares offsets consistently with the difference. -/
theorem SimdIterator.cmp_eq_diff {α : Type u} {n : Nat} {c : Bool} {a b : SimdIterator α n c}
    (h : a.data = b.data) :
    a.cmp b h = .lt ↔ a.diff b h < 0 := by
  rw [SimdIterator.cmp_lt]; simp only [SimdIterator.diff]; constructor <;> intro h' <;> omega

/-! ## `operator+` and `operator-` with a difference -/

/-- [simd.iterator] `friend constexpr simd-iterator operator+(simd-iterator i,
difference_type n);` and `operator+(difference_type n, simd-iterator i);`
Effects: equivalent to `return i += n;`. -/
def SimdIterator.add (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset + k)) :
    SimdIterator α n c := i.addEq k h

/-- [simd.iterator] `friend constexpr simd-iterator operator-(simd-iterator i,
difference_type n);` Effects: equivalent to `return i -= n;`. -/
def SimdIterator.sub (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset - k)) :
    SimdIterator α n c := i.subEq k h

/-- `operator+` is `operator+=`: the Effects paragraph says so. -/
theorem SimdIterator.add_eq_addEq (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset + k)) :
    i.add k h = i.addEq k h := rfl

theorem SimdIterator.sub_eq_subEq (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset - k)) :
    i.sub k h = i.subEq k h := rfl

/-- `i + 0 = i`. -/
theorem SimdIterator.add_zero (i : SimdIterator α n c) (h : OffsetInRange n (i.offset + 0)) :
    i.add 0 h = i := by cases i; simp [SimdIterator.add, SimdIterator.addEq]

/-- `i - 0 = i`. -/
theorem SimdIterator.sub_zero (i : SimdIterator α n c) (h : OffsetInRange n (i.offset - 0)) :
    i.sub 0 h = i := by cases i; simp [SimdIterator.sub, SimdIterator.subEq]

/-- `n + i = i + n`: the two overloads of `operator+` agree. -/
theorem SimdIterator.add_comm_side (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset + k)) :
    i.add k h = i.addEq k h := rfl

/-- Adding `k` then subtracting `k` is the identity (random access round trip). -/
theorem SimdIterator.add_sub (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset + k))
    (h' : OffsetInRange n ((i.add k h).offset - k)) : (i.add k h).sub k h' = i :=
  SimdIterator.addEq_subEq i k h h'

/-- Differences and additions are inverse: `(i + k) - i = k`. -/
theorem SimdIterator.add_diff (i : SimdIterator α n c) (k : Int) (h : OffsetInRange n (i.offset + k)) :
    (i.add k h).diff i (by cases i; simp [SimdIterator.add, SimdIterator.addEq]) = k := by
  cases i; simp [SimdIterator.add, SimdIterator.addEq, SimdIterator.diff]; omega

/-- The difference `a - b` added to `b` gives `a`. -/
theorem SimdIterator.add_diff' (a b : SimdIterator α n c) (h : a.data = b.data)
    (hr : OffsetInRange n (b.offset + a.diff b h)) : b.add (a.diff b h) hr = a := by
  cases a; cases b
  simp only [SimdIterator.add, SimdIterator.addEq, SimdIterator.mk.injEq, SimdIterator.diff]
  refine ⟨h.symm, ?_⟩
  obtain ⟨q1, q2⟩ := hr
  simp only [SimdIterator.diff] at q1 q2
  omega

/-- Iterators stepping through the vector: `begin() + size()` is at the end. -/
theorem SimdIterator.begin_add_size_atEnd {α : Type u} {n : Nat} {d : Nat} :
    ((SimdIterator.mk' α n d 0).addEq (n : Int)
      ⟨by simp [SimdIterator.mk'], by simp [SimdIterator.mk']⟩).atEnd = true := by
  simp [SimdIterator.mk', SimdIterator.addEq, SimdIterator.atEnd]

/-- `begin() + i` dereferences to the `i`th element. -/
theorem SimdIterator.begin_add_derefElem {α : Type u} {n : Nat} (m : SimdIterator.Mem α n) (d : Nat)
    (i : Fin n) (h : OffsetInRange n ((0 : Int) + (i.val : Int)))
    (h' : OffsetInside n ((SimdIterator.mk' α n d 0).add (i.val : Int) h).offset) :
    ((SimdIterator.mk' α n d 0).add (i.val : Int) h).derefElem m rfl h' = (m d).get i := by
  have h2 : OffsetInRange n ((SimdIterator.mk' α n d 0).offset + (i.val : Int)) := h
  simp only [SimdIterator.add, SimdIterator.addEq, SimdIterator.mk', SimdIterator.derefElem,
    Vec.getInside, Int.zero_add]
  have hi : (i.val : Int).toNat = i.val := by omega
  rfl

-- Checks: stepping through a vector of width 4 with iterators.
#guard ((SimdIterator.mk' Int 4 0 0).add 3 ⟨by decide, by decide⟩).offset.toNat == 3
#guard ((SimdIterator.mk' Int 4 0 3).inc ⟨by decide, by decide⟩).atEnd
#guard (SimdIterator.mk' Int 4 0 3).diffEnd == -1
#guard (SimdIterator.mk' Int 4 0 0).endDiff == 4
#guard (SimdIterator.mk' Int 4 0 1).cmp (SimdIterator.mk' Int 4 0 3) rfl == Ordering.lt
#guard (SimdIterator.mk' Int 4 0 1).diff (SimdIterator.mk' Int 4 0 3) rfl == -2
#guard (SimdIterator.mk' Int 4 0 2).subscript (fun _ => Vec.generate 4 (fun i => (i.val : Int))) 1 rfl
    (by decide) == 3
#guard ((((SimdIterator.mk' Int 4 0 0).add 1 ⟨by decide, by decide⟩).inc ⟨by decide, by decide⟩).dec
    ⟨by decide, by decide⟩).offset == 1

end CppStd.Numerics.Part08
